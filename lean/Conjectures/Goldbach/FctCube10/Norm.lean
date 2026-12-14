import Conjectures.Goldbach.FctCube10.Base

section
-- C10PDepth
namespace FctCube10.PCheck
variable {R:Type} [CommRing R] [IsDomain R] {p x y:R} {i j:ℕ}
set_option maxHeartbeats 1600000 in
def Lead (p:R) (i:ℕ) (x:R) : Prop :=
  ∃ r u:R, ¬p∣r ∧ ¬p∣u ∧ x=r^2+p^(2*i+1)*u
set_option maxHeartbeats 1600000 in
def Deep (p x:R) : Prop := ∃ r q:R, ¬p∣q ∧ p^20∣x*q^2-r^2
set_option maxHeartbeats 1600000 in
theorem lead_of_cert (hp:Prime p) (r u:R) (hr:p∣r-1)
    (h:x=r^2+p^(2*i+1)*(1+p*u)) : Lead p i x := by
  refine ⟨r,1+p*u,?_,?_,h⟩
  · intro h
    exact hp.not_isUnit (isUnit_of_dvd_one (show p∣1 from by simpa using dvd_sub h hr))
  · intro h
    exact hp.not_isUnit (isUnit_of_dvd_one (show p∣1 from by simpa using dvd_sub h (dvd_mul_right p u)))
set_option maxHeartbeats 1600000 in
theorem Lead.mul (hp:Prime p) (a:Lead p i x) (b:Lead p j y) (ij:i<j) :
    Lead p i (x*y) := by
  obtain ⟨r,u,hr,hu,rfl⟩:=a
  obtain ⟨s,v,hs,hv,rfl⟩:=b
  obtain ⟨w,hw⟩ : p^(2*i+1)*p ∣ p^(2*j+1) := by rw [←pow_succ];exact pow_dvd_pow _ (by omega)
  refine ⟨r*s,u*s^2+p*w*v*(r^2+p^(2*i+1)*u),?_,?_,?_⟩
  · exact fun h=>hs ((hp.dvd_or_dvd h).resolve_left hr)
  · intro h
    have h' : p∣u*s^2 := by
      have hh:=dvd_sub h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p w) v) (r^2+p^(2*i+1)*u))
      rw [add_sub_cancel_right] at hh
      exact hh
    exact hs (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h').resolve_left hu))
  · rw [hw];ring
set_option maxHeartbeats 1600000 in
theorem pow_dvd_diff (hp:Prime p) (h2:p^15∣2) (hi:i≤9) (h:p^(2*i+1)∣x^2-y^2) :
    p^(i+1)∣x-y := by
  induction i with
  | zero =>
    have h' : p ∣ (x-y)^2 := by
      rw [show (x-y)^2=x^2-y^2-2*y*(x-y) by ring]
      exact dvd_sub (by simpa using h) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ((dvd_pow_self p (by decide:15≠0)).trans h2) _) _)
    simpa using hp.dvd_of_dvd_pow h'
  | succ i ih =>
    have he : p^(i+1)∣x-y := ih (by omega) ((pow_dvd_pow p (by omega)).trans h)
    have h' : p^(2*(i+1)+1)∣(x-y)^2 := by
      rw [show (x-y)^2=x^2-y^2-2*y*(x-y) by ring]
      apply dvd_sub h
      apply dvd_trans (pow_dvd_pow p (show 2*(i+1)+1 ≤ 15+(i+1) by omega))
      rw [pow_add];exact mul_dvd_mul (dvd_mul_of_dvd_left h2 y) he
    obtain ⟨z,hz⟩:=he
    rw [hz,pow_succ,show 2*(i+1)= (i+1)*2 by omega,pow_mul,mul_pow] at h'
    have h'' : p ∣ z := hp.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero _
      (pow_ne_zero _ hp.ne_zero))).mp h')
    rw [hz,pow_succ]; exact mul_dvd_mul_left _ h''
set_option maxHeartbeats 1600000 in
theorem Lead.notDeep (hp:Prime p) (h2:p^15∣2) (hi:i≤9) (h:Lead p i x) : ¬Deep p x := by
  obtain ⟨r,u,hr,hu,rfl⟩:=h
  rintro ⟨s,q,hq,hs⟩
  have h0 : p^(2*i+1)∣(r*q)^2-s^2 := by
    rw [show (r*q)^2-s^2=(r^2+p^(2*i+1)*u)*q^2-s^2-p^(2*i+1)*(u*q^2) by ring]
    exact dvd_sub ((pow_dvd_pow p (by omega)).trans hs) (dvd_mul_right _ _)
  have h1 := pow_dvd_diff hp h2 hi h0
  have h3 : p^(2*i+2)∣(r*q)^2-s^2 := by
    rw [sq_sub_sq,show 2*i+2=i+1+(i+1) by omega,pow_add]
    have hh : p^(i+1)∣r*q+s := by
      rw [show r*q+s=r*q-s+2*s by ring]
      exact dvd_add h1 (dvd_mul_of_dvd_left ((pow_dvd_pow p (by omega)).trans h2) _)
    first | exact mul_dvd_mul h1 hh | exact mul_dvd_mul hh h1
  have h4 : p^(2*i+1)*p∣p^(2*i+1)*(u*q^2) := by
    rw [←pow_succ,show p^(2*i+1)*(u*q^2)=(r^2+p^(2*i+1)*u)*q^2-s^2-((r*q)^2-s^2) by ring]
    exact dvd_sub ((pow_dvd_pow p (by omega)).trans hs) h3
  have h5 := (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp h4
  exact hq (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h5).resolve_left hu))
end FctCube10.PCheck
end
section
-- C10POrder
open NumberField IsDedekindDomain WithZero
namespace FctCube10.PCheck.Sm
noncomputable section
variable {M:Type} [Field M] (w:Valuation M ℤᵐ⁰)
set_option maxHeartbeats 1400000 in
def ν (x:M):ℤ:= -log (w x)
set_option maxHeartbeats 1400000 in
def High (n:ℤ) (x:M) := x=0 ∨ n≤ν w x
set_option maxHeartbeats 1400000 in
def Close (n:ℤ) (x y:M) := High w n (x-y)
set_option maxHeartbeats 1400000 in
def Eqv (n:ℤ) (x:M) := x≠0 ∧ ν w x=n
variable {x y z t:M} {n m:ℤ}
set_option maxHeartbeats 1400000 in
@[simp] theorem ν_one : ν w 1=0 := by simp [ν]
set_option maxHeartbeats 1400000 in
@[simp] theorem ν_zero : ν w 0=0 := by simp [ν]
set_option maxHeartbeats 1400000 in
@[simp] theorem ν_neg (x:M) : ν w (-x)=ν w x := by rw [ν,w.map_neg,ν]
set_option maxHeartbeats 1400000 in
theorem ν_mul (hx:x≠0) (hy:y≠0) : ν w (x*y)=ν w x+ν w y := by
  rw [ν,map_mul,log_mul (w.ne_zero_iff.mpr hx) (w.ne_zero_iff.mpr hy),neg_add,ν,ν]
set_option maxHeartbeats 1400000 in
theorem ν_pow (x:M) (k:ℕ) : ν w (x^k)=k*ν w x := by
  rw [ν,map_pow,log_pow,nsmul_eq_mul,ν,mul_neg]
set_option maxHeartbeats 1400000 in
theorem ν_inv (x:M) : ν w x⁻¹= -ν w x := by rw [ν,map_inv₀,log_inv,ν]
set_option maxHeartbeats 1400000 in
theorem ν_div (hx:x≠0) (hy:y≠0) : ν w (x/y)=ν w x-ν w y := by
  rw [div_eq_mul_inv,ν_mul w hx (inv_ne_zero hy),ν_inv,sub_eq_add_neg]
set_option maxHeartbeats 1400000 in
theorem high_iff : High w n x ↔ w x ≤ exp (-n) := by
  by_cases h:x=0
  · simp [h,High]
  rw [High,or_iff_right h,ν,←log_le_log (w.ne_zero_iff.mpr h) (show exp (-n) ≠ 0 from exp_ne_zero),log_exp]
  omega
set_option maxHeartbeats 1400000 in
theorem high_zero (n:ℤ) : High w n 0 := .inl rfl
set_option maxHeartbeats 1400000 in
theorem int_one : High w 0 1 := .inr (by simp)
set_option maxHeartbeats 1400000 in
theorem eq_one : Eqv w 0 1 := ⟨one_ne_zero,ν_one w⟩
variable {w}
set_option maxHeartbeats 1400000 in
theorem High.down (h:High w m x) (hm:n≤m) : High w n x := h.imp_right (hm.trans ·)
set_option maxHeartbeats 1400000 in
theorem High.add (h:High w n x) (g:High w n y) : High w n (x+y) :=
  (high_iff w).mpr (w.map_add_le ((high_iff w).mp h) ((high_iff w).mp g))
set_option maxHeartbeats 1400000 in
theorem High.sub (h:High w n x) (g:High w n y) : High w n (x-y) :=
  (high_iff w).mpr (w.map_sub_le ((high_iff w).mp h) ((high_iff w).mp g))
set_option maxHeartbeats 1400000 in
theorem High.neg (h:High w n x) : High w n (-x) := by
  rw [High,neg_eq_zero,ν_neg];exact h
set_option maxHeartbeats 1400000 in
theorem High.mul (h:High w n x) (g:High w m y) : High w (n+m) (x*y) := by
  by_cases hx:x=0
  · exact .inl (mul_eq_zero.mpr (.inl hx))
  by_cases hy:y=0
  · exact .inl (mul_eq_zero.mpr (.inr hy))
  right;rw [ν_mul w hx hy]
  exact add_le_add (h.resolve_left hx) (g.resolve_left hy)
set_option maxHeartbeats 1400000 in
theorem High.mulR (h:High w n x) (g:High w 0 y) : High w n (x*y) :=
  (h.mul g).down (by omega)
set_option maxHeartbeats 1400000 in
theorem High.mulL (h:High w 0 x) (g:High w m y) : High w m (x*y) :=
  (h.mul g).down (by omega)
set_option maxHeartbeats 1400000 in
theorem High.pow (h:High w n x) (k:ℕ) : High w (k*n) (x^k) := by
  by_cases hx:x=0
  · subst x;cases k <;> simp [High]
  right;rw [ν_pow]
  exact mul_le_mul_of_nonneg_left (h.resolve_left hx) (by simp)
set_option maxHeartbeats 1400000 in
theorem High.powR (h:High w 0 x) (k:ℕ) : High w 0 (x^k) := by simpa using h.pow k
set_option maxHeartbeats 1400000 in
theorem High.div (h:High w n x) (g:Eqv w m y) : High w (n-m) (x/y) := by
  by_cases hx:x=0
  · exact .inl (by simp [hx])
  right;rw [ν_div w hx g.1,g.2]
  exact sub_le_sub_right (h.resolve_left hx) _
set_option maxHeartbeats 1400000 in
theorem Eqv.high (h:Eqv w n x) : High w n x := .inr h.2.ge
set_option maxHeartbeats 1400000 in
theorem Eqv.mul (h:Eqv w n x) (g:Eqv w m y) : Eqv w (n+m) (x*y) :=
  ⟨mul_ne_zero h.1 g.1,by rw [ν_mul w h.1 g.1,h.2,g.2]⟩
set_option maxHeartbeats 1400000 in
theorem Eqv.pow (h:Eqv w n x) (k:ℕ) : Eqv w (k*n) (x^k) :=
  ⟨pow_ne_zero _ h.1,by rw [ν_pow,h.2]⟩
set_option maxHeartbeats 1400000 in
theorem Eqv.neg (h:Eqv w n x) : Eqv w n (-x) := ⟨neg_ne_zero.mpr h.1,by rw [ν_neg,h.2]⟩
set_option maxHeartbeats 1400000 in
theorem Eqv.div (h:Eqv w n x) (g:Eqv w m y) : Eqv w (n-m) (x/y) :=
  ⟨div_ne_zero h.1 g.1,by rw [ν_div w h.1 g.1,h.2,g.2]⟩
set_option maxHeartbeats 1400000 in
theorem Eqv.add (h:Eqv w n x) (g:High w m y) (hm:n<m) : Eqv w n (x+y) := by
  rcases g with rfl|g
  · rwa [add_zero]
  by_cases hy:y=0
  · rwa [hy,add_zero]
  have h₀ : w y < w x := by
    apply (log_lt_log (w.ne_zero_iff.mpr hy) (w.ne_zero_iff.mpr h.1)).mp
    have hx:=h.2;unfold ν at hx g;omega
  have h₁ := w.map_add_eq_of_lt_left h₀
  exact ⟨w.ne_zero_iff.mp (h₁.trans_ne (w.ne_zero_iff.mpr h.1)),by rw [ν,h₁];exact h.2⟩
set_option maxHeartbeats 1400000 in
theorem Eqv.sub (h:Eqv w n x) (g:High w m y) (hm:n<m) : Eqv w n (x-y) := by
  rw [sub_eq_add_neg];exact h.add g.neg hm
set_option maxHeartbeats 1400000 in
theorem Close.down (h:Close w m x y) (hm:n≤m) : Close w n x y := High.down h hm
set_option maxHeartbeats 1400000 in
theorem Close.symm (h:Close w n x y) : Close w n y x := by
  rw [Close,←neg_sub x];exact High.neg h
set_option maxHeartbeats 1400000 in
theorem Close.trans (h:Close w n x y) (g:Close w n y z) : Close w n x z := by
  rw [Close,show x-z=x-y+(y-z) by ring];exact High.add h g
set_option maxHeartbeats 1400000 in
theorem Close.add (h:Close w n x y) (g:Close w n z t) : Close w n (x+z) (y+t) := by
  rw [Close,show x+z-(y+t)=x-y+(z-t) by ring];exact High.add h g
set_option maxHeartbeats 1400000 in
theorem Close.mag (h:Close w m x y) (hy:High w n y) (h₀:n≤m) : High w n x := by
  simpa using (High.down h h₀).add hy
set_option maxHeartbeats 1400000 in
theorem Close.magEq (h:Close w m x y) (hy:Eqv w n y) (h₀:n<m) : Eqv w n x := by
  simpa using hy.add h h₀
set_option maxHeartbeats 1400000 in
theorem Close.mul (h:Close w n x y) (g:Close w n z t) (hy:High w 0 y)
    (ht:High w 0 t) (hn:0≤n) : Close w n (x*z) (y*t) := by
  rw [Close,show x*z-y*t=(x-y)*z+y*(z-t) by ring]
  exact (High.mulR h (g.mag ht hn)).add (hy.mulL g)
set_option maxHeartbeats 1400000 in
theorem Close.mulR (h:Close w n x y) (g:High w m z) : Close w (n+m) (x*z) (y*z) := by
  rw [Close,←sub_mul];exact High.mul h g
set_option maxHeartbeats 1400000 in
theorem Close.mulL (h:Close w n x y) (g:High w m z) : Close w (m+n) (z*x) (z*y) := by
  rw [Close,←mul_sub];exact High.mul g h
end
end FctCube10.PCheck.Sm
end
section
-- C10PSeven
namespace FctCube10.PCheck.Sm
variable {R:Type} [CommRing R] [IsDomain R]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
def J (p:R):R := 1+p^11
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
def H (p:R):R := 1+p^17
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
def u0 (a p:R) : R := a - 1
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
def u1 (a p:R) : R := -a^2*p^3 - a^2*p^2 + a^2 + a*p^4 + a*p^3 - a*p - 2*a - p^4 + 2*p^2 + 2*p + 1
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
def u2 (a p:R) : R := a^2*p + a*p^2 + p^3 + 1
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
def u3 (a p:R) : R := -a^2*p^3 - a*p^3 - 2*p^3 + p^2 - p + 1
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
def u4 (a p:R) : R := a^2*p^4 + a^2*p^3 + a^2*p^2 + a^2*p + a^2 - a*p^3 - a*p^2 - 2*a*p - 2*a - p^3 + 1
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
def u5 (a p:R) : R := a*p^3 + p^3 - p^2 - p + 1
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
def u6 (a p:R) : R := -a^2*p^3 - a^2*p + a*p^4 - a*p^3 - a*p^2 - a - p^2 - p + 1
variable {a p:R} (ha:a^3=2) (hx:p^5=a-a^2) (hp:Prime p)
include ha hx
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem unit0 : IsUnit (u0 a p) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨a^2 + a + 1,?_⟩
  unfold u0
  linear_combination (0)*hx + (1)*ha
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem unit1 : IsUnit (u1 a p) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨7*a^2*p^4 - 6*a^2*p^3 + 5*a^2*p^2 - 4*a^2*p + 3*a^2 + 9*a*p^4 - 8*a*p^3 + 6*a*p^2 - 5*a*p + 4*a + 11*p^4 - 10*p^3 + 8*p^2 - 6*p + 5,?_⟩
  unfold u1
  linear_combination (-7*a^4*p^2 - a^4*p + a^4 + 7*a^3*p^3 - 8*a^3*p^2 - 2*a^3*p - 4*a^3 + 2*a^2*p^3 - 4*a^2*p^2 + 6*a^2*p + 2*a*p^3 + 9*a*p^2 + 10*a*p - 2*a - 11*p^3 + 10*p^2 + 14*p + 8)*hx + (7*a^3*p^2 + a^3*p - a^3 - 7*a^2*p^3 + a^2*p^2 + a^2*p + 5*a^2 + 6*a*p^4 - 2*a*p^2 - 12*a*p - a - p^4 + 3*p^3 - 3*p^2 - 2*p - 2)*ha
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem unit2 : IsUnit (u2 a p) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨4*a^2*p^4 - 3*a^2*p^3 + 3*a^2*p^2 - 2*a^2*p + 2*a^2 + 5*a*p^4 - 4*a*p^3 + 3*a*p^2 - 3*a*p + 2*a + 6*p^4 - 5*p^3 + 4*p^2 - 4*p + 3,?_⟩
  unfold u2
  linear_combination (4*a^4 + 4*a^3*p + 2*a^3 + 4*a^2*p^2 + 2*a^2*p + 5*a^2 + 5*a*p^2 + 2*a*p - 2*a + 6*p^2 - 5*p + 4)*hx + (-4*a^3 - 4*a^2*p + 2*a^2 - 3*a*p^4 + 3*a*p^3 - 6*a*p^2 + 4*a*p - 3*a - p^4 + p^3 - 2*p^2 + 2*p - 1)*ha
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem unit3 : IsUnit (u3 a p) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨-a^2*p - 2*a^2 - a*p^4 - a*p^3 - a*p^2 - a*p + p^4 + p^3 + 2*p^2 + 3*p + 3,?_⟩
  unfold u3
  linear_combination (a^3*p^2 + a^3*p + a^3 - a^2 + a*p^2 - 2*p^2 - p - 4)*hx + (-a^2*p^2 - a^2*p - a^2 + a*p^4 + 2*a*p^3 + a*p^2 + a*p + 2*a + 2*p^4 + 2*p^3 - p^2 - 1)*ha
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem unit4 : IsUnit (u4 a p) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨2*a^2*p^4 + 2*a^2*p^3 - 2*a^2*p^2 + a^2 + 3*a*p^4 + 3*a*p^3 - 3*a*p^2 - a*p + 2*a + 4*p^4 + 3*p^3 - 4*p^2 + 3,?_⟩
  unfold u4
  linear_combination (2*a^4*p^3 + 4*a^4*p^2 + 2*a^4*p + 2*a^4 + 3*a^3*p^3 + 4*a^3*p^2 - a^3*p - 2*a^3 + 4*a^2*p^3 + 2*a^2*p^2 - 5*a^2*p - a^2 - 7*a*p^2 - 10*a*p - 4*a - 4*p^2 - 3*p + 4)*hx + (-2*a^3*p^3 - 4*a^3*p^2 - 2*a^3*p - 2*a^3 - a^2*p^3 + 3*a^2*p + 4*a^2 + 3*a*p^4 + a*p^2 + 5*a*p - 2*p^4 + 2*p^2 - 1)*ha
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem unit5 : IsUnit (u5 a p) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨31*a^2*p^4 - 24*a^2*p^3 + 19*a^2*p^2 - 16*a^2*p + 12*a^2 + 39*a*p^4 - 30*a*p^3 + 24*a*p^2 - 20*a*p + 15*a + 49*p^4 - 38*p^3 + 30*p^2 - 25*p + 19,?_⟩
  unfold u5
  linear_combination (31*a^3*p^2 - 24*a^3*p + 19*a^3 + 70*a^2*p^2 - 85*a^2*p + 36*a^2 + 88*a*p^2 - 107*a*p + 45*a + 49*p^2 - 87*p + 19)*hx + (-31*a^2*p^2 + 24*a^2*p - 19*a^2 - 39*a*p^2 + 61*a*p - 17*a - 16*p^4 + 12*p^3 - 18*p^2 + 22*p - 9)*ha
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem unit6 : IsUnit (u6 a p) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨a^2*p^3 - a^2*p^2 + a^2*p - a^2 + a*p^4 - a*p^3 + a*p^2 - a*p + a - p^4 + p^3 - p + 1,?_⟩
  unfold u6
  linear_combination (-a^4*p + a^4 - a^3*p - a^3 + a^2*p^3 - a^2*p^2 - a^2 - a*p^3 + 2*a*p^2 - a*p - 2*a + p)*hx + (a^3*p - a^3 + 2*a^2 - 2*a*p^4 + a*p^3 + p^4 - p^3 + p)*ha
include hp
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem ld0 : Lead p 0 (u3 a p) := by
  refine lead_of_cert hp (1) (a^2*p^4 - a^2*p + 2*a*p^4 - a*p + 2*p^4 - 2*p + 1) ⟨0,by ring⟩ ?_
  unfold u3
  linear_combination (-a^2*p - 2*a*p - 2*p)*hx + (a*p + p)*ha
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem ld1 : Lead p 1 (u2 a p) := by
  refine lead_of_cert hp (1) (-a^2*p^3 - a^2*p^2 - a*p^3 - a*p^2 - p^3 - 2*p^2) ⟨0,by ring⟩ ?_
  unfold u2
  linear_combination (a^2*p^2 + a^2*p + a*p^2 + a*p + p^2 + 2*p)*hx + (-a*p^2 - a*p)*ha
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem ld2 : Lead p 2 (u0 a p) := by
  refine lead_of_cert hp (1) (-a^2*p^4 - a*p^4 - p^4) ⟨0,by ring⟩ ?_
  unfold u0
  linear_combination (-a^4 + a^2*p^5 + a*p^5 + a + p^5 - 1)*hx + (a^3 - a^2 + 1)*ha
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem ld3 : Lead p 3 (u5 a p*u2 a p*u3 a p) := by
  refine lead_of_cert hp (p^3 + p + 1) (a^2*p^4 - 4*a^2*p^3 - 5*a^2*p^2 + a^2*p + a^2 + 2*a*p^4 - 5*a*p^3 - 6*a*p^2 + 2*a*p + 2*a + 2*p^4 - 6*p^3 - 7*p^2 + p + 3) ⟨p^2 + 1,by ring⟩ ?_
  unfold u5 u2 u3
  linear_combination (-a^5*p^2 - a^4*p^3 - a^4*p^2 - 3*a^4*p - 4*a^4 - a^3*p^4 - 2*a^3*p^3 - a^3*p^2 + a^3*p - 2*a^3 - a^2*p^7 + 4*a^2*p^6 + 5*a^2*p^5 - 3*a^2*p^4 - 3*a^2*p^3 + a^2*p^2 - a^2*p - 2*a*p^7 + 5*a*p^6 + 6*a*p^5 - 5*a*p^4 - 2*a*p^3 + a*p^2 + 3*a*p + 8*a - 2*p^7 + 6*p^6 + 7*p^5 - 3*p^4 - p^2 - 4*p + 4)*hx + (a^4*p^2 + a^3*p^3 + 3*a^3*p + 4*a^3 + a^2*p^4 + a^2*p^3 - 4*a^2*p - 2*a^2 + a*p^4 + a*p^3 + 2*a*p - 2*a + 2*p^4 + p^3 + 2*p)*ha
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem ld4 : Lead p 4 (u1 a p) := by
  refine lead_of_cert hp (p^4 + p^3 + p^2 + 1) (-5*a^2*p^4 - 4*a^2*p^3 - 2*a^2*p^2 + 3*a^2*p - a^2 - 6*a*p^4 - 5*a*p^3 - 2*a*p^2 + 5*a*p - 7*p^4 - 6*p^3 - 3*p^2 + 5*p - 1) ⟨p^3 + p^2 + p,by ring⟩ ?_
  unfold u1
  linear_combination (-5*a^4*p^4 - 4*a^4*p^3 - 2*a^4*p^2 + 3*a^4*p - a^4 - a^3*p^4 - a^3*p^3 + 2*a^3*p + a^3 + 5*a^2*p^9 + 4*a^2*p^8 + 2*a^2*p^7 - 3*a^2*p^6 + a^2*p^5 - a^2*p^4 - a^2*p^3 - a^2*p^2 - a^2 + 6*a*p^9 + 5*a*p^8 + 2*a*p^7 - 5*a*p^6 + 7*a*p^4 + 6*a*p^3 + 3*a*p^2 - 5*a*p + a + 7*p^9 + 6*p^8 + 3*p^7 - 5*p^6 + p^5 - p^4 - p^3 - 2*p^2 - 3*p - 2)*hx + (5*a^3*p^4 + 4*a^3*p^3 + 2*a^3*p^2 - 3*a^3*p + a^3 - 4*a^2*p^4 - 3*a^2*p^3 - 2*a^2*p^2 + a^2*p - 2*a^2 + a*p^2 + 2*a*p + 2*a + 2*p^4 + p^3 - p)*ha
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem ld5 : Lead p 5 (J p) := by
  refine lead_of_cert hp (1) (0) ⟨0,by ring⟩ ?_
  unfold J
  linear_combination (0)*hx + (0)*ha
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem ld6 : Lead p 6 (u2 a p*u4 a p*J p) := by
  refine lead_of_cert hp (p^6 + p^5 + p^4 + p^3 + 1) (15*a^2*p^4 + 7*a^2*p^3 + 3*a^2*p^2 + 7*a^2*p - 2*a^2 + 19*a*p^4 + 9*a*p^3 + 4*a*p^2 + 10*a*p - 2*a + 25*p^4 + 11*p^3 + 6*p^2 + 12*p - 2) ⟨p^5 + p^4 + p^3 + p^2,by ring⟩ ?_
  unfold u2 u4 J
  linear_combination (a^8*p + a^8 + a^7*p^2 - a^7*p - 2*a^7 - a^6*p^6 - a^6*p^5 - a^6*p^4 - 15*a^6*p^3 - 9*a^6*p^2 - 4*a^6*p - 6*a^6 - a^5*p^7 + a^5*p^5 + a^5*p^4 + 11*a^5*p^3 + 6*a^5*p^2 + a^5*p + 2*a^5 + a^4*p^11 + a^4*p^10 + a^4*p^9 + 15*a^4*p^8 + 8*a^4*p^7 + 4*a^4*p^6 + 7*a^4*p^5 - 2*a^4*p^4 - a^4*p^3 - 2*a^4*p^2 + 2*a^4*p + 6*a^4 + a^3*p^12 + a^3*p^11 + 4*a^3*p^8 + 2*a^3*p^7 + 3*a^3*p^6 + 5*a^3*p^5 + 3*a^3*p^4 + 30*a^3*p^3 + 18*a^3*p^2 + 10*a^3*p + 13*a^3 - 14*a^2*p^13 - 6*a^2*p^12 - 3*a^2*p^11 - 7*a^2*p^10 + 2*a^2*p^9 + 5*a^2*p^8 + 4*a^2*p^7 + a^2*p^6 - 3*a^2*p^4 - 24*a^2*p^3 - 12*a^2*p^2 - 6*a^2*p - 9*a^2 - 19*a*p^13 - 10*a*p^12 - 6*a*p^11 - 12*a*p^10 - a*p^9 - 25*a*p^8 - 14*a*p^7 - 8*a*p^6 - 12*a*p^5 + 2*a*p^4 - a*p^3 - a*p^2 - 2*a*p - 5*a - 25*p^13 - 12*p^12 - 6*p^11 - 12*p^10 + 2*p^9 - p^8 - p^7 - p^6 - 3*p^5 - 4*p^4 - 3*p^3 - 2*p^2 - 4*p - 2)*hx + (-a^7*p - a^7 - a^6*p^2 + 2*a^6*p + 3*a^6 + a^5*p^4 + 15*a^5*p^3 + 10*a^5*p^2 + 3*a^5*p + 4*a^5 - 2*a^4*p^4 - 26*a^4*p^3 - 15*a^4*p^2 - 7*a^4*p - 10*a^4 + 3*a^3*p^4 + 12*a^3*p^3 + 6*a^3*p^2 + 3*a^3*p + 2*a^3 - 3*a^2*p^4 - a^2*p^3 - 2*a^2*p + a^2 + 3*a*p^4 + 3*a*p^3 + a*p^2 + 3*a*p + 2*a + p^4 + p^3)*ha
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem ld7 : Lead p 7 ((-1)) := by
  refine lead_of_cert hp (1) (-36*a^2*p^4 - 45*a*p^4 - 57*p^4) ⟨0,by ring⟩ ?_
  linear_combination (-36*a^8 + 63*a^7 + 36*a^6*p^5 - 30*a^6 - 27*a^5*p^5 + 72*a^5 - 36*a^4*p^10 + 3*a^4*p^5 - 127*a^4 - 9*a^3*p^10 - 69*a^3*p^5 + 59*a^3 + 36*a^2*p^15 - 12*a^2*p^10 + 58*a^2*p^5 - a^2 + 45*a*p^15 + 57*a*p^10 - a*p^5 + 57*p^15 - p^10)*hx + (36*a^7 - 99*a^6 + 93*a^5 - 30*a^4 + a^3 + 1)*ha
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem ld8 : Lead p 8 (H p) := by
  refine lead_of_cert hp (1) (0) ⟨0,by ring⟩ ?_
  unfold H
  linear_combination (0)*hx + (0)*ha
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem ld9 : Lead p 9 (u0 a p*u4 a p*u5 a p*u6 a p*H p) := by
  refine lead_of_cert hp (p^8 + p^7 + p^6 + p^4 + p + 1) (-29*a^2*p^4 + 22*a^2*p^3 + 5*a^2*p^2 - 31*a^2*p - 13*a^2 - 34*a*p^4 + 28*a*p^3 - 11*a*p^2 - 31*a*p - 21*a - 55*p^4 + 45*p^3 - 7*p^2 - 53*p + 2) ⟨p^7 + p^6 + p^5 + p^3 + 1,by ring⟩ ?_
  unfold u0 u4 u5 u6 H
  linear_combination (-a^14*p^2 - a^14*p - 2*a^14 + a^13*p^3 + 4*a^13*p^2 + 5*a^13*p + 10*a^13 + a^12*p^7 + a^12*p^6 + 2*a^12*p^5 + 2*a^12*p^4 - 2*a^12*p^3 - 6*a^12*p^2 - 10*a^12*p - 21*a^12 - a^11*p^8 - 3*a^11*p^7 - 4*a^11*p^6 - 8*a^11*p^5 - 9*a^11*p^4 - 4*a^11*p^3 + 3*a^11*p^2 + 12*a^11*p + 27*a^11 - a^10*p^12 - a^10*p^11 - 2*a^10*p^10 - 2*a^10*p^9 + a^10*p^8 + 3*a^10*p^7 + 6*a^10*p^6 + 13*a^10*p^5 + 14*a^10*p^4 + 14*a^10*p^3 + 3*a^10*p^2 - 16*a^10*p - 27*a^10 + a^9*p^13 + 2*a^9*p^12 + 3*a^9*p^11 + 6*a^9*p^10 + 7*a^9*p^9 + 5*a^9*p^8 - 6*a^9*p^6 - 14*a^9*p^5 - 11*a^9*p^4 - 18*a^9*p^3 - 3*a^9*p^2 + 26*a^9*p + 18*a^9 + a^8*p^17 + a^8*p^16 + 2*a^8*p^15 + 2*a^8*p^14 - a^8*p^12 - 3*a^8*p^11 - 7*a^8*p^10 - 7*a^8*p^9 - 9*a^8*p^8 - 3*a^8*p^7 + 10*a^8*p^6 + 13*a^8*p^5 - 15*a^8*p^4 + 52*a^8*p^3 - 2*a^8*p^2 - 59*a^8*p - 10*a^8 - a^7*p^18 - a^7*p^17 - 2*a^7*p^16 - 4*a^7*p^15 - 5*a^7*p^14 - 5*a^7*p^13 - a^7*p^12 + 3*a^7*p^11 + 7*a^7*p^10 + 4*a^7*p^9 + 9*a^7*p^8 - 16*a^7*p^6 - 5*a^7*p^5 + 28*a^7*p^4 - 88*a^7*p^3 - 11*a^7*p^2 + 71*a^7*p - 2*a^7 - a^6*p^22 - a^6*p^21 - 2*a^6*p^20 - 2*a^6*p^19 - a^6*p^18 + a^6*p^16 + 3*a^6*p^15 + 2*a^6*p^14 + 4*a^6*p^13 + 2*a^6*p^12 - 7*a^6*p^11 - 6*a^6*p^10 + 19*a^6*p^9 - 43*a^6*p^8 + 2*a^6*p^7 + 43*a^6*p^6 + 5*a^6*p^5 - 12*a^6*p^4 + 69*a^6*p^3 + 24*a^6*p^2 - 41*a^6*p + 49*a^6 + a^5*p^23 + a^5*p^21 + 2*a^5*p^20 + 3*a^5*p^19 + 4*a^5*p^18 + a^5*p^17 - 2*a^5*p^16 - 4*a^5*p^15 - 2*a^5*p^14 - 5*a^5*p^13 + 2*a^5*p^12 + 9*a^5*p^11 - a^5*p^10 - 9*a^5*p^9 + 45*a^5*p^8 + 13*a^5*p^7 - 28*a^5*p^6 + 7*a^5*p^5 + 66*a^5*p^4 - 90*a^5*p^3 + a^5*p^2 + 82*a^5*p - 73*a^5 - a^4*p^22 - a^4*p^21 - a^4*p^20 + a^4*p^19 - a^4*p^17 + 5*a^4*p^16 + 2*a^4*p^15 - 21*a^4*p^14 + 38*a^4*p^13 - 34*a^4*p^11 - 7*a^4*p^10 + 2*a^4*p^9 - 26*a^4*p^8 - 13*a^4*p^7 + 11*a^4*p^6 - 43*a^4*p^5 - 113*a^4*p^4 + 114*a^4*p^3 - 22*a^4*p^2 - 119*a^4*p + 33*a^4 - a^3*p^23 + 3*a^3*p^21 + 2*a^3*p^20 + 3*a^3*p^19 + 4*a^3*p^18 - 3*a^3*p^17 - 4*a^3*p^16 + 3*a^3*p^15 - 12*a^3*p^14 - 7*a^3*p^13 - 13*a^3*p^12 - 5*a^3*p^11 - 14*a^3*p^10 - 63*a^3*p^9 + 66*a^3*p^8 - 11*a^3*p^7 - 68*a^3*p^6 + 32*a^3*p^5 + 52*a^3*p^4 - 49*a^3*p^3 + 16*a^3*p^2 + 57*a^3*p - 3*a^3 + a^2*p^22 + 2*a^2*p^20 + 24*a^2*p^19 - 31*a^2*p^18 - 4*a^2*p^17 + 30*a^2*p^16 + 10*a^2*p^15 - 14*a^2*p^14 + 19*a^2*p^13 - 16*a^2*p^11 + 28*a^2*p^10 + 49*a^2*p^9 - 49*a^2*p^8 + 12*a^2*p^7 + 52*a^2*p^6 - a^2*p^5 + 3*a^2*p^4 + 6*a^2*p^3 - 3*a^2*p^2 - 8*a^2*p + a^2 + a*p^22 - 2*a*p^21 - 2*a*p^20 + 34*a*p^19 - 28*a*p^18 + 13*a*p^17 + 35*a*p^16 + 24*a*p^15 + 49*a*p^14 - 47*a*p^13 + 11*a*p^12 + 51*a*p^11 - 4*a*p^10 + 2*a*p^8 - a*p^7 - a*p^6 - a*p^5 - 5*a*p^4 - 4*a*p^3 - 3*a*p^2 - 2*a*p - p^20 + 55*p^19 - 42*p^18 + 7*p^17 + 51*p^16 - 4*p^15 + 2*p^13 - p^12 - p^11 - 2*p^10 - 3*p^9 - 2*p^8 - 3*p^7 - 2*p^6 - 2*p^5 - 2*p^4 - 6*p^3 - 4*p^2 + p - 2)*hx + (a^13*p^2 + a^13*p + 2*a^13 - a^12*p^3 - 5*a^12*p^2 - 6*a^12*p - 12*a^12 - 2*a^11*p^4 + 3*a^11*p^3 + 10*a^11*p^2 + 15*a^11*p + 31*a^11 + 11*a^10*p^4 + 2*a^10*p^3 - 7*a^10*p^2 - 20*a^10*p - 44*a^10 - 23*a^9*p^4 - 20*a^9*p^3 - 10*a^9*p^2 + 16*a^9*p + 30*a^9 + 21*a^8*p^4 + 38*a^8*p^3 + 26*a^8*p^2 - 12*a^8*p + 17*a^8 + 26*a^7*p^4 - 66*a^7*p^3 - 15*a^7*p^2 + 45*a^7*p - 60*a^7 - 89*a^6*p^4 + 100*a^6*p^3 - 11*a^6*p^2 - 98*a^6*p + 52*a^6 + 82*a^5*p^4 - 81*a^5*p^3 + 17*a^5*p^2 + 88*a^5*p - 17*a^5 - 26*a^4*p^4 + 27*a^4*p^3 - 7*a^4*p^2 - 33*a^4*p + 2*a^4 - 4*a^3*p^3 + a^3*p^2 + 5*a^3*p - 2*a^3 + a^2*p^4 - 4*a^2*p^2 - a^2*p + 2*a^2 - a*p^4 + a*p^3 + 5*a*p^2 + 2*a*p - a + 2*p^4 + p^3 + 1)*ha
end FctCube10.PCheck.Sm
end
section
-- C10PExtra
namespace FctCube10.PCheck.Sm
variable {R:Type} [CommRing R] [IsDomain R]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
def qu (a p:R) : R := -8*a^2*p^4 + 6*a^2*p^3 - 5*a^2*p^2 + 4*a^2*p - 3*a^2 - 10*a*p^4 + 8*a*p^3 - 6*a*p^2 + 5*a*p - 4*a - 12*p^4 + 10*p^3 - 8*p^2 + 6*p - 5
variable {a p:R} (ha:a^3=2) (hx:p^5=a-a^2) (hp:Prime p)
include ha hx hp
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem new5 : Lead p 5 (u2 a p*u4 a p) := by
  refine lead_of_cert hp (p^5 + p^4 + p^3 + 1) (6*a^2*p^4 + 6*a^2*p^3 - 3*a^2*p^2 - 5*a^2*p - 2*a^2 + 8*a*p^4 + 8*a*p^3 - 3*a*p^2 - 5*a*p - 2*a + 10*p^4 + 10*p^3 - 4*p^2 - 7*p - 3) ⟨p^4 + p^3 + p^2,by ring⟩ ?_
  unfold u2 u4
  linear_combination (-6*a^6*p - 6*a^6 + 4*a^5*p + 4*a^5 + 6*a^4*p^6 + 6*a^4*p^5 - 3*a^4*p^4 - 5*a^4*p^3 - 2*a^4*p^2 + a^4 + 2*a^3*p^6 + 2*a^3*p^5 + 13*a^3*p + 13*a^3 - 6*a^2*p^11 - 6*a^2*p^10 + 3*a^2*p^9 + 5*a^2*p^8 + 2*a^2*p^7 + 2*a^2*p^6 + 2*a^2*p^5 - a^2*p^4 - 2*a^2*p^3 - 8*a^2*p - 9*a^2 - 8*a*p^11 - 8*a*p^10 + 3*a*p^9 + 5*a*p^8 + 2*a*p^7 - 10*a*p^6 - 10*a*p^5 + 4*a*p^4 + 7*a*p^3 + 3*a*p^2 - 2*a*p - 3*a - 10*p^11 - 10*p^10 + 4*p^9 + 7*p^8 + 3*p^7 - p^6 - p^5 - 2*p^4 - 3*p^3 - 2*p^2 - 2*p - 2)*hx + (6*a^5*p + 6*a^5 - 10*a^4*p - 10*a^4 + 3*a^3*p^4 + 5*a^3*p^3 + 2*a^3*p^2 + 4*a^3*p + 3*a^3 - 3*a^2*p^4 - 5*a^2*p^3 - 2*a^2*p^2 - a^2*p + 2*a*p^4 + 3*a*p^3 + a*p^2 + 2*a*p + 2*a + p^4 + p^3)*ha
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem new6 : Lead p 6 (u2 a p*u4 a p*qu a p) := by
  refine lead_of_cert hp (p^6 + p^4 + 1) (-9*a^2*p^4 + 10*a^2*p^3 - 7*a^2*p^2 + 13*a^2*p - 7*a^2 - 11*a*p^4 + 13*a*p^3 - 9*a*p^2 + 17*a*p - 9*a - 14*p^4 + 16*p^3 - 11*p^2 + 21*p - 11) ⟨p^5 + p^3,by ring⟩ ?_
  unfold u2 u4 qu
  linear_combination (8*a^7 - 8*a^6*p^4 + 7*a^6*p^3 - 17*a^6*p^2 + 12*a^6*p - 15*a^6 - 8*a^5*p^5 - 12*a^5*p^4 - 8*a^5*p^3 - 2*a^5*p^2 + 3*a^5*p + 3*a^5 - 9*a^4*p^8 + 10*a^4*p^7 - 15*a^4*p^6 + a^4*p^5 - 20*a^4*p^4 - 10*a^4*p^2 + 14*a^4*p - 45*a^4 - 2*a^3*p^8 + 3*a^3*p^7 - 12*a^3*p^6 - 2*a^3*p^5 + 8*a^3*p^4 - 7*a^3*p^3 + 36*a^3*p^2 - 19*a^3*p + 29*a^3 + 9*a^2*p^13 - 10*a^2*p^12 + 7*a^2*p^11 - 13*a^2*p^10 + 7*a^2*p^9 - 3*a^2*p^8 + 3*a^2*p^7 - 14*a^2*p^6 + 20*a^2*p^5 + 6*a^2*p^4 + 28*a^2*p^3 + 3*a^2*p^2 + 3*a^2*p - 7*a^2 + 11*a*p^13 - 13*a*p^12 + 9*a*p^11 - 17*a*p^10 + 9*a*p^9 + 14*a*p^8 - 16*a*p^7 + 11*a*p^6 + a*p^5 + 17*a*p^4 + 17*a*p^3 + 20*a*p^2 - 17*a*p + 56*a + 14*p^13 - 16*p^12 + 11*p^11 - 21*p^10 + 11*p^9 - p^8 - p^7 + 10*p^5 - 10*p^4 + 7*p^3 - 6*p^2 + 3*p)*hx + (-8*a^6 + 8*a^5*p^4 - 7*a^5*p^3 + 17*a^5*p^2 - 12*a^5*p + 23*a^5 + 4*a^4*p^4 + 15*a^4*p^3 - 15*a^4*p^2 + 9*a^4*p - 18*a^4 + 10*a^3*p^4 - 12*a^3*p^3 + 9*a^3*p^2 - 14*a^3*p + 32*a^3 - 16*a^2*p^4 - 6*a^2*p^3 - 16*a^2*p^2 + 11*a^2*p - 28*a^2 + 12*a*p^4 - 13*a*p^3 + 4*a*p^2 - 3*a*p - 3*a + 7*p^4 - 5*p^3 + 4*p^2 - 3*p + 3)*ha
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem new8 : Lead p 8 (u0 a p*u4 a p*u5 a p*u6 a p) := by
  refine lead_of_cert hp (p^8 + p^7 + p^6 + p^4 + p + 1) (-2*a^2*p^4 - 30*a^2*p^3 - 10*a^2*p^2 + 10*a^2*p - 9*a^2 - 3*a*p^4 - 37*a*p^3 - 12*a*p^2 + 13*a*p - 9*a - 3*p^4 - 47*p^3 - 14*p^2 + 16*p - 12) ⟨p^7 + p^6 + p^5 + p^3 + 1,by ring⟩ ?_
  unfold u0 u4 u5 u6
  linear_combination (-2*a^8*p^2 - 30*a^8*p - 9*a^8 + 3*a^7*p^2 + 52*a^7*p + 17*a^7 + 2*a^6*p^7 + 30*a^6*p^6 + 9*a^6*p^5 - 11*a^6*p^4 + 7*a^6*p^3 - 2*a^6*p^2 - 27*a^6*p - 8*a^6 - a^5*p^7 - 22*a^5*p^6 - 8*a^5*p^5 + 8*a^5*p^4 - 7*a^5*p^3 + 5*a^5*p^2 + 64*a^5*p + 17*a^5 - 2*a^4*p^12 - 30*a^4*p^11 - 10*a^4*p^10 + 10*a^4*p^9 - 9*a^4*p^8 - a^4*p^7 + 3*a^4*p^6 - a^4*p^5 - a^4*p^4 + 2*a^4*p^3 - 6*a^4*p^2 - 105*a^4*p - 33*a^4 - a^3*p^12 - 7*a^3*p^11 - 2*a^3*p^10 + 3*a^3*p^9 - 3*a^3*p^7 - 58*a^3*p^6 - 16*a^3*p^5 + 22*a^3*p^4 - 13*a^3*p^3 + 8*a^3*p^2 + 53*a^3*p + 15*a^3 + 2*a^2*p^17 + 30*a^2*p^16 + 10*a^2*p^15 - 10*a^2*p^14 + 9*a^2*p^13 - 10*a^2*p^11 - 2*a^2*p^10 + 3*a^2*p^9 - 3*a^2*p^8 + 4*a^2*p^7 + 48*a^2*p^6 + 17*a^2*p^5 - 13*a^2*p^4 + 16*a^2*p^3 - 3*a^2*p^2 - 8*a^2*p + a^2 + 3*a*p^17 + 37*a*p^16 + 12*a*p^15 - 13*a*p^14 + 9*a*p^13 + 3*a*p^12 + 47*a*p^11 + 14*a*p^10 - 16*a*p^9 + 12*a*p^8 - a*p^7 - a*p^6 - a*p^5 - 5*a*p^4 - 4*a*p^3 - 3*a*p^2 - 2*a*p + 3*p^17 + 47*p^16 + 14*p^15 - 16*p^14 + 12*p^13 - p^12 - p^11 - 2*p^10 - 3*p^9 - 2*p^8 - 3*p^7 - 2*p^6 - 2*p^5 - 2*p^4 - 6*p^3 - 4*p^2 + p - 2)*hx + (2*a^7*p^2 + 30*a^7*p + 9*a^7 - 5*a^6*p^2 - 82*a^6*p - 26*a^6 + 11*a^5*p^4 - 7*a^5*p^3 + 5*a^5*p^2 + 79*a^5*p + 25*a^5 - 19*a^4*p^4 + 14*a^4*p^3 - 3*a^4*p^2 - 31*a^4*p - 7*a^4 + 8*a^3*p^4 - 9*a^3*p^3 + a^3*p^2 + 5*a^3*p - 2*a^3 + a^2*p^4 - 4*a^2*p^2 - a^2*p + 2*a^2 - a*p^4 + a*p^3 + 5*a*p^2 + 2*a*p - a + 2*p^4 + p^3 + 1)*ha
end FctCube10.PCheck.Sm
end
section
-- C10PPoly
namespace FctCube10.PCheck
def poly {R : Type} [CommRing R] (t A B C D E : R) : R :=
  let u := A^5+5*t*(E*B+D*C)*A^3+5*t^2*(E^2*C+E*D^2)*A^2
   +5*(t*C*B^3 + t^2*E^2*B^2+t^2*D^2*C^2+t^3*E^3*D)*A
   +5*t^2*(E*C^2+D^2*C)*B^2+5*t^3*E^3*C*B+t^2*C^5+5*t^3*E*D^3*C+t^4*E^5
  let v := 5*t*(D*B^2+C^2*B)*A^2+5*t^2*(E*D*C*B + D^3*B+E*C^3)*A
   + t*B^5+5*t^2*E*D*B^3+5*t^2*D*C^3*B+5*t^3*E^2*D^2*B
   +5*t^3*E^2*D*C^2+t^3*D^5
  u-v
end FctCube10.PCheck
end
section
-- C10PModel
open NumberField FctCube10.PureCubic
namespace FctCube10.PCheck
noncomputable section
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
def enc {R : Type} [CommRing R] (β : R) (u v w:ℤ) : R :=
  u + v*β + w*β^2
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
def Model {R : Type} [CommRing R] (β:R) (d:ℕ) (x:K) (r:R) : Prop :=
  ∃ u v w:ℤ, x=enc a u v w ∧ r=enc β u v w ∧ |u|≤d ∧ |v|≤d ∧ |w|≤d
variable {R : Type} [CommRing R] {β:R} {d e:ℕ} {x y:K} {r s:R}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Model.weaken (h:Model β d x r) (hle:d≤e) : Model β e x r := by
  obtain ⟨i,j,k,hx,hr,hi,hj,hk⟩ := h
  exact ⟨i,j,k,hx,hr,by omega,by omega,by omega⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Model.add (h:Model β d x r) (g:Model β e y s) : Model β (d+e) (x+y) (r+s) := by
  obtain ⟨i,j,k,hx,hr,hi,hj,hk⟩ := h
  obtain ⟨l,m,n,hy,hs,hl,hm,hn⟩ := g
  refine ⟨i+l,j+m,k+n,?_,?_,?_,?_,?_⟩
  · rw [hx,hy];simp only [enc,Int.cast_add];ring
  · rw [hr,hs];simp only [enc,Int.cast_add];ring
  · rw [Nat.cast_add];exact (abs_add_le _ _).trans (add_le_add hi hl)
  · rw [Nat.cast_add];exact (abs_add_le _ _).trans (add_le_add hj hm)
  · rw [Nat.cast_add];exact (abs_add_le _ _).trans (add_le_add hk hn)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Model.sub (h:Model β d x r) (g:Model β e y s) : Model β (d+e) (x-y) (r-s) := by
  obtain ⟨i,j,k,hx,hr,hi,hj,hk⟩ := h
  obtain ⟨l,m,n,hy,hs,hl,hm,hn⟩ := g
  refine ⟨i-l,j-m,k-n,?_,?_,?_,?_,?_⟩
  · rw [hx,hy];simp only [enc,Int.cast_sub];ring
  · rw [hr,hs];simp only [enc,Int.cast_sub];ring
  · rw [Nat.cast_add];exact (abs_sub _ _).trans (add_le_add hi hl)
  · rw [Nat.cast_add];exact (abs_sub _ _).trans (add_le_add hj hm)
  · rw [Nat.cast_add];exact (abs_sub _ _).trans (add_le_add hk hn)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem enc_mul (hb:β^3=2) (i j k l m n:ℤ) :
    enc β i j k * enc β l m n =
    enc β (i*l+2*(j*n+k*m)) (i*m+j*l+2*k*n) (i*n+j*m+k*l) := by
  unfold enc;push_cast
  linear_combination ((j:R)*n+k*m+β*k*n)*hb
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Model.mul (hb:β^3=2) (h:Model β d x r) (g:Model β e y s) :
    Model β (5*d*e) (x*y) (r*s) := by
  obtain ⟨i,j,k,hx,hr,hi,hj,hk⟩ := h
  obtain ⟨l,m,n,hy,hs,hl,hm,hn⟩ := g
  refine ⟨i*l+2*(j*n+k*m),i*m+j*l+2*k*n,i*n+j*m+k*l,?_,?_,?_,?_,?_⟩
  · rw [hx,hy,enc_mul (sub_eq_zero.mp a_relation)]
  · rw [hr,hs,enc_mul hb]
  · push_cast
    have hu := abs_add_le (i*l) (2*(j*n+k*m))
    simp only [abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤2)] at hu
    refine hu.trans ?_
    refine (add_le_add (mul_le_mul hi hl (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by decide : 0 ≤ (2:ℤ)))).trans ?_
    rw [abs_mul,abs_mul,show 5*(d:ℤ)*e = d*(e:ℤ) + 2*(d*(e:ℤ)+d*(e:ℤ)) by ring]
    gcongr
  · push_cast
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤2)]
    refine le_trans (b:=(d:ℤ)*e+d*e+2*d*e) ?_ (by nlinarith)
    gcongr
  · push_cast
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul,abs_mul,abs_mul]
    refine le_trans (b:=(d:ℤ)*e+d*e+d*e) ?_ (by nlinarith)
    gcongr
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
def weight (d:ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 5*weight d n*d
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Model.pow (hb:β^3=2) (n:ℕ) (h:Model β d x r) :
    Model β (weight d n) (x^n) (r^n) := by
  induction n with
  | zero => rw [weight];refine ⟨1,0,0,by simp [enc],by simp [enc],by decide,by decide,by decide⟩
  | succ n ih => rw [pow_succ,pow_succ,weight];exact ih.mul hb h
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem model_five (β:R) : Model β 5 5 5 :=
  ⟨5,0,0,by norm_num [enc],by norm_num [enc],by decide,by decide,by decide⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem poly_model (hb:β^3=2) {t A B C D E:K} {t' A' B' C' D' E':R}
    (ht:Model β 2 t t') (hA:Model β 512 A A') (hB:Model β 512 B B')
    (hC:Model β 512 C C') (hD:Model β 512 D D') (hE:Model β 512 E E') :
    Model β (2^100) (poly t A B C D E) (poly t' A' B' C' D' E') := by
  have hh := (Model.sub (Model.add (Model.add (Model.add (Model.add (Model.add (Model.add (Model.add (Model.add (Model.pow hb 5 hA) (Model.mul hb (Model.mul hb (Model.mul hb (model_five β) ht) (Model.add (Model.mul hb hE hB) (Model.mul hb hD hC))) (Model.pow hb 3 hA))) (Model.mul hb (Model.mul hb (Model.mul hb (model_five β) (Model.pow hb 2 ht)) (Model.add (Model.mul hb (Model.pow hb 2 hE) hC) (Model.mul hb hE (Model.pow hb 2 hD)))) (Model.pow hb 2 hA))) (Model.mul hb (Model.mul hb (model_five β) (Model.add (Model.add (Model.add (Model.mul hb (Model.mul hb ht hC) (Model.pow hb 3 hB)) (Model.mul hb (Model.mul hb (Model.pow hb 2 ht) (Model.pow hb 2 hE)) (Model.pow hb 2 hB))) (Model.mul hb (Model.mul hb (Model.pow hb 2 ht) (Model.pow hb 2 hD)) (Model.pow hb 2 hC))) (Model.mul hb (Model.mul hb (Model.pow hb 3 ht) (Model.pow hb 3 hE)) hD))) hA)) (Model.mul hb (Model.mul hb (Model.mul hb (model_five β) (Model.pow hb 2 ht)) (Model.add (Model.mul hb hE (Model.pow hb 2 hC)) (Model.mul hb (Model.pow hb 2 hD) hC))) (Model.pow hb 2 hB))) (Model.mul hb (Model.mul hb (Model.mul hb (Model.mul hb (model_five β) (Model.pow hb 3 ht)) (Model.pow hb 3 hE)) hC) hB)) (Model.mul hb (Model.pow hb 2 ht) (Model.pow hb 5 hC))) (Model.mul hb (Model.mul hb (Model.mul hb (Model.mul hb (model_five β) (Model.pow hb 3 ht)) hE) (Model.pow hb 3 hD)) hC)) (Model.mul hb (Model.pow hb 4 ht) (Model.pow hb 5 hE))) (Model.add (Model.add (Model.add (Model.add (Model.add (Model.add (Model.add (Model.mul hb (Model.mul hb (Model.mul hb (model_five β) ht) (Model.add (Model.mul hb hD (Model.pow hb 2 hB)) (Model.mul hb (Model.pow hb 2 hC) hB))) (Model.pow hb 2 hA)) (Model.mul hb (Model.mul hb (Model.mul hb (model_five β) (Model.pow hb 2 ht)) (Model.add (Model.add (Model.mul hb (Model.mul hb (Model.mul hb hE hD) hC) hB) (Model.mul hb (Model.pow hb 3 hD) hB)) (Model.mul hb hE (Model.pow hb 3 hC)))) hA)) (Model.mul hb ht (Model.pow hb 5 hB))) (Model.mul hb (Model.mul hb (Model.mul hb (Model.mul hb (model_five β) (Model.pow hb 2 ht)) hE) hD) (Model.pow hb 3 hB))) (Model.mul hb (Model.mul hb (Model.mul hb (Model.mul hb (model_five β) (Model.pow hb 2 ht)) hD) (Model.pow hb 3 hC)) hB)) (Model.mul hb (Model.mul hb (Model.mul hb (Model.mul hb (model_five β) (Model.pow hb 3 ht)) (Model.pow hb 2 hE)) (Model.pow hb 2 hD)) hB)) (Model.mul hb (Model.mul hb (Model.mul hb (Model.mul hb (model_five β) (Model.pow hb 3 ht)) (Model.pow hb 2 hE)) hD) (Model.pow hb 2 hC))) (Model.mul hb (Model.pow hb 3 ht) (Model.pow hb 5 hD))))
  exact hh.weaken (by decide +kernel)
end
end FctCube10.PCheck
end
section
-- C10PEncode
open NumberField FctCube10.PureCubic
namespace FctCube10.PCheck
noncomputable section
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
abbrev Res := ZMod M
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
theorem mpos : 0<M := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
theorem beta3 : (b:Res)^3=2 := by
  rw [←Nat.cast_pow,show b^3=M+2 by decide +kernel,Nat.cast_add,CharP.cast_eq_zero Res M]
  norm_num
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
theorem model_twist (plus:Bool) :
    Model (b:Res) 2 (-((twist plus):K)) ((t plus:ℕ):Res) := by
  cases plus
  · refine ⟨0,-1,1,?_,?_,by decide,by decide,by decide⟩
    · change -((algebraMap (𝓞 K) K) (A-A^2)) = _
      rw [map_sub,map_pow]
      change -(a-a^2) = _
      norm_num [enc];ring
    · change ((b*b-b:ℕ):Res) = _
      rw [Nat.cast_sub (by decide +kernel)]
      norm_num [enc];ring
  · refine ⟨-2,-1,2,?_,?_,by decide,by decide,by decide⟩
    · change -((algebraMap (𝓞 K) K) (2+A-2*A^2)) = _
      simp only [map_sub,map_pow,map_add,map_ofNat,map_mul]
      change -(2+a-2*a^2) = _
      norm_num [enc];ring
    · change ((2*b*b-b-2:ℕ):Res) = _
      rw [Nat.cast_sub (by decide +kernel),Nat.cast_sub (by decide +kernel)]
      norm_num [enc];ring
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
theorem bias_val : (bias:Res) = -512*(1+(b:Res)+b*b) := by
  rw [bias,Nat.cast_sub (by decide +kernel),CharP.cast_eq_zero Res M]
  push_cast;ring
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
theorem model_j (Y:ℕ) : Model (b:Res) 512 (tri K a Y) (j Y:Res) := by
  let i := Nat.mod Y 1024
  let l := Nat.mod (Nat.div Y 1024) 1024
  let k := Nat.mod (Nat.div Y 1048576) 1024
  have hi : i<1024:=Nat.mod_lt _ (by decide)
  have hl : l<1024:=Nat.mod_lt _ (by decide)
  have hk : k<1024:=Nat.mod_lt _ (by decide)
  refine ⟨(i:ℤ)-512,(l:ℤ)-512,(k:ℤ)-512,?_,?_,?_,?_,?_⟩
  · simp only [enc,tri,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat];rfl
  · change (( (i+l*b+k*(b*b)+bias) % M:ℕ):Res) = _
    rw [←CharP.natCast_eq_natCast_mod Res M,Nat.cast_add,bias_val]
    unfold enc;push_cast;ring
  all_goals rw [abs_le];omega
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
theorem ret_val (t A B C D E:ℕ) :
    (ret t A B C D E:Res) = poly (t:Res) A B C D E + H ∧ ret t A B C D E<M := by
  let u := A^5+5*t*(E*B+D*C)*A^3+5*t^2*(E^2*C+E*D^2)*A^2
   +5*(t*C*B^3 + t^2*E^2*B^2+t^2*D^2*C^2+t^3*E^3*D)*A
   +5*t^2*(E*C^2+D^2*C)*B^2+5*t^3*E^3*C*B+t^2*C^5+5*t^3*E*D^3*C+t^4*E^5
  let v := 5*t*(D*B^2+C^2*B)*A^2+5*t^2*(E*D*C*B + D^3*B+E*C^3)*A
   + t*B^5+5*t^2*E*D*B^3+5*t^2*D*C^3*B+5*t^3*E^2*D^2*B
   +5*t^3*E^2*D*C^2+t^3*D^5
  constructor
  · change (((u+H+(M-v % M)) % M:ℕ):Res) = _
    rw [←CharP.natCast_eq_natCast_mod Res M,Nat.cast_add,Nat.cast_add,
      Nat.cast_sub (Nat.mod_lt _ mpos).le,CharP.cast_eq_zero Res M,
      ←CharP.natCast_eq_natCast_mod Res M]
    simp only [u,v,poly,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    abel
  · exact Nat.mod_lt _ mpos
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
def code (plus:Bool) (Y:ℕ) : ℕ :=
  ret (t plus) (j Y) (j (Y/2^30)) (j (Y/2^60)) (j (Y/2^90)) (j (Y/2^120))
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
def valPoly (plus:Bool) (Y:ℕ) : K :=
  poly (-((twist plus):K)) (tri K a Y) (tri K a (Y/2^30)) (tri K a (Y/2^60))
    (tri K a (Y/2^90)) (tri K a (Y/2^120))
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
theorem model_code (plus:Bool) (Y:ℕ) :
    Model (b:Res) (2^100) (valPoly plus Y) ((code plus Y:Res)-H) := by
  unfold code valPoly
  rw [(ret_val _ _ _ _ _ _).1,add_sub_cancel_right]
  exact poly_model beta3 (model_twist plus) (model_j _) (model_j _) (model_j _)
    (model_j _) (model_j _)
end
end FctCube10.PCheck
end
