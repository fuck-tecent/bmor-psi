import Mathlib

section
noncomputable section
namespace Reflect17
open MeasureTheory

theorem first (a b c : ℝ) (φ d d' : ℝ → ℝ) (hab : a ≤ b) (hc : 0 < c)
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (d x) x)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt d (d' x) x)
    (hd' : ContinuousOn d' (Set.Icc a b)) (hn : ∀ x ∈ Set.Icc a b, d' x ≤ 0)
    (hlo : ∀ x ∈ Set.Icc a b, c ≤ |d x|) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (φ x:ℂ))‖ ≤ 4 / c := by
  let E := fun x => Complex.exp (Complex.I * (φ x:ℂ))
  let H := fun x => (d x)⁻¹
  let G := fun x => -d' x / (d x)^2
  have hne (x : ℝ) (hx : x ∈ Set.Icc a b) : d x ≠ 0 := abs_pos.mp (hc.trans_le (hlo x hx))
  have he (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hE (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivAt E (E x * (Complex.I * (d x:ℂ))) x :=
    ((hφ x hx).ofReal_comp.const_mul Complex.I).cexp
  have hH (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt H (G x) x :=
    (hd x hx).inv (hne x hx)
  have hEc : ContinuousOn E (Set.Icc a b) :=
    fun x hx => (hE x hx).continuousAt.continuousWithinAt
  have hdc : ContinuousOn d (Set.Icc a b) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Set.Icc a b) :=
    hd'.neg.div (hdc.pow 2) (fun x hx => pow_ne_zero _ (hne x hx))
  have hiG : IntervalIntegrable G volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have hiE : IntervalIntegrable (fun x => Complex.I * E x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.mul hEc
  have hiEG : IntervalIntegrable (fun x => E x * (G x:ℂ)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hEc.mul (Complex.continuous_ofReal.comp_continuousOn hGc)
  have hprod (x : ℝ) (hx : x ∈ Set.uIcc a b) :
      HasDerivAt (fun x => E x * (H x:ℂ)) (Complex.I * E x + E x * (G x:ℂ)) x := by
    rw [Set.uIcc_of_le hab] at hx
    have h := (hE x hx).mul (hH x hx).ofReal_comp
    have h0 : (d x:ℂ) ≠ 0 := by exact_mod_cast hne x hx
    have heq : E x * (Complex.I * (d x:ℂ)) * (H x:ℂ) = Complex.I * E x := by
      unfold H
      rw [Complex.ofReal_inv]
      field_simp
    rwa [heq] at h
  have hmain := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hiE.add hiEG)
  change (∫ x in a..b, Complex.I * E x + E x * (G x:ℂ)) = _ at hmain
  rw [intervalIntegral.integral_add hiE hiEG, intervalIntegral.integral_const_mul] at hmain
  have hGb : ‖∫ x in a..b, E x * (G x:ℂ)‖ ≤ H b - H a := by
    have heq : (∫ x in a..b, G x) = H b - H a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (by rw [Set.uIcc_of_le hab];exact hH) hiG
    rw [← heq]
    apply intervalIntegral.norm_integral_le_of_norm_le hab _ hiG
    apply Filter.Eventually.of_forall
    intro x hx
    have hp : 0 ≤ G x := div_nonneg
      (neg_nonneg.mpr (hn x (Set.Ioc_subset_Icc_self hx))) (sq_nonneg _)
    rw [norm_mul,he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,one_mul]
  have hh (x : ℝ) (hx : x ∈ Set.Icc a b) : |H x| ≤ 1/c := by
    rw [show H x = (d x)⁻¹ from rfl,abs_inv,one_div]
    simpa only [one_div] using one_div_le_one_div_of_le hc (hlo x hx)
  have ha := hh a (Set.left_mem_Icc.mpr hab)
  have hb := hh b (Set.right_mem_Icc.mpr hab)
  have hmain' := eq_sub_of_add_eq hmain
  have hsize := norm_sub_le (E b * (H b:ℂ)) (E a * (H a:ℂ))
  rw [norm_mul,norm_mul,he,he,one_mul,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs] at hsize
  change ‖∫ x in a..b, E x‖ ≤ _
  rw [← one_mul ‖∫ x in a..b, E x‖, ← Complex.norm_I, ← norm_mul, hmain']
  refine (norm_sub_le _ _).trans ?_
  rw [show (4:ℝ) / c = 4 * (1/c) by ring]
  linarith only [hsize,hGb,ha,hb,le_abs_self (H b),neg_le_abs (H a)]

end Reflect17
end
end

section
namespace Reflect17
open Finset MeasureTheory
noncomputable section
namespace Aux
def e (y : ℝ) : ℂ := Complex.exp (Complex.I * (y:ℂ))

def coeff (a : ℕ → ℂ) (u : ℝ) (m : ℕ) : ℂ :=
  a m * e (-Real.log m * u) / (Real.sqrt m:ℂ)

def F (a : ℕ → ℂ) (K : ℕ) (u : ℝ) :=
  ∑ m ∈ Icc 1 K, a m * e (-Real.log m * u) / (Real.sqrt m:ℂ)

def phase (s b t : ℝ) := b+t*(1-Real.log (s*t/(2*Real.pi)))

def defect (s : ℝ) (K : ℕ) (a : ℕ → ℂ) (u b x : ℝ) :=
  let T := Real.pi*(K:ℝ)/(2*s)
  F a K (u+T*(1+x)) - e (phase s b (T*(1+x)))*star (F a K (u+T*(1+x)))

def window (K : ℕ) (M δ : ℝ) := (Icc 1 K).filter fun (m : ℕ) => |(m:ℝ)-M| ≤ δ*M

def poly (S : Finset ℕ) (c : ℕ → ℂ) (M x : ℝ) :=
  ∑ m ∈ S, star (c m)*e (M*Real.log m*x)

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simp [e, Complex.norm_exp]

lemma star_e (x : ℝ) : star (e x) = e (-x) := by
  rw [e, Complex.star_def, ← Complex.exp_conj, map_mul]
  simp [e]

lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp only [e,Complex.ofReal_add,mul_add,Complex.exp_add]

lemma norm_coeff {a : ℕ → ℂ} (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ = 1) (u : ℝ)
    {m : ℕ} (hm : 1 ≤ m) : ‖coeff a u m‖ = 1 / Real.sqrt m := by
  rw [coeff,norm_div,norm_mul,norm_e,ha m hm,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

lemma F_eq (a : ℕ → ℂ) (K : ℕ) (u t : ℝ) :
    F a K (u+t) = ∑ m ∈ Icc 1 K, coeff a u m * e (-Real.log m * t) := by
  apply sum_congr rfl
  intro m _
  rw [mul_add,e_add,coeff]
  ring

lemma mass_bound (K : ℕ) : (∑ m ∈ Icc 1 K, 1 / Real.sqrt m) ≤ 2 * Real.sqrt K := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hint : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    rw [hint, sum_insert (by simp)]
    have h : 0 < Real.sqrt ((k:ℝ)+1) := by positivity
    push_cast
    have hi : 1 / Real.sqrt ((k:ℝ)+1) ≤ 2*Real.sqrt ((k:ℝ)+1) - 2*Real.sqrt k := by
      apply (div_le_iff₀ h).mpr
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ)+1),
        Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ)),
        sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt k)]
    linarith

lemma cont_F (a : ℕ → ℂ) (K : ℕ) : Continuous (F a K) := by
  unfold F e
  fun_prop

lemma cont_phase (s b : ℝ) (hs : 0 < s) : ContinuousOn (phase s b) (Set.Ioi 0) := by
  have ne (x : ℝ) (hx : x ∈ Set.Ioi (0:ℝ)) : s*x/(2*Real.pi) ≠ 0 := by
    change 0 < x at hx
    positivity
  unfold phase
  fun_prop (disch := exact ne _ ‹_›)

lemma cont_e : Continuous e := by unfold e; fun_prop

lemma cont_defect (s : ℝ) (hs : 0 < s) (K : ℕ) (hK : 4 ≤ K) (a : ℕ → ℂ) (u b : ℝ) :
    ContinuousOn (defect s K a u b) (Set.Icc (0:ℝ) 1) := by
  have h0 : 0 < (K:ℝ) := by exact_mod_cast show 0 < K by omega
  let T := Real.pi*(K:ℝ)/(2*s)
  let g : ℝ → ℝ := fun x => T*(1+x)
  have hg : Continuous g := by unfold g; fun_prop
  have hp : Set.MapsTo g (Set.Icc (0:ℝ) 1) (Set.Ioi 0) := by
    intro x hx
    have hxp := hx.1
    change 0 < T*(1+x)
    unfold T
    positivity
  have h1 := ((cont_F a K).comp (continuous_const.add hg : Continuous (fun x => u+g x))).continuousOn
      (s := Set.Icc (0:ℝ) 1)
  exact h1.sub ((cont_e.comp_continuousOn ((cont_phase s b hs).comp hg.continuousOn hp)).mul h1.star)

lemma cont_poly (S : Finset ℕ) (c : ℕ → ℂ) (M : ℝ) : Continuous (poly S c M) := by
  unfold poly e
  fun_prop

end Aux

end
end Reflect17
end

section
noncomputable section
namespace Reflect17.Aux

private lemma linear_d (M x : ℝ) : HasDerivAt (fun t : ℝ => M*t) M x := by
  simpa only [mul_one] using (hasDerivAt_id' x).const_mul M

theorem refl (s b M z l r c : ℝ) (hs : 0 < s) (hm : 0 < M) (hl : 0 < l) (hr : l ≤ r)
    (hc : 0 < c) (hgap : ∀ x∈Set.Icc l r, c ≤ |z - Real.log (s*(M*x)/(2*Real.pi))|) :
    ‖∫ x in l..r, e (phase s b (M*x) + z*(M*x))‖ ≤ 4/(M*c) := by
  let L := fun x => Real.log (s*(M*x)/(2*Real.pi))
  have hd (x : ℝ) (hx : x ∈ Set.Icc l r) : HasDerivAt L (1/x) x := by
    have hx' := hl.trans_le hx.1
    have hp : s*(M*x)/(2*Real.pi) ≠ 0 := by positivity
    have h := (((linear_d M x).const_mul s).div_const (2*Real.pi)).log hp
    have he : s*M/(2*Real.pi)/(s*(M*x)/(2*Real.pi)) = 1/x := by
      have hπ := Real.pi_pos
      field_simp
    rwa [he] at h
  apply first l r (M*c) (fun x => phase s b (M*x) + z*(M*x))
    (fun x => M*(z-L x)) (fun x => -M/x) hr (by positivity)
  · intro x hx
    have hx' := hl.trans_le hx.1
    have h := (((linear_d M x).mul ((hd x hx).const_sub 1)).const_add b).add
      ((linear_d M x).const_mul z)
    have he : M * (1 - L x) + M*x * -(1/x) + z*M = M*(z-L x) := by
      field_simp
      ring
    rwa [he] at h
  · intro x hx
    have he : M * -(1/x) = -M/x := by ring
    rw [← he]
    exact ((hd x hx).const_sub z).const_mul M
  · exact continuousOn_const.div continuousOn_id (fun x hx => (hl.trans_le hx.1).ne')
  · intro x hx
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) (hl.trans_le hx.1).le
  · intro x hx
    rw [abs_mul,abs_of_pos hm]
    exact mul_le_mul_of_nonneg_left (hgap x hx) hm.le

theorem direct (M z l r c : ℝ) (hm : 0 < M) (hr : l ≤ r) (hc : 0 < c)
    (hgap : c ≤ |z|) : ‖∫ x in l..r, e (z*(M*x))‖ ≤ 4/(M*c) := by
  apply first l r (M*c) (fun x => z*(M*x)) (fun _ => z*M) (fun _ => 0) hr (by positivity)
  · exact fun x _ => (linear_d M x).const_mul z
  · exact fun x _ => hasDerivAt_const x (z*M)
  · exact continuousOn_const
  · exact fun _ _ => le_rfl
  · intro x _
    rw [abs_mul,abs_of_pos hm,mul_comm]
    exact mul_le_mul_of_nonneg_right hgap hm.le

end Reflect17.Aux
end
end

section
namespace Reflect17

private lemma relative_log {A B d : ℝ} (ha : 0 < A) (hb : 0 < B)
    (h : B ≤ (1-d)*A) : d ≤ Real.log A - Real.log B := by
  have he := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at he
  linarith only [he, (div_le_iff₀ ha).mpr h]

theorem direct_gap (n m : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 105) (hm : 1 ≤ m)
    (hne : m ≠ n) : (1:ℝ)/200 ≤ |Real.log n - Real.log m| := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (n:ℝ) ≤ 105 := by exact_mod_cast hn'
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rcases lt_or_gt_of_ne hne with h | h
  · have hmn : (m:ℝ)+1 ≤ n := by exact_mod_cast h
    exact le_trans (relative_log hn0 hm0 (by linarith)) (le_abs_self _)
  · have hnm : (n:ℝ)+1 ≤ m := by exact_mod_cast h
    rw [abs_sub_comm]
    exact le_trans (relative_log hm0 hn0 (by linarith)) (le_abs_self _)

private lemma rescaled_gap {s M A B x : ℝ} (n : ℕ)
    (hs : 0 < s) (hM : 0 < M)
    (hx : x ∈ Set.Icc (A*(2*Real.pi*n/s)) (B*(2*Real.pi*n/s))) :
    A*(M*n) ≤ s*(M*x)/(2*Real.pi) ∧ s*(M*x)/(2*Real.pi) ≤ B*(M*n) := by
  have he (y : ℝ) : y * (M*n) = s * (M*(y*(2*Real.pi*n/s))) / (2*Real.pi) := by
    field_simp
  constructor
  · rw [he A];gcongr; exact hx.1
  · rw [he B];gcongr; exact hx.2

theorem refl_gap (n m : ℕ) (s M δ η x : ℝ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hs : 0 < s) (hM : 0 < M) (hd : 0 < δ) (he : 0 < η) (hd' : δ < 1) (he' : η < 1)
    (ho : δ*M < |(m:ℝ)-M|)
    (hx : x ∈ Set.Icc ((1-δ*(1-η))*(2*Real.pi*n/s)) ((1+δ*(1-η))*(2*Real.pi*n/s))) :
    δ*η/200 ≤ |Real.log n + Real.log m - Real.log (s*(M*x)/(2*Real.pi))| := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hc : 0 < M*n := mul_pos hM hn0
  have hv : 0 ≤ 1-δ*η/200 := by nlinarith
  have he2 : 0 < 1-δ*(1-η) := by nlinarith
  obtain ⟨h₁,h₂⟩ := rescaled_gap n hs hM hx
  have ht := lt_of_lt_of_le (mul_pos he2 hc) h₁
  rw [← Real.log_mul hn0.ne' hm0.ne']
  rcases lt_abs.mp ho with h | h
  · have hA : (1+δ)*(M*n) ≤ (n:ℝ)*m := by
      linarith only [mul_le_mul_of_nonneg_right h.le hn0.le]
    have hB : 1+δ*(1-η) ≤ (1-δ*η/200)*(1+δ) := by
      nlinarith only [mul_nonneg (mul_pos hd he).le (show 0 ≤ 199-δ by linarith)]
    refine le_trans (relative_log (mul_pos hn0 hm0) ht ?_) (le_abs_self _)
    exact h₂.trans ((mul_le_mul_of_nonneg_right hB hc.le).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hA hv)))
  · have hA : (n:ℝ)*m ≤ (1-δ)*(M*n) := by
      linarith only [mul_le_mul_of_nonneg_right h.le hn0.le]
    have hB : 1-δ ≤ (1-δ*η/200)*(1-δ*(1-η)) := by
      nlinarith only [mul_pos hd he, mul_nonneg (mul_pos hd he).le (mul_pos hd (sub_pos.mpr he')).le]
    rw [abs_sub_comm]
    refine le_trans (relative_log ht (mul_pos hn0 hm0) ?_) (le_abs_self _)
    exact hA.trans ((mul_le_mul_of_nonneg_right hB hc.le).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h₁ hv)))

end Reflect17
end

section
namespace Reflect17
open Finset MeasureTheory
noncomputable section
namespace Aux
def U (n : ℕ) (M : ℝ) (m : ℕ) (x : ℝ) := e ((Real.log n - Real.log m)*(M*x))
def V (n : ℕ) (s b M : ℝ) (m : ℕ) (x : ℝ) :=
  e (phase s b (M*x) + (Real.log n+Real.log m)*(M*x))

lemma U_eq (n m : ℕ) (a : ℕ → ℂ) (u M x : ℝ) :
    e (Real.log n*(M*x)) * (coeff a u m * e (-Real.log m*(M*x))) =
      coeff a u m * U n M m x := by
  rw [mul_left_comm,← e_add,U,sub_mul,neg_mul,sub_eq_add_neg]

lemma V_eq (n m : ℕ) (c : ℕ → ℂ) (s b M x : ℝ) :
    e (Real.log n*(M*x)) * (e (phase s b (M*x)) * (star (c m)*e (M*Real.log m*x))) =
      star (c m)*V n s b M m x := by
  rw [V,e_add,add_mul, e_add (Real.log n*(M*x)), show M*Real.log m*x = Real.log m*(M*x) by ring]
  ring

lemma projectionF (K n : ℕ) (a : ℕ → ℂ) (u M x : ℝ) (hn : n ∈ Icc 1 K) :
    e (Real.log n*(M*x)) * F a K (u+M*x) =
      coeff a u n + ∑ m ∈ (Icc 1 K).erase n, coeff a u m * U n M m x := by
  rw [F_eq,mul_sum]
  simp_rw [U_eq]
  rw [← add_sum_erase (Icc 1 K) (fun m => coeff a u m * U n M m x) hn]
  simp [U,e]

lemma starF (K : ℕ) (a : ℕ → ℂ) (u M x : ℝ) :
    star (F a K (u+M*x)) = poly (Icc 1 K) (coeff a u) M x := by
  rw [F_eq,star_sum]
  apply sum_congr rfl
  intro m _
  rw [star_mul,star_e,show -(-Real.log m*(M*x)) = M*Real.log m*x by ring,mul_comm]

lemma projectionP (n : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) (s b M x : ℝ) :
    e (Real.log n*(M*x)) * (e (phase s b (M*x)) * poly S c M x) =
      ∑ m ∈ S, star (c m)*V n s b M m x := by
  rw [poly,mul_sum,mul_sum]
  exact sum_congr rfl (fun m _ => V_eq n m c s b M x)

lemma projected (K n : ℕ) (a : ℕ → ℂ) (u b M s L x : ℝ) (S : Finset ℕ) (hn : n ∈ Icc 1 K)
    (hs : S ⊆ Icc 1 K) (hL : 0 < L) (hM : Real.pi*(K:ℝ)/(2*s) = M*L) :
    ‖coeff a u n + (∑ m ∈ (Icc 1 K).erase n, coeff a u m * U n M m x) -
      ∑ m ∈ Icc 1 K \ S, star (coeff a u m) * V n s b M m x‖ ≤
      ‖defect s K a u b (x/L-1)‖ + ‖poly S (coeff a u) M x‖ := by
  have he : defect s K a u b (x/L-1) =
      F a K (u+M*x) - e (phase s b (M*x))*poly (Icc 1 K) (coeff a u) M x := by
    change F a K (u+Real.pi*(K:ℝ)/(2*s)*(1+(x/L-1))) -
      e (phase s b (Real.pi*(K:ℝ)/(2*s)*(1+(x/L-1))))*
      star (F a K (u+Real.pi*(K:ℝ)/(2*s)*(1+(x/L-1)))) = _
    rw [hM,show M*L*(1+(x/L-1)) = M*x by field_simp; ring,starF]
  rw [← projectionF K n a u M x hn, sum_sdiff_eq_sub hs, ← projectionP, ← projectionP]
  rw [← mul_sub,← mul_sub,sub_sub_eq_add_sub,add_sub_right_comm,← he,norm_mul,norm_e,one_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_e,one_mul]

end Aux

end
end Reflect17
end

section
namespace Reflect17
open Finset MeasureTheory
noncomputable section
namespace Aux
lemma avg_sum (K : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) (f : ℕ → ℝ → ℂ)
    (l r A : ℝ) (hl : l ≤ r) (hA : 0 ≤ A) (hS : S ⊆ Icc 1 K)
    (hc : ∀ m ∈ S, ‖c m‖ = 1/Real.sqrt m)
    (hf : ∀ m ∈ S, ContinuousOn (f m) (Set.Icc l r))
    (ha : ∀ m ∈ S, ‖∫ x in l..r, f m x‖ ≤ A) :
    IntervalIntegrable (fun x => ∑ m ∈ S, c m * f m x) volume l r ∧
    ‖∫ x in l..r, ∑ m ∈ S, c m * f m x‖ ≤ 2 * Real.sqrt K * A := by
  have h (m : ℕ) (hm : m ∈ S) : ContinuousOn (fun x => c m * f m x) (Set.uIcc l r) := by
    rw [Set.uIcc_of_le hl]
    exact continuousOn_const.mul (hf m hm)
  refine ⟨(continuousOn_finsetSum _ h).intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_finsetSum (fun m hm => (h m hm).intervalIntegrable)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ m ∈ S, 1/Real.sqrt m * A := by
      apply sum_le_sum
      intro m hm
      rw [intervalIntegral.integral_const_mul, norm_mul, hc m hm]
      exact mul_le_mul_of_nonneg_left (ha m hm) (by positivity)
    _ ≤ 2*Real.sqrt K*A := by
      rw [← sum_mul]
      have hsub : (∑ m ∈ S, 1 / Real.sqrt m) ≤ ∑ m ∈ Icc 1 K, 1 / Real.sqrt m :=
        sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)
      exact mul_le_mul_of_nonneg_right (hsub.trans (mass_bound K)) hA

lemma avg_compare (z : ℂ) (f g : ℝ → ℂ) (H : ℝ → ℝ) (l r A : ℝ) (hl : l ≤ r)
    (hf : IntervalIntegrable f volume l r ∧ ‖∫ x in l..r, f x‖ ≤ A)
    (hg : IntervalIntegrable g volume l r ∧ ‖∫ x in l..r, g x‖ ≤ A)
    (hH : ContinuousOn H (Set.Icc l r))
    (h : ∀ x, ‖z + f x - g x‖ ≤ H x) :
    (r-l)*‖z‖ ≤ (∫ x in l..r, H x) + 2*A := by
  have hi : IntervalIntegrable (fun x => z + f x - g x) volume l r :=
    (intervalIntegrable_const.add hf.1).sub hg.1
  have h0 := (intervalIntegral.norm_integral_le_integral_norm
    (f := fun x => z+f x-g x) (μ := volume) hl).trans
    (intervalIntegral.integral_mono_on hl hi.norm
      (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hl] : ContinuousOn H _)) (fun x _ => h x))
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.add hf.1) hg.1,
    intervalIntegral.integral_add intervalIntegrable_const hf.1, intervalIntegral.integral_const] at h0
  have h1 (y a b : ℂ) : ‖y‖ ≤ ‖y+a-b‖ + ‖a‖ + ‖b‖ := by
    have ht : y = (y+a-b) - a + b := by ring
    calc
      ‖y‖ = ‖(y+a-b) - a + b‖ := congrArg norm ht
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  have h2 := h1 ((r-l) • z) (∫ x in l..r, f x) (∫ x in l..r, g x)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl)] at h2
  linarith only [h0,h2,hf.2,hg.2]

end Aux

end
end Reflect17
end

section
namespace Reflect17
open Finset MeasureTheory
noncomputable section
namespace Aux
lemma avg_direct (K n : ℕ) (a : ℕ → ℂ) (u M δ η l r : ℝ) (hn : 1 ≤ n) (hn' : n ≤ 105)
    (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ = 1)
    (hM : 0 < M) (hd : 0 < δ) (he : 0 < η) (hd' : δ < 1) (he' : η < 1)
    (hr : l ≤ r) :
    let S := (Icc 1 K).erase n
    let f := fun x => ∑ m ∈ S, coeff a u m * U n M m x
    IntervalIntegrable f volume l r ∧ ‖∫ x in l..r, f x‖ ≤
      2 * Real.sqrt K * (4/(M*(δ*η/200))) := by
  intro S f
  apply avg_sum K S (coeff a u) (U n M) l r _ hr (by positivity) (erase_subset _ _)
  · intro m hm
    exact norm_coeff ha u (mem_Icc.mp (mem_erase.mp hm).2).1
  · intro m _
    unfold U e
    fun_prop
  · intro m hm
    obtain ⟨hne,hmm⟩ := mem_erase.mp hm
    apply direct M _ l r _ hM hr (by positivity)
    have h := direct_gap n m hn hn' (mem_Icc.mp hmm).1 hne
    nlinarith

lemma avg_refl (K n : ℕ) (a : ℕ → ℂ) (u b s M δ η : ℝ) (hn : 1 ≤ n)
    (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ = 1)
    (hs : 0 < s) (hM : 0 < M) (hd : 0 < δ) (he : 0 < η) (hd' : δ < 1) (he' : η < 1) :
    let l := (1-δ*(1-η))*(2*Real.pi*n/s)
    let r := (1+δ*(1-η))*(2*Real.pi*n/s)
    let S := Icc 1 K \ window K M δ
    let f := fun x => ∑ m ∈ S, star (coeff a u m) * V n s b M m x
    0 < l → l ≤ r → IntervalIntegrable f volume l r ∧ ‖∫ x in l..r, f x‖ ≤
      2 * Real.sqrt K * (4/(M*(δ*η/200))) := by
  intro l r S f hl hr
  apply avg_sum K S (fun m => star (coeff a u m)) (V n s b M) l r _ hr (by positivity) sdiff_subset
  · intro m hm
    rw [norm_star]
    exact norm_coeff ha u (mem_Icc.mp (mem_sdiff.mp hm).1).1
  · intro m _
    have hp : Set.MapsTo (fun x => M*x) (Set.Icc l r) (Set.Ioi (0:ℝ)) := by
      intro x hx
      exact mul_pos hM (hl.trans_le hx.1)
    exact cont_e.comp_continuousOn
      (((cont_phase s b hs).comp (by fun_prop : ContinuousOn (fun x => M*x) (Set.Icc l r)) hp).add
        (by fun_prop : ContinuousOn (fun x => (Real.log n+Real.log m)*(M*x)) (Set.Icc l r)))
  · intro m hm
    obtain ⟨hmm,hno⟩ := mem_sdiff.mp hm
    have hgap : δ*M < |(m:ℝ)-M| :=
      lt_of_not_ge (fun h => hno (mem_filter.mpr ⟨hmm,h⟩))
    apply refl s b M _ l r _ hs hM hl hr (by positivity)
    intro x hx
    exact refl_gap n m s M δ η x hn (mem_Icc.mp hmm).1 hs hM hd he hd' he' hgap hx

end Aux

end
end Reflect17
end

section
namespace Reflect17
open Finset MeasureTheory
noncomputable section
namespace Aux
lemma projected_avg (K n : ℕ) (a : ℕ → ℂ) (u b s M δ η L : ℝ)
    (hn : n ∈ Icc 1 K) (hn' : n ≤ 105) (hK : 4 ≤ K)
    (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ = 1) (hs : 0 < s) (hM : 0 < M)
    (hd : 0 < δ) (he : 0 < η) (hd' : δ < 1) (he' : η < 1) (hL : 0 < L)
    (hML : Real.pi*(K:ℝ)/(2*s) = M*L) :
    let l := (1-δ*(1-η))*(2*Real.pi*n/s)
    let r := (1+δ*(1-η))*(2*Real.pi*n/s)
    let D := defect s K a u b
    let P := poly (window K M δ) (coeff a u) M
    L < l → l < r → r < 2*L →
    2*(2*Real.sqrt K * (4/(M*(δ*η/200)))) ≤ (η/2)*(r-l)/Real.sqrt n →
    (1-η/2)*(r-l)/Real.sqrt n ≤ ∫ x in l..r, ‖D (x/L-1)‖ + ‖P x‖ := by
  intro l r D P hl hr hr' hK'
  have hn0 := (mem_Icc.mp hn).1
  have h1 := avg_direct K n a u M δ η l r hn0 hn' ha hM hd he hd' he' hr.le
  have h2 := avg_refl K n a u b s M δ η hn0 ha hs hM hd he hd' he' (hL.trans hl) hr.le
  let H := fun x : ℝ => ‖D (x/L-1)‖ + ‖P x‖
  have hH : ContinuousOn H (Set.Icc l r) := by
    have hp : Set.MapsTo (fun x => x/L-1) (Set.Icc l r) (Set.Icc (0:ℝ) 1) := by
      intro x hx
      constructor
      · exact sub_nonneg.mpr ((one_le_div hL).mpr (hl.le.trans hx.1))
      · exact sub_le_iff_le_add.mpr ((div_le_iff₀ hL).mpr (by linarith [hx.2]))
    have hD := (cont_defect s hs K hK a u b).comp
      (by fun_prop : ContinuousOn (fun x => x/L-1) (Set.Icc l r)) hp
    exact hD.norm.add (cont_poly _ _ _).norm.continuousOn
  have hs0 : window K M δ ⊆ Icc 1 K := filter_subset _ _
  have h := avg_compare (coeff a u n) _ _ H l r _ hr.le h1 h2 hH
    (fun x => projected K n a u b M s L x _ hn hs0 hL hML)
  rw [norm_coeff ha u hn0] at h
  change _ ≤ ∫ x in l..r, H x
  rw [sub_mul,sub_div,one_mul]
  rw [← mul_div_assoc,mul_one] at h
  linarith only [h,hK']

end Aux

end
end Reflect17
end

section
namespace Reflect17

theorem large (δ η w : ℝ) (n : ℕ) (hd : 0 < δ) (he : 0 < η) (hw : 0 < w) (hn : 1 ≤ n) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → let M := (K:ℝ)/300
      106 ≤ K ∧ 1 ≤ δ*η*M ∧ 2*(2*Real.sqrt K * (4/(M*(δ*η/200)))) ≤
        (η/2)*w/Real.sqrt n := by
  let A := 1920000 * Real.sqrt n / (δ*η*η*w)
  obtain ⟨N,hN⟩ := exists_nat_gt (max (300/(δ*η)) (A^2))
  refine ⟨max 106 N,?_⟩
  intro K hK M
  obtain ⟨hK',hKN⟩ := max_le_iff.mp hK
  have hK0 : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hN0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs := le_trans hN.le (show (N:ℝ) ≤ K by exact_mod_cast hKN)
  have hb := (div_le_iff₀ (by positivity : 0 < δ*η)).mp ((le_max_left _ _).trans hs)
  have hs' : A ≤ Real.sqrt K :=
    (Real.le_sqrt (by unfold A;positivity) hK0.le).mpr ((le_max_right _ _).trans hs)
  have ht := (div_le_iff₀ (by positivity : 0 < δ*η*η*w)).mp hs'
  refine ⟨hK',by unfold M;linarith,?_⟩
  calc
    _ = 960000 / (Real.sqrt K * δ * η) := by
      unfold M
      field_simp
      rw [Real.sq_sqrt hK0.le]
      ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [ht]

end Reflect17
end

section
namespace Reflect17
open MeasureTheory

private lemma tangent_sq {a b : ℝ} (hab : a < b) (t : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    2*t*(∫ x in Set.Icc a b, f x) ≤ (b-a)*t^2+(∫ x in Set.Icc a b, (f x)^2) := by
  have hi : IntegrableOn (fun _ => t^2) (Set.Icc a b) := continuous_const.integrableOn_Icc
  have hj : IntegrableOn (fun x => (f x)^2) (Set.Icc a b) :=
    (hf.pow 2).integrableOn_compact isCompact_Icc
  have h : (∫ x in Set.Icc a b, 2*t*f x) ≤ ∫ x in Set.Icc a b, t^2+(f x)^2 :=
    setIntegral_mono_on ((hf.integrableOn_compact isCompact_Icc).const_mul (2*t)) (hi.add hj)
      measurableSet_Icc (fun x _ => by nlinarith [sq_nonneg (t-f x)])
  rwa [integral_const_mul,integral_add hi hj,setIntegral_const,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hab.le),smul_eq_mul] at h

private lemma shift_sq {a b L : ℝ} (hL : 0 < L) (hab : a < b) (D : ℝ → ℂ) :
    (∫ x in Set.Icc a b, ‖D (x/L-1)‖^2) =
      L*(∫ y in Set.Icc (a/L-1) (b/L-1), ‖D y‖^2) := by
  have he := intervalIntegral.integral_comp_div_add (a:=a) (b:=b) (fun y => ‖D y‖^2) hL.ne' (-1)
  have h : a/L-1 ≤ b/L-1 := by gcongr
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le h]
  simpa only [sub_eq_add_neg,smul_eq_mul] using he

theorem lower (w : ℝ → ℝ) (hw : Continuous w) (hp : ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < w x)
    (hz : ∀ x : ℝ, x ∉ Set.Ioo (0:ℝ) 1 → w x = 0) (L a b η : ℝ) (n : ℕ)
    (hL : 0 < L) (ha : L < a) (hb : b < 2*L) (hab : a < b) (hn : 1 ≤ n)
    (he : 0 < η) (he' : η < 1) : ∃ c : ℝ, 0 < c ∧ ∀ D P : ℝ → ℂ,
    ContinuousOn D (Set.Icc (0:ℝ) 1) → Continuous P →
    (1-η/2)*(b-a)/Real.sqrt n ≤ (∫ x in a..b, ‖D (x/L-1)‖+‖P x‖) →
    (∫ x in Set.Icc (0:ℝ) 1, w x * ‖D x‖^2) < c*(∫ x in Set.Icc (0:ℝ) 1, w x) →
    (1-η)^2*(b-a)/(n:ℝ) ≤ ∫ x in Set.Icc a b, ‖P x‖^2 := by
  let I := Set.Icc (a/L-1) (b/L-1)
  have hi : a/L-1 ≤ b/L-1 := by gcongr
  have hi' : I ⊆ Set.Ioo (0:ℝ) 1 := by
    intro y hy
    have h₁ : 1 < a/L := (lt_div_iff₀ hL).mpr (by linarith)
    have h₂ : b/L < 2 := (div_lt_iff₀ hL).mpr hb
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hi'' : I ⊆ Set.Icc (0:ℝ) 1 := hi'.trans Set.Ioo_subset_Icc_self
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hi) hw.continuousOn
  have hu' := hp u (hi' hu)
  let W := ∫ x in Set.Icc (0:ℝ) 1, w x
  let δ := η/(2*Real.sqrt n)
  let A := (1-η)/Real.sqrt n
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hδ : 0 < δ := by unfold δ; positivity
  have hA : 0 < A := by unfold A; exact div_pos (by linarith) (by positivity)
  have hl : 0 < b-a := by linarith
  let C := (b-a)*δ^2*w u/L
  have hc : 0 < C := by unfold C;positivity
  refine ⟨C/(|W|+1),by positivity,?_⟩
  intro D P hd hp' hsum hsmall
  have heq : ContinuousOn (fun x : ℝ => ‖D (x/L-1)‖) (Set.Icc a b) := by
    refine hd.norm.comp (f:=fun x => x/L-1) (by fun_prop) ?_
    intro x hx
    apply hi''
    exact ⟨by dsimp;gcongr; exact hx.1,by dsimp;gcongr;exact hx.2⟩
  have hiw : IntegrableOn (fun x => w x*‖D x‖^2) (Set.Icc (0:ℝ) 1) :=
    (hw.continuousOn.mul (hd.norm.pow 2)).integrableOn_compact isCompact_Icc
  have hwd : w u * (∫ x in I, ‖D x‖^2) ≤ C := by
    rw [← integral_const_mul]
    apply le_trans _ (le_trans hsmall.le (show C/(|W|+1)*W ≤ C by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self W]) hc.le))
    refine le_trans ?_ (setIntegral_mono_set hiw ?_ (Filter.Eventually.of_forall hi''))
    · have hd' : IntegrableOn (fun x => ‖D x‖^2) I := ((hd.mono hi'').norm.pow 2).integrableOn_compact isCompact_Icc
      exact setIntegral_mono_on (hd'.const_mul _) (hiw.mono_set hi'') measurableSet_Icc
        (fun x hx => mul_le_mul_of_nonneg_right (hmin hx) (sq_nonneg _))
    · refine Filter.Eventually.of_forall fun x => mul_nonneg ?_ (sq_nonneg _)
      by_cases h : x ∈ Set.Ioo (0:ℝ) 1
      · exact (hp x h).le
      · exact (hz x h).ge
  have hs : (∫ x in Set.Icc a b, ‖D (x/L-1)‖^2) ≤ (b-a)*δ^2 := by
    rw [shift_sq hL hab]
    apply le_of_mul_le_mul_left _ hu'
    have h := (le_div_iff₀ hL).mp hwd
    unfold I at h
    linarith only [h]
  have hd₁ : (∫ x in Set.Icc a b, ‖D (x/L-1)‖) ≤ δ*(b-a) := by
    apply le_of_mul_le_mul_left _ hδ
    linarith only [tangent_sq hab δ heq,hs]
  rw [intervalIntegral.integral_of_le hab.le,← integral_Icc_eq_integral_Ioc,
    integral_add (heq.integrableOn_compact isCompact_Icc) hp'.norm.integrableOn_Icc] at hsum
  have hP : A*(b-a) ≤ (∫ x in Set.Icc a b, ‖P x‖) := by
    rw [show (1-η/2)*(b-a)/Real.sqrt n = (A+δ)*(b-a) by unfold A δ;ring] at hsum
    linarith only [hsum,hd₁]
  rw [show (1-η)^2*(b-a)/(n:ℝ) = (b-a)*A^2 by
    unfold A;rw [div_pow,Real.sq_sqrt hnp.le];ring]
  linarith only [tangent_sq hab A hp'.norm.continuousOn,mul_le_mul_of_nonneg_left hP hA.le]

end Reflect17
end

section
namespace Reflect17
open Filter
open scoped Topology

theorem choose_eta (s : ℝ) (hs : 11/10 ≤ s) :
    let A := Finset.Icc 100 (100 + ⌊s⌋₊)
    ∃ η : ℝ, 0 < η ∧ η < 1/10 ∧ (2*Real.pi + η) * (2 + η) <
      (A.card:ℝ) * ((1-η)^4 * (4*Real.pi/s)) := by
  intro A
  have hs0 : 0 < s := by linarith
  have hc : s < (A.card:ℝ) := by
    have h : A.card = ⌊s⌋₊+1 := by unfold A;rw [Nat.card_Icc];omega
    rw [h,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one s
  let f := fun η : ℝ => (2*Real.pi+η)*(2+η)
  let g := fun η : ℝ => (A.card:ℝ)*((1-η)^4*(4*Real.pi/s))
  have h₀ : f 0 < g 0 := by
    simp only [f,g,add_zero,sub_zero,one_pow,one_mul]
    rw [← mul_div_assoc,lt_div_iff₀ hs0]
    nlinarith only [mul_lt_mul_of_pos_right hc Real.pi_pos]
  have hf : Continuous f := by unfold f;fun_prop
  have hg : Continuous g := by unfold g;fun_prop
  have hh : ∀ᶠ η in 𝓝 (0:ℝ), f η < g η :=
    (isOpen_lt hf hg).mem_nhds h₀
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have hu : ∀ᶠ x in 𝓝 (0:ℝ), x < 1/10 := gt_mem_nhds (by norm_num)
  obtain ⟨η,he,he',h⟩ := (hp.and ((hu.and hh).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨η,he,he',h⟩

theorem geometry (s δ η : ℝ) (n : ℕ) (hs : 0 < s) (hn : 100 ≤ n) (hn' : n ≤ 105)
    (hd : 0 < δ) (hde : δ ≤ η) (he : η < 1/10) :
    let p := 2*Real.pi*n/s
    let l := (1-δ*(1-η))*p
    let r := (1+δ*(1-η))*p
    let L := 150*Real.pi/s
    0 < p ∧ p ≤ 210*Real.pi/s ∧ L < l ∧ r < 2*L ∧ l < r ∧
      (1-η)^2*(r-l)/(n:ℝ) = δ*((1-η)^3*(4*Real.pi/s)) := by
  intro p l r L
  have hn₁ : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hn₂ : (n:ℝ) ≤ 105 := by exact_mod_cast hn'
  have hn₃ : 0 < (n:ℝ) := by linarith
  have hp : 0 < p := by unfold p;positivity
  have h₁ : 200*Real.pi/s ≤ p := by
    unfold p
    apply div_le_div_of_nonneg_right _ hs.le
    nlinarith only [mul_le_mul_of_nonneg_right hn₁ Real.pi_pos.le]
  have h₂ : p ≤ 210*Real.pi/s := by
    unfold p
    apply div_le_div_of_nonneg_right _ hs.le
    nlinarith only [mul_le_mul_of_nonneg_right hn₂ Real.pi_pos.le]
  have h₃ : 0 < δ*(1-η) := mul_pos hd (by linarith)
  have h₄ : δ*(1-η) < 1/10 := by nlinarith
  refine ⟨hp,h₂,?_,?_,?_,?_⟩
  · have h : L < (9/10)*(200*Real.pi/s) := by unfold L;field_simp;norm_num
    exact h.trans ((mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 9/10)).trans_lt
      (mul_lt_mul_of_pos_right (by linarith) hp))
  · have h : (11/10)*(210*Real.pi/s) < 2*L := by unfold L;field_simp;norm_num
    exact (mul_lt_mul_of_pos_right (show 1+δ*(1-η) < 11/10 by linarith) hp).trans_le
      ((mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 11/10)).trans h.le)
  · exact mul_lt_mul_of_pos_right (by linarith) hp
  · unfold l r p;field_simp;ring

end Reflect17
end

section
namespace Reflect17
open Finset MeasureTheory
noncomputable section
namespace Aux
def err (w : ℝ → ℝ) (D : ℝ → ℂ) :=
  ∫ x in Set.Icc (0:ℝ) 1, w x * ‖D x‖^2

def arc (s δ η : ℝ) (n : ℕ) :=
  Set.Icc ((1-δ*(1-η))*(2*Real.pi*n/s)) ((1+δ*(1-η))*(2*Real.pi*n/s))

def test (s δ η c : ℝ) (w : ℝ → ℝ) (n K : ℕ) : Prop :=
  ∀ (a : ℕ → ℂ), (∀ m : ℕ, 1 ≤ m → ‖a m‖ = 1) → ∀ (u b : ℝ),
  err w (defect s K a u b) < c * (∫ x in Set.Icc (0:ℝ) 1, w x) →
  let M := (K:ℝ)/300
  let P := poly (window K M δ) (coeff a u) M
  δ*((1-η)^3*(4*Real.pi/s)) ≤ ∫ y in arc s δ η n, ‖P y‖^2

lemma threshold (s δ η : ℝ) (w : ℝ → ℝ) (n : ℕ)
    (hs : 0 < s) (hd : 0 < δ) (hde : δ ≤ η) (he : η < 1/10)
    (hw : Continuous w) (hp : ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < w x)
    (hz : ∀ x : ℝ, x ∉ Set.Ioo (0:ℝ) 1 → w x = 0)
    (hn : 100 ≤ n) (hn' : n ≤ 105) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ K : ℕ, N ≤ K → test s δ η c w n K := by
  let L := 150*Real.pi/s
  let l := (1-δ*(1-η))*(2*Real.pi*n/s)
  let r := (1+δ*(1-η))*(2*Real.pi*n/s)
  have he0 := hd.trans_le hde
  have he1 : η < 1 := by linarith
  have hn0 : 1 ≤ n := by omega
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨_,_,hl,hr,hlr,hlg⟩ := geometry s δ η n hs hn hn' hd hde he
  obtain ⟨c,hc,hc0⟩ := lower w hw hp hz L l r η n hL hl hr hlr hn0 he0 he1
  obtain ⟨N,hN⟩ := large δ η (r-l) n hd he0 (sub_pos.mpr hlr) hn0
  refine ⟨c,N,hc,?_⟩
  intro K hK a ha u b hsmall M P
  obtain ⟨hk,_,hk'⟩ := hN K hK
  have hk4 : 4 ≤ K := by omega
  have hk0 : (0:ℝ) < K := by exact_mod_cast show 0 < K by omega
  have hm : 0 < M := by unfold M; positivity
  have hnK : n ∈ Icc 1 K := mem_Icc.mpr ⟨hn0,by omega⟩
  have hML : Real.pi*(K:ℝ)/(2*s) = M*L := by unfold M L; ring
  have hbnd := projected_avg K n a u b s M δ η L hnK hn' hk4 ha hs hm hd he0
    (hde.trans_lt he1) he1 hL hML hl hlr hr hk'
  rw [← hlg]
  exact hc0 _ P (cont_defect s hs K hk4 a u b) (cont_poly _ _ _) hbnd hsmall

lemma indices (s : ℝ) (hs : s ≤ 5) (n : ℕ) (hn : n ∈ Icc 100 (100+⌊s⌋₊)) :
    100 ≤ n ∧ n ≤ 105 := by
  have hfl : ⌊s⌋₊ ≤ 5 := by
    exact (Nat.floor_mono hs).trans (by norm_num)
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  omega

lemma thresholds (s δ η : ℝ) (w : ℝ → ℝ)
    (hs : 0 < s) (hs' : s ≤ 5) (hd : 0 < δ) (hde : δ ≤ η) (he : η < 1/10)
    (hw : Continuous w) (hp : ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < w x)
    (hz : ∀ x : ℝ, x ∉ Set.Ioo (0:ℝ) 1 → w x = 0) :
    let A := Icc 100 (100+⌊s⌋₊)
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ 4 ≤ N ∧ ∀ K : ℕ, N ≤ K →
    1 ≤ δ*η*((K:ℝ)/300) ∧ ∀ n ∈ A, test s δ η c w n K := by
  intro A
  have hA : A.Nonempty := ⟨100,mem_Icc.mpr ⟨le_rfl,Nat.le_add_right _ _⟩⟩
  have aux (n : ℕ) (hn : n ∈ A) :=
    threshold s δ η w n hs hd hde he hw hp hz (indices s hs' n hn).1 (indices s hs' n hn).2
  choose! c N hc using aux
  obtain ⟨k,hk⟩ := large δ η 1 1 hd (hd.trans_le hde) one_pos le_rfl
  refine ⟨A.inf' hA c,max 4 (max k (A.sup N)),(lt_inf'_iff hA).mpr (fun i hi => (hc i hi).1),
    le_max_left _ _,?_⟩
  intro K hK
  obtain ⟨hkK,hnK⟩ := max_le_iff.mp (max_le_iff.mp hK).2
  refine ⟨(hk K hkK).2.1,?_⟩
  intro n hn a ha u b hb
  have hn0 : N n ≤ K := (le_sup (f := N) hn).trans hnK
  have hw0 : 0 ≤ ∫ x in Set.Icc (0:ℝ) 1, w x := by
    apply integral_nonneg
    intro x
    by_cases hx : x ∈ Set.Ioo (0:ℝ) 1
    · exact (hp x hx).le
    · exact (hz x hx).ge
  exact (hc n hn).2 K hn0 a ha u b
    (hb.trans_le (mul_le_mul_of_nonneg_right (inf'_le c hn) hw0))

end Aux

end
end Reflect17
end

section
noncomputable section
namespace Reflect17

private lemma schur_base (S : Finset ℕ) : (∑ n ∈ S, 1/(n:ℝ)^2) ≤ 2 := by
  have hb (N : ℕ) : (∑ n ∈ Finset.range (N+1), 1/(n:ℝ)^2) ≤ 2 - 2/((N:ℝ)+1) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hh : 1/((N:ℝ)+1)^2 + 2/((N:ℝ)+1+1) ≤ 2/((N:ℝ)+1) := by
        field_simp
        linarith
      linarith
  let N := S.sup id
  have hS : S ⊆ Finset.range (N+1) := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity))
    ((hb N).trans (sub_le_self _ (by positivity)))

private lemma schur_row (S : Finset ℕ) (m : ℕ) :
    (∑ n ∈ S, 1/((m:ℝ)-(n:ℝ))^2) ≤ 4 := by
  let L := S.filter (fun n => n ≤ m)
  let R := S.filter (fun n => ¬n ≤ m)
  have hl : Set.InjOn (fun n : ℕ => m-n) ↑L := by
    intro i hi j hj he
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    dsimp at he
    omega
  have hr : Set.InjOn (fun n : ℕ => n-m) ↑R := by
    intro i hi j hj he
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    dsimp at he
    omega
  have hL := schur_base (L.image fun n => m-n)
  have hR := schur_base (R.image fun n => n-m)
  rw [Finset.sum_image hl] at hL
  rw [Finset.sum_image hr] at hR
  rw [← Finset.sum_filter_add_sum_filter_not S (fun n => n ≤ m)]
  apply le_trans _ (show (2:ℝ) + 2 ≤ 4 by norm_num)
  refine add_le_add (le_trans (le_of_eq ?_) hL) (le_trans (le_of_eq ?_) hR)
  · exact Finset.sum_congr rfl fun n hn => by rw [Nat.cast_sub (Finset.mem_filter.mp hn).2]
  · exact Finset.sum_congr rfl fun n hn => by
      rw [Nat.cast_sub (le_of_not_ge (Finset.mem_filter.mp hn).2), sub_sq_comm]

theorem off_schur (S : Finset ℕ) (c : ℕ → ℂ) (A : ℝ) (hA : 0 ≤ A) (w : ℕ → ℕ → ℂ)
    (hw : ∀ m ∈ S, ∀ n ∈ S, m ≠ n → ‖w m n‖ ≤ A/((m:ℝ)-(n:ℝ))^2) :
    ‖∑ m ∈ S, ∑ n ∈ S, if m = n then 0 else c m * star (c n) * w m n‖ ≤
      4*A*(∑ m ∈ S, ‖c m‖^2) := by
  let B := fun m n : ℕ => (‖c m‖^2*A/2)*(1/((m:ℝ)-(n:ℝ))^2)
  have hsum : (∑ m ∈ S, ∑ n ∈ S, B m n) ≤ 2*A*(∑ m ∈ S, ‖c m‖^2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    dsimp only [B]
    rw [← Finset.mul_sum]
    exact le_trans (mul_le_mul_of_nonneg_left (schur_row S m) (by positivity)) (by
      exact le_of_eq (by ring))
  calc
    _ ≤ ∑ m ∈ S, ∑ n ∈ S, (B m n + B n m) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m hm =>
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n hn => ?_))
      by_cases he : m = n
      · simp [he, B]
      rw [ite_eq_right he, norm_mul, norm_mul, norm_star]
      have ha : ‖c m‖ * ‖c n‖ ≤ (‖c m‖^2 + ‖c n‖^2)/2 := by
        nlinarith [sq_nonneg (‖c m‖-‖c n‖)]
      refine le_trans (mul_le_mul ha (hw m hm n hn he) (norm_nonneg _) (by positivity)) ?_
      dsimp only [B]
      rw [sub_sq_comm (n:ℝ) (m:ℝ)]
      exact le_of_eq (by ring)
    _ = (∑ m ∈ S, ∑ n ∈ S, B m n) + (∑ n ∈ S, ∑ m ∈ S, B n m) := by
      simp only [Finset.sum_add_distrib]
      exact congrArg (_ + ·) Finset.sum_comm
    _ ≤ _ := by linarith

end Reflect17
end
end

section
noncomputable section
namespace Reflect17
open MeasureTheory Filter Finset
open scoped FourierTransform ContDiff

def hat (H : ℝ → ℝ) (v : ℝ) : ℂ :=
  ∫ x : ℝ, (H x : ℂ) * Complex.exp (Complex.I * ((v*x : ℝ) : ℂ))

lemma hat_decay (H : ℝ → ℝ) (hs : ∀ k : ℕ, ContDiff ℝ k H)
    (hc : HasCompactSupport H) :
    Differentiable ℝ (hat H) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, |v|^3 * ‖deriv (hat H) v‖ ≤ C := by
  let f : ℝ → ℂ := fun x => (H x : ℂ)
  have hf : ContDiff ℝ ∞ f := by
    refine contDiff_infty.mpr fun n => ?_
    exact Complex.ofRealCLM.contDiff.comp (hs n)
  have hfc : HasCompactSupport f := by
    apply hc.mono
    intro x hx hz
    exact hx (by simp [f, hz])
  let g : SchwartzMap ℝ ℂ := 𝓕 (hfc.toSchwartzMap hf)
  let d : ℝ := -(2*Real.pi)⁻¹
  have hd : d ≠ 0 := by
    dsimp [d]
    exact neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have he : hat H = fun v => g (d*v) := by
    funext v
    unfold g
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with x
    change (H x : ℂ) * Complex.exp (Complex.I * ((v*x : ℝ):ℂ)) =
      Complex.exp (((-2*Real.pi*x*(d*v) : ℝ):ℂ)*Complex.I) • (H x : ℂ)
    rw [smul_eq_mul, mul_comm (H x : ℂ), mul_comm Complex.I]
    congr 3
    dsimp [d]
    field_simp
  have hds (v : ℝ) : HasDerivAt (hat H) (d • deriv g (d*v)) v := by
    rw [he]
    have H₀ : HasDerivAt (fun y : ℝ => d*y) d v := by
      simpa using (hasDerivAt_id v).const_mul d
    exact ((g.differentiable (d*v)).hasDerivAt.scomp v H₀)
  refine ⟨fun v => (hds v).differentiableAt, ?_⟩
  let A := SchwartzMap.seminorm ℝ 3 1 g
  use A / |d|^2 + 1
  constructor
  · have : 0 ≤ A := apply_nonneg _ _
    positivity
  intro v
  have ha : 0 < |d| := abs_pos.mpr hd
  have hh := g.le_seminorm' ℝ 3 1 (d*v)
  change |d*v|^3 * ‖iteratedDeriv 1 g (d*v)‖ ≤ A at hh
  rw [iteratedDeriv_one, abs_mul, mul_pow] at hh
  rw [(hds v).deriv, norm_smul, Real.norm_eq_abs]
  have hm : |v|^3 * (|d| * ‖deriv g (d*v)‖) ≤ A / |d|^2 := by
    apply (le_div_iff₀ (pow_pos ha 2)).mpr
    calc
      _ = |d|^3 * |v|^3 * ‖deriv g (d*v)‖ := by ring
      _ ≤ A := hh
  linarith

lemma log_frequency {δ M m n : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) (hM : 0 < M)
    (hm : |m-M| ≤ δ*M) (hn : |n-M| ≤ δ*M) :
    |M*(Real.log m - Real.log n) - (m-n)| ≤ 2*δ*|m-n| := by
  let s := Set.Icc ((1-δ)*M) ((1+δ)*M)
  have hs (x : ℝ) : x ∈ s ↔ |x-M| ≤ δ*M := by
    change ((1-δ)*M ≤ x ∧ x ≤ (1+δ)*M) ↔ _
    rw [abs_le]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  let f : ℝ → ℝ := fun x => M*Real.log x-x
  have hx (x : ℝ) (hh : x ∈ s) : 0 < x :=
    lt_of_lt_of_le (mul_pos (by linarith) hM) hh.1
  have hd (x : ℝ) (hh : x ∈ s) : HasDerivAt f (M/x-1) x := by
    change HasDerivAt ((fun y : ℝ => M*Real.log y) - id) (M/x-1) x
    simpa only [div_eq_mul_inv] using
      ((Real.hasDerivAt_log (hx x hh).ne').const_mul M).sub (hasDerivAt_id x)
  have hb (x : ℝ) (hh : x ∈ s) : ‖deriv f x‖ ≤ 2*δ := by
    rw [(hd x hh).deriv, Real.norm_eq_abs,
      show M/x-1=(M-x)/x by field_simp [(hx x hh).ne'],
      abs_div, abs_of_pos (hx x hh)]
    have h := (hs x).mp hh
    rw [abs_sub_comm] at h
    apply (div_le_iff₀ (hx x hh)).mpr
    refine h.trans ?_
    have hMx : M ≤ 2*x := calc
      _ ≤ 2*((1-δ)*M) := by nlinarith
      _ ≤ 2*x := by linarith [hh.1]
    calc
      δ*M ≤ δ*(2*x) := mul_le_mul_of_nonneg_left hMx hδ
      _ = 2*δ*x := by ring
  have h := (convex_Icc ((1-δ)*M) ((1+δ)*M)).norm_image_sub_le_of_norm_deriv_le
    (fun x xx => (hd x xx).differentiableAt) hb ((hs n).mpr hn) ((hs m).mpr hm)
  convert h using 1
  · rw [show M*(Real.log m - Real.log n)-(m-n) = f m-f n by dsimp [f]; ring, Real.norm_eq_abs]

end Reflect17
end
end

section
noncomputable section
namespace Reflect17
open MeasureTheory Filter Finset

lemma hat_near (H : ℝ → ℝ) (hd : Differentiable ℝ (hat H))
    (hz : ∀ k : ℤ, k ≠ 0 → hat H (k:ℝ) = 0)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x : ℝ, |x|^3 * ‖deriv (hat H) x‖ ≤ C)
    {δ v : ℝ} (hδ : δ ≤ 1/4) {k : ℤ} (hk : k ≠ 0)
    (hv : |v-(k:ℝ)| ≤ 2*δ*|(k:ℝ)|) :
    ‖hat H v‖ ≤ 16*C*δ/(k:ℝ)^2 := by
  let K : ℝ := |(k:ℝ)|
  have hK : 0 < K := abs_pos.mpr (by exact_mod_cast hk)
  let s := Set.Icc ((k:ℝ)-K/2) ((k:ℝ)+K/2)
  have hkS : (k:ℝ) ∈ s := ⟨by linarith,by linarith⟩
  have hv' : |v-(k:ℝ)| ≤ K/2 := hv.trans (by dsimp [K]; nlinarith)
  have hvS : v ∈ s := by
    obtain ⟨a,b⟩ := abs_le.mp hv'
    exact ⟨by linarith,by linarith⟩
  have hbd (x : ℝ) (hx : x ∈ s) : ‖deriv (hat H) x‖ ≤ C/(K/2)^3 := by
    have hr : |x-(k:ℝ)| ≤ K/2 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hxx : K/2 ≤ |x| := by
      have ht := abs_add_le x ((k:ℝ)-x)
      rw [show x+((k:ℝ)-x)=(k:ℝ) by ring, abs_sub_comm (k:ℝ) x] at ht
      dsimp [K] at *
      linarith
    apply (le_div_iff₀ (by positivity)).mpr
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ K/2) hxx 3
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (hb x)
  have h := (convex_Icc ((k:ℝ)-K/2) ((k:ℝ)+K/2)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hd x) hbd hkS hvS
  rw [hz k hk, sub_zero, Real.norm_eq_abs] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_)
  have hpow : K^2 = (k:ℝ)^2 := sq_abs _
  rw [← hpow]
  change C/(K/2)^3*(2*δ*K) ≤ 16*C*δ/K^2
  apply le_of_eq
  field_simp [hK.ne']
  ring

end Reflect17
end
end

section
noncomputable section
namespace Reflect17
open MeasureTheory Finset
open scoped ComplexConjugate

private def phaseB (u : ℝ) : ℂ := Complex.exp (Complex.I * (u:ℂ))

private lemma pairB (f g x : ℝ) :
    phaseB (f*x) * star (phaseB (g*x)) = phaseB ((f-g)*x) := by
  unfold phaseB
  change Complex.exp (Complex.I * ((f*x:ℝ):ℂ)) *
    starRingEnd ℂ (Complex.exp (Complex.I * ((g*x:ℝ):ℂ))) = _
  rw [← Complex.exp_conj, ← Complex.exp_add]
  push_cast
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  ring

private lemma energy_pair (H : ℝ → ℝ) (hh : Continuous H) (hc : HasCompactSupport H)
    (S : Finset ℕ) (c : ℕ → ℂ) (f : ℕ → ℝ) :
    ((∫ x : ℝ, H x * ‖∑ m ∈ S, c m * phaseB (f m*x)‖^2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, c m * star (c n) * hat H (f m-f n) := by
  let Z := fun x : ℝ => ∑ m ∈ S, c m * phaseB (f m*x)
  let G := fun m n (x : ℝ) => (c m * star (c n)) *
    ((H x:ℂ) * phaseB ((f m - f n)*x))
  have hG (m n : ℕ) : Integrable (G m n) := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold G phaseB
      fun_prop
    · have hs : HasCompactSupport (fun x => (H x:ℂ)) := by
        apply hc.mono
        intro x hx hn
        exact hx (by simp [hn])
      unfold G
      exact (hs.mul_right).mul_left
  have hpt (x : ℝ) : ((H x * ‖Z x‖^2:ℝ):ℂ) = ∑ m ∈ S, ∑ n ∈ S, G m n x := by
    push_cast
    rw [← Complex.mul_conj' (Z x)]
    change (H x:ℂ) * (Z x * star (Z x)) = _
    simp only [Z, star_sum]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [star_mul, G]
    calc
      _ = (c m*star (c n)) * ((H x:ℂ) * (phaseB (f m*x)*star (phaseB (f n*x)))) := by ring
      _ = _ := by rw [pairB]
  rw [← integral_complex_ofReal]
  trans ∫ x : ℝ, ∑ m ∈ S, ∑ n ∈ S, G m n x
  · exact integral_congr_ae (ae_of_all _ hpt)
  rw [integral_finsetSum S (fun m _ => integrable_finsetSum _ fun n _ => hG m n)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum S (fun n _ => hG m n)]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [G, hat, phaseB, integral_const_mul]

theorem bessel (H : ℝ → ℝ) (hs : ∀ k : ℕ, ContDiff ℝ k H) (hc : HasCompactSupport H)
    (_hp : ∀ x, 0 ≤ H x)
    (hz : ∀ k : ℤ, (∫ x : ℝ, (H x:ℂ)*Complex.exp (Complex.I * (((k:ℝ)*x:ℝ):ℂ))) =
      if k=0 then ((2*Real.pi:ℝ):ℂ) else 0)
    (ε : ℝ) (he : 0 < ε) : ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (M : ℝ) (S : Finset ℕ) (c : ℕ → ℂ), 0 < M →
    (∀ m ∈ S, |(m:ℝ)-M| ≤ δ₀*M) →
    (∫ x : ℝ, H x * ‖∑ m ∈ S, c m*Complex.exp (Complex.I * ((M*Real.log m*x:ℝ):ℂ))‖^2)
      ≤ (2*Real.pi+ε)*(∑ m ∈ S, ‖c m‖^2) := by
  obtain ⟨hd,C,hC,hCb⟩ := hat_decay H hs hc
  let δ : ℝ := min (1/4) (ε/(64*C))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ ≤ 1/4 := min_le_left .. 
  have hδε : 64*C*δ ≤ ε := by
    have hh : δ ≤ ε/(64*C) := min_le_right ..
    have h := (le_div_iff₀ (by positivity : 0 < 64*C)).mp hh
    simpa only [mul_comm (64*C) δ] using h
  refine ⟨δ,hδ,fun M S c hM hw => ?_⟩
  let f : ℕ → ℝ := fun m => M*Real.log m
  let w : ℕ → ℕ → ℂ := fun m n => hat H (f m-f n)
  let A : ℝ := 16*C*δ
  have hAz : 0 ≤ A := by dsimp [A]; positivity
  have hn (k : ℤ) (hk : k ≠ 0) : hat H (k:ℝ) = 0 := by simpa [hat,hk] using hz k
  have hww (m : ℕ) (hm : m ∈ S) (n : ℕ) (hh : n ∈ S) (hne : m ≠ n) :
      ‖w m n‖ ≤ A/((m:ℝ)-(n:ℝ))^2 := by
    let k : ℤ := (m:ℤ)-(n:ℤ)
    have hk : k ≠ 0 := by dsimp [k]; exact sub_ne_zero.mpr (by exact_mod_cast hne)
    have hv := log_frequency hδ.le hδ' hM (hw m hm) (hw n hh)
    have heq : f m-f n = M*(Real.log m-Real.log n) := by dsimp [f]; ring
    simpa only [w,A,k,Int.cast_sub,Int.cast_natCast] using
      hat_near H hd hn C hC.le hCb hδ' hk
        (show |(f m-f n) - (k:ℝ)| ≤ 2*δ*|(k:ℝ)| by
          rw [heq]; simpa [k] using hv)
  have hOff := off_schur S c A hAz w hww
  have hzero : hat H 0 = ((2*Real.pi:ℝ):ℂ) := by simpa [hat] using hz 0
  have hD (m : ℕ) : c m * star (c m)*w m m = (((2*Real.pi)*‖c m‖^2:ℝ):ℂ) := by
    simp only [w,sub_self,hzero,Complex.ofReal_mul,Complex.ofReal_pow]
    change (c m * starRingEnd ℂ (c m))*_ = _
    rw [Complex.mul_conj']
    ring
  have hsplit : (∑ m ∈ S, ∑ n ∈ S, c m * star (c n) * w m n) =
      (((2*Real.pi)*(∑ m ∈ S, ‖c m‖^2):ℝ):ℂ) +
       (∑ m ∈ S, ∑ n ∈ S, if m=n then 0 else c m * star (c n)*w m n) := by
    classical
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdSum : (∑ n ∈ S, if m=n then c m * star (c m) * w m m else 0) =
        (2:ℂ) * (Real.pi:ℂ) * ((‖c m‖^2:ℝ):ℂ) := by
      rw [Finset.sum_eq_single m]
      · simp only [hD, Complex.ofReal_mul, Complex.ofReal_ofNat, ite_true]
      · intro n _ hnm
        simp [Ne.symm hnm]
      · simp [hm]
    simp only [Complex.ofReal_ofNat]
    rw [← hdSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : m=n
    · subst n; simp
    · simp [h]
  have E := energy_pair H (hs 0).continuous hc S c f
  change ((∫ x : ℝ, H x * ‖∑ m ∈ S, c m * phaseB (f m*x)‖^2 : ℝ):ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, c m * star (c n) * w m n at E
  rw [hsplit] at E
  have er := congrArg Complex.re E
  simp only [Complex.ofReal_re, Complex.add_re] at er
  change (∫ x : ℝ, H x * ‖∑ m ∈ S, c m * phaseB (f m*x)‖^2) ≤ _
  rw [er, add_mul]
  apply (add_le_add_iff_left _).mpr
  refine (Complex.re_le_norm _).trans (hOff.trans ?_)
  have hAε : 4*A ≤ ε := by dsimp [A]; linarith
  exact mul_le_mul_of_nonneg_right hAε (Finset.sum_nonneg fun m _ => sq_nonneg _)

end Reflect17
end
end

section
noncomputable section
namespace Reflect17
open MeasureTheory Real

private def hatPhase (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((k:ℝ)*x:ℝ):ℂ))

private lemma hatPhase_add (k : ℤ) (x : ℝ) : hatPhase k (x + 2*π) = hatPhase k x := by
  unfold hatPhase
  rw [show Complex.I * (((k:ℝ)*(x+2*π):ℝ):ℂ) =
    Complex.I * (((k:ℝ)*x:ℝ):ℂ) + (k:ℂ)*(2*(π:ℂ)*Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma hatPhase_interval (k : ℤ) (x : ℝ) :
    (∫ y in x..(x+2*π), hatPhase k y) =
      if k=0 then ((2*π:ℝ):ℂ) else 0 := by
  by_cases h : k = 0
  · subst k
    simp [hatPhase, intervalIntegral.integral_const, Complex.real_smul]
  · have hf : hatPhase k = fun y : ℝ => Complex.exp ((Complex.I*(k:ℂ)) * (y:ℂ)) := by
      funext y
      unfold hatPhase
      push_cast
      rw [mul_assoc]
    have hc : Complex.I*(k:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr h)
    have hp := hatPhase_add k x
    rw [hf] at hp
    dsimp only at hp
    rw [hf, integral_exp_mul_complex hc, hp, sub_self, zero_div, ite_eq_right h]

private lemma hat_fourier (g : ℝ → ℝ) (hg : Continuous g)
    (a d : ℝ) (hd : 0 < d)
    (h0 : ∀ x : ℝ, x ≤ a → g x = 0) (h1 : ∀ x : ℝ, a+d ≤ x → g x = 1)
    (k : ℤ) :
    (∫ x : ℝ, ((g x - g (x-2*π) : ℝ):ℂ)*hatPhase k x) =
      if k=0 then ((2*π:ℝ):ℂ) else 0 := by
  let F := fun x : ℝ => (g x:ℂ)*hatPhase k x
  have hF : Continuous F := by unfold F hatPhase; fun_prop
  have hFp : Continuous (fun x : ℝ => F (x-2*π)) := hF.comp (continuous_id'.sub continuous_const)
  have he (x : ℝ) :
      ((g x - g (x-2*π):ℝ):ℂ)*hatPhase k x = F x - F (x-2*π) := by
    have hz := hatPhase_add k (x-2*π)
    rw [sub_add_cancel] at hz
    simp only [F, Complex.ofReal_sub, sub_mul, ← hz]
  simp_rw [he]
  let b := a+d+2*π
  have ha : a ≤ b := by dsimp [b]; linarith [Real.pi_pos]
  have hs : ∀ x ∉ Set.Ioc a b, F x - F (x-2*π) = 0 := by
    intro x hx
    rw [← he]
    by_cases hx' : x ≤ a
    · rw [h0 x hx', h0 _ (by linarith [Real.pi_pos])]; simp
    · have hb : b < x := lt_of_not_ge fun hh => hx ⟨lt_of_not_ge hx', hh⟩
      dsimp [b] at hb
      rw [h1 _ (by linarith [Real.pi_pos]), h1 _ (by linarith)]; simp
  have hleft : (∫ x in (a-2*π)..a, F x) = 0 := by
    rw [show (∫ x in (a-2*π)..a, F x) = ∫ _x in (a-2*π)..a, (0:ℂ) from
      intervalIntegral.integral_congr (by
        intro x hx
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
        simp [F, h0 x hx.2])]
    simp
  have hright : (∫ x in a+d..b, F x) = ∫ x in a+d..b, hatPhase k x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by dsimp [b]; linarith [Real.pi_pos])] at hx
    simp [F, h1 x hx.1]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    ← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hFp.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right F (2*π), show b - 2*π = a+d by dsimp [b]; ring,
    ← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable a (a+d))
      (hF.intervalIntegrable _ b),
    ← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable (a-2*π) a)
      (hF.intervalIntegrable _ (a+d)), hleft, zero_add, add_sub_cancel_left, hright]
  exact hatPhase_interval k (a+d)

theorem cap (s : ℝ) (hs : 11/10 ≤ s) (_hs5 : s ≤ 5) (hsn : ∀ m : ℕ, s ≠ (m:ℝ)) :
    let A := Finset.Icc 100 (100 + ⌊s⌋₊)
    let p := fun n : ℕ => 2*Real.pi*n/s
    ∃ (H : ℝ → ℝ) (r : ℝ), 0 < r ∧ (∀ k : ℕ, ContDiff ℝ k H) ∧ HasCompactSupport H ∧
      (∀ x, 0 ≤ H x) ∧
      (∀ x : ℝ, (∑ n∈A, if |x-p n| ≤ r then (1:ℝ) else 0) ≤ H x) ∧
      ∀ k : ℤ, (∫ x : ℝ, (H x:ℂ)*Complex.exp (Complex.I * (((k:ℝ)*x:ℝ):ℂ))) =
        if k=0 then ((2*Real.pi:ℝ):ℂ) else 0 := by
  intro A p
  have hs0 : 0 < s := by linarith
  have hfl : (⌊s⌋₊:ℝ) < s :=
    lt_of_le_of_ne (Nat.floor_le hs0.le) (hsn _).symm
  let δ := 2*π/s
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hv : δ * s = 2*π := div_mul_cancel₀ _ hs0.ne'
  have hgap : 0 < 2*π - δ*⌊s⌋₊ := by
    rw [sub_pos, ← hv]
    exact mul_lt_mul_of_pos_left hfl hδ
  let r := min (δ/3) ((2*π - δ*⌊s⌋₊)/3)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrδ : r ≤ δ/3 := min_le_left _ _
  have hrg : r ≤ (2*π - δ*⌊s⌋₊)/3 := min_le_right _ _
  have hp (n : ℕ) : p n = δ*n := by unfold p δ; ring
  let a := p 100 - 2*r
  let g := fun x : ℝ => Real.smoothTransition ((x-a)/r)
  let H := fun x : ℝ => g x - g (x-2*π)
  have hgs (k : ℕ) : ContDiff ℝ k g := by
    unfold g
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  have h0 (x : ℝ) (hx : x ≤ a) : g x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) hr.le)
  have h1 (x : ℝ) (hx : a+r ≤ x) : g x = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).mpr (by linarith))
  have hnn (x : ℝ) : 0 ≤ H x := sub_nonneg.mpr (Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hr.le))
  refine ⟨H,r,hr,fun k => (hgs k).sub ((hgs k).comp (by fun_prop)),?_,hnn,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := a) (b := a+r+2*π))
    intro x hx
    have hx' : H x ≠ 0 := hx
    constructor
    · by_contra! hh
      exact hx' (by unfold H; rw [h0 _ hh.le, h0 _ (by linarith [Real.pi_pos]), sub_self])
    · by_contra! hh
      exact hx' (by unfold H; rw [h1 _ (by linarith [Real.pi_pos]), h1 _ (by linarith), sub_self])
  · intro x
    by_cases hit : ∃ n ∈ A, |x - p n| ≤ r
    · obtain ⟨n,hn,hx⟩ := hit
      have hsep (i j : ℕ) (hij : i < j) : 2*r < p j-p i := by
        have hj : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
        rw [hp,hp]
        nlinarith [mul_le_mul_of_nonneg_left hj hδ.le]
      have hun (i : ℕ) (_ : i ∈ A) (hi : i ≠ n) :
          (if |x-p i| ≤ r then (1:ℝ) else 0) = 0 := by
        apply ite_eq_right
        intro hx'
        obtain ⟨hxl,hxr⟩ := abs_le.mp hx
        obtain ⟨hyl,hyr⟩ := abs_le.mp hx'
        rcases lt_or_gt_of_ne hi with h | h
        · linarith [hsep i n h]
        · linarith [hsep n i h]
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
      have hu' : (n:ℝ) ≤ 100 + (⌊s⌋₊:ℝ) := by exact_mod_cast hu
      have hlow : p 100 ≤ p n := by
        rw [hp,hp]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) hδ.le
      have hhi : p n ≤ p 100 + δ*⌊s⌋₊ := by
        rw [hp,hp, ← mul_add]
        exact mul_le_mul_of_nonneg_left (by norm_num; exact hu') hδ.le
      obtain ⟨hxl,hxr⟩ := abs_le.mp hx
      have hx₁ : a+r ≤ x := by unfold a; linarith
      have hx₀ : x-2*π ≤ a := by unfold a; linarith
      rw [Finset.sum_eq_single_of_mem n hn hun, ite_eq_left hx]
      dsimp only [H]
      rw [h1 _ hx₁, h0 _ hx₀, sub_zero]
    · rw [Finset.sum_eq_zero (fun n hn => ite_eq_right (fun hn' => hit ⟨n,hn,hn'⟩))]
      exact hnn x
  · exact hat_fourier g (hgs 0).continuous a r hr h0 h1

end Reflect17
end
end

section
noncomputable section
namespace Reflect17
open MeasureTheory

theorem majorize (H : ℝ → ℝ) (A : Finset ℕ) (x : ℕ → ℝ) (r ρ L : ℝ) (P : ℝ → ℂ)
    (hc : Continuous H) (hs : HasCompactSupport H) (hp : Continuous P) (_hρ : 0 ≤ ρ)
    (hw : ∀ n ∈ A, 0 ≤ x n ∧ ρ*x n ≤ r)
    (hh : ∀ y : ℝ, (∑ n ∈ A, if |y-x n| ≤ r then (1:ℝ) else 0) ≤ H y)
    (hl : ∀ n ∈ A, L ≤ ∫ y in Set.Icc ((1-ρ)*x n) ((1+ρ)*x n), ‖P y‖^2) :
    (A.card:ℝ)*L ≤ ∫ y : ℝ, H y*‖P y‖^2 := by
  let D := fun n : ℕ => Set.Icc ((1-ρ)*x n) ((1+ρ)*x n)
  let f := fun y : ℝ => ‖P y‖^2
  have hf : Continuous f := hp.norm.pow 2
  have hi (n : ℕ) (_ : n ∈ A) : Integrable ((D n).indicator f) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf.integrableOn_Icc
  have ht : Integrable (fun y : ℝ => H y*f y) :=
    (hc.mul hf).integrable_of_hasCompactSupport hs.mul_right
  calc
    _ = ∑ _n ∈ A, L := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ A, ∫ y : ℝ, (D n).indicator f y := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [integral_indicator (show MeasurableSet (D n) from measurableSet_Icc)]
      exact hl n hn
    _ = ∫ y : ℝ, ∑ n ∈ A, (D n).indicator f y := (integral_finsetSum A hi).symm
    _ ≤ _ := by
      apply integral_mono (integrable_finsetSum A hi) ht
      intro y
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hh y) (show 0 ≤ f y from sq_nonneg _))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hy : y ∈ D n
      · obtain ⟨hl',hu'⟩ := hy
        have hdist : |y-x n| ≤ r := abs_le.mpr (by constructor <;> nlinarith [(hw n hn).2])
        rw [Set.indicator_of_mem (show y ∈ D n from ⟨hl',hu'⟩), ite_eq_left hdist, one_mul]
      · rw [Set.indicator_of_notMem hy]
        exact mul_nonneg (by split <;> norm_num) (sq_nonneg _)

theorem mass (M δ η : ℝ) (S : Finset ℕ) (c : ℕ → ℂ) (hm : 0 < M) (hd : 0 < δ)
    (he : δ ≤ η) (he' : η < 1) (hM : 1 ≤ δ*η*M)
    (hs : ∀ m ∈ S, |(m:ℝ)-M| ≤ δ*M ∧ ‖c m‖ = 1/Real.sqrt m) :
    ∑ m∈S, ‖c m‖^2 ≤ δ*(2+η)/(1-η) := by
  have he0 := hd.trans_le he
  have h1 : 0 < 1-η := sub_pos.mpr he'
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty]; positivity
  let i := S.min' h
  let j := S.max' h
  have hi : i ∈ S := S.min'_mem h
  have hj : j ∈ S := S.max'_mem h
  have hsub : S ⊆ Finset.Icc i j :=
    fun n hn => Finset.mem_Icc.mpr ⟨S.min'_le _ hn,S.le_max' _ hn⟩
  have hc : (S.card:ℝ) ≤ δ*(2+η)*M := by
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hij : i ≤ j := S.min'_le _ hj
    have hb : (S.card:ℝ) ≤ (j:ℝ)+1-i := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show S.card+i ≤ j+1 by omega)
    nlinarith [(abs_le.mp (hs i hi).1).1, (abs_le.mp (hs j hj).1).2]
  have hb (m : ℕ) (hm' : m ∈ S) : ‖c m‖^2 ≤ 1/((1-η)*M) := by
    have hlow : (1-η)*M ≤ m := by
      nlinarith [(abs_le.mp (hs m hm').1).1, mul_le_mul_of_nonneg_right he hm.le]
    rw [(hs m hm').2, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact one_div_le_one_div_of_le (by positivity) hlow
  calc
    _ ≤ ∑ _m ∈ S, 1/((1-η)*M) := Finset.sum_le_sum hb
    _ = (S.card:ℝ)*(1/((1-η)*M)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ δ*(2+η)*M*(1/((1-η)*M)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp

end Reflect17
end
end

section
namespace Reflect17
open Finset MeasureTheory
noncomputable section
namespace Aux
lemma impossible (q s δ η : ℝ) (hd : 0 < δ) (he : η < 1)
    (h : (2*Real.pi + η)*(2+η) < q*((1-η)^4 * (4*Real.pi/s)))
    (hu : q*(δ*((1-η)^3*(4*Real.pi/s))) ≤
      (2*Real.pi+η)*(δ*(2+η)/(1-η))) : False := by
  rw [← mul_div_assoc (2*Real.pi+η)] at hu
  have h1 := (le_div_iff₀ (by linarith : 0 < 1-η)).mp hu
  have h2 := mul_lt_mul_of_pos_left h hd
  linarith only [h1,h2]

lemma within (s δ η r : ℝ) (hs : 0 < s) (hs5 : s ≤ 5) (hd : 0 < δ)
    (hde : δ ≤ η) (he : η < 1/10) (hdr : δ ≤ r / (210*Real.pi/s)) :
    ∀ n ∈ Icc 100 (100+⌊s⌋₊), 0 ≤ 2*Real.pi*(n:ℝ)/s ∧
      δ*(1-η)*(2*Real.pi*n/s) ≤ r := by
  intro n hn
  obtain ⟨ha,hb⟩ := indices s hs5 n hn
  obtain ⟨h0,h1,_⟩ := geometry s δ η n hs ha hb hd hde he
  have h2 : δ*(1-η) ≤ δ := by nlinarith
  exact ⟨h0.le,(mul_le_mul h2 h1 h0.le hd.le).trans
    ((le_div_iff₀ (by positivity : 0 < 210*Real.pi/s)).mp hdr)⟩

lemma upper (H : ℝ → ℝ) (δ δ₀ η : ℝ) (K : ℕ) (a : ℕ → ℂ) (u : ℝ)
    (hm : 0 < (K:ℝ)/300) (hd : 0 < δ) (hd₀ : δ ≤ δ₀) (hde : δ ≤ η) (he : η < 1)
    (hM : 1 ≤ δ*η*((K:ℝ)/300)) (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ = 1)
    (hb : ∀ (M : ℝ) (S : Finset ℕ) (c : ℕ → ℂ), 0 < M →
      (∀ m ∈ S, |(m:ℝ)-M| ≤ δ₀*M) →
      (∫ x : ℝ, H x * ‖∑ m ∈ S, c m*Complex.exp (Complex.I * ((M*Real.log m*x:ℝ):ℂ))‖^2)
      ≤ (2*Real.pi+η)*(∑ m ∈ S, ‖c m‖^2)) :
    let M := (K:ℝ)/300
    let P := poly (window K M δ) (coeff a u) M
    (∫ x : ℝ, H x * ‖P x‖^2) ≤ (2*Real.pi+η)*(δ*(2+η)/(1-η)) := by
  intro M P
  let S := window K M δ
  let c := fun m => star (coeff a u m)
  have hs (m : ℕ) (h : m ∈ S) : |(m:ℝ)-M| ≤ δ*M ∧ ‖c m‖ = 1/Real.sqrt m := by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    refine ⟨h2,?_⟩
    rw [show c m = star (coeff a u m) from rfl,norm_star]
    exact norm_coeff ha u (mem_Icc.mp h1).1
  have hb' := hb M S c hm (fun m h => (hs m h).1.trans (mul_le_mul_of_nonneg_right hd₀ hm.le))
  have hη := hd.trans_le hde
  exact hb'.trans (mul_le_mul_of_nonneg_left (mass M δ η S c hm hd hde he hM hs) (by positivity))

theorem reflection (s : ℝ) (w : ℝ → ℝ) (hs : 11/10 ≤ s) (hs5 : s ≤ 5)
    (hsn : ∀ m : ℕ, s ≠ (m:ℝ)) (hw : Continuous w)
    (hp : ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < w x)
    (hz : ∀ x : ℝ, x ∉ Set.Ioo (0:ℝ) 1 → w x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, 4 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
    ∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) → ∀ u b : ℝ,
    c*(∫ x in Set.Icc (0:ℝ) 1, w x) ≤ err w (defect s K a u b) := by
  have hs0 : 0 < s := by linarith
  let A := Icc 100 (100 + ⌊s⌋₊)
  let p := fun n : ℕ => 2*Real.pi*n/s
  obtain ⟨H,r,hr,hHs,hHc,hH0,hHcap,hHz⟩ := cap s hs hs5 hsn
  obtain ⟨η,he0,he,hq⟩ := choose_eta s hs
  have he1 : η < 1 := by linarith
  obtain ⟨δ₀,hd0,hB⟩ := bessel H hHs hHc hH0 hHz η he0
  let δ := min δ₀ (min η (r / (210*Real.pi/s)))
  have hd : 0 < δ := by unfold δ; positivity
  have hde : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hdr : δ ≤ r / (210*Real.pi/s) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c,N,hc,hN,ht⟩ := thresholds s δ η w hs0 hs5 hd hde he hw hp hz
  refine ⟨c,hc,N,hN,?_⟩
  intro K hK a ha u b
  by_contra! hsmall
  obtain ⟨hM,ht'⟩ := ht K hK
  have hk0 : 0 < (K:ℝ) := by exact_mod_cast show 0 < K by omega
  let M := (K:ℝ)/300
  let P := poly (window K M δ) (coeff a u) M
  have hu := upper H δ δ₀ η K a u (by positivity) hd (min_le_left _ _) hde he1 hM ha hB
  have hl := majorize H A p r (δ*(1-η)) (δ*((1-η)^3*(4*Real.pi/s))) P
    (hHs 0).continuous hHc (cont_poly _ _ _) (mul_nonneg hd.le (by linarith))
    (within s δ η r hs0 hs5 hd hde he hdr) hHcap
    (fun n hn => ht' n hn a ha u b hsmall)
  exact impossible (A.card:ℝ) s δ η hd he1 hq (hl.trans hu)

end Aux

end
end Reflect17
end

theorem Conjectures.TriangleLogSaving.SI17V2 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ (s : ℝ) (w : ℝ → ℝ), 11/10 ≤ s → s ≤ 5 → (∀ m : ℕ, s ≠ (m:ℝ)) →
(∀ order : ℕ, ContDiff ℝ order w) → (∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < w x) →
(∀ x : ℝ, x ∉ Set.Ioo (0:ℝ) 1 → w x = 0) →
∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, 4 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
let F : ℝ → ℂ := fun u => ∑ n ∈ Finset.Icc 1 K, a n*e (-(Real.log n)*u)/(Real.sqrt n:ℂ)
∀ u b : ℝ,
 let T := Real.pi*(K:ℝ)/(2*s)
 let B : ℝ → ℝ := fun y => b+y*(1-Real.log (s*y/(2*Real.pi)))
 let D : ℝ → ℂ := fun x => F (u+T*(1+x)) - e (B (T*(1+x)))*star (F (u+T*(1+x)))
 c*(∫ x in Set.Icc (0:ℝ) 1, w x) ≤ ∫ x in Set.Icc (0:ℝ) 1, w x * ‖D x‖^2) := by
  intro e s w hs hs5 hsn hw hp hz
  obtain ⟨c,hc,N,hN,hb⟩ := Reflect17.Aux.reflection s w hs hs5 hsn (hw 0).continuous hp hz
  refine ⟨c,hc,N,hN,?_⟩
  intro K hK a ha _
  exact hb K hK a ha
