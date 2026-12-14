import Conjectures.Goldbach.BwSphereMeanSquare.Prime.Base
namespace SpBWA.Block
open SpBW Finset Real MeasureTheory
noncomputable section

def F (t : ℝ) (n : ℕ) := (n:ℂ) ^ (1 + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) /
    (1 + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma lip (x y : ℝ) : ‖e x - e y‖ ≤ 16 * |x-y| := by
  rw [show e x - e y = (e (x-y)-1)*e y by rw [sub_mul,one_mul,← e_add,sub_add_cancel],
    norm_mul,e_norm,mul_one]
  let z := ((2 * Real.pi * (x-y) : ℝ) : ℂ) * Complex.I
  have h : ‖z‖ ≤ 8 * |x-y| := by
    unfold z
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2 * π)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)
  by_cases hz : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_le hz).trans (by linarith)
  · refine (norm_sub_le _ _).trans ?_
    rw [e_norm,norm_one]
    linarith

lemma logs {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    0 ≤ log y - log x ∧ log y - log x ≤ (y-x)/x ∧ (y-x)/y ≤ log y - log x := by
  have hy := hx.trans_le hxy
  refine ⟨sub_nonneg.mpr (log_le_log hx hxy),?_⟩
  rw [← log_div hy.ne' hx.ne']
  constructor
  · exact (log_le_sub_one_of_pos (div_pos hy hx)).trans_eq (by field_simp)
  · rw [show (y-x)/y = 1 - (y/x)⁻¹ by field_simp]
    exact one_sub_inv_le_log_of_pos (div_pos hy hx)

lemma delta {a k b : ℝ} (ha : 0 < a) (hk : a ≤ k) (hb : k+1 ≤ b) (β : ℝ) :
    ‖e (k*β - (β*a)*log k) - e ((k+1)*β - (β*a)*log (k+1))‖ ≤
      16 * (|β| * ((b-a)/b)) := by
  have hk0 := ha.trans_le hk
  have hp : 0 < k+1 := by positivity
  have hb0 := hp.trans_le hb
  obtain ⟨_,h₁,h₂⟩ := logs hk0 (show k ≤ k+1 by linarith)
  rw [add_sub_cancel_left] at h₁ h₂
  refine (lip _ _).trans ?_
  rw [show k*β - β*a*log k - ((k+1)*β - β*a*log (k+1)) =
       -(β * (1 - a*(log (k+1)-log k))) by ring, abs_neg,abs_mul]
  have up : a * (log (k+1)-log k) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h₁ ha.le).trans (by rw [← mul_div_assoc,mul_one];exact div_le_one_of_le₀ hk hk0.le)
  have low : 1 / b ≤ log (k+1)-log k := (one_div_le_one_div_of_le hp hb).trans h₂
  rw [abs_of_nonneg (sub_nonneg.mpr up)]
  gcongr
  rw [sub_div,div_self hb0.ne',div_eq_mul_one_div a]
  gcongr

lemma incr {a k : ℕ} (ha : 1 ≤ a) (hk : a ≤ k) (β : ℝ) :
    ‖F (β*a) (k+1) - F (β*a) k - e ((β*a) * log ((k:ℝ)+1))‖ ≤ 16 * |β| := by
  let t := β * a
  let r := ((2 * π * t : ℝ) : ℂ) * Complex.I
  have hr : r.re = 0 := by simp [r]
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have eq : F t (k+1) - F t k = ∫ y : ℝ in (k:ℝ)..(k+1:ℝ), (y:ℂ) ^ r := by
    rw [integral_cpow (r := r) (Or.inl (by rw [hr]; norm_num)), add_comm r 1,sub_div]
    simp only [F,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,Nat.cast_add,Nat.cast_one,r]
  let z := e (t * log ((k:ℝ)+1))
  have hz : (∫ _y : ℝ in (k:ℝ)..(k+1:ℝ), z) = z := by simp [intervalIntegral.integral_const]
  have hi : IntervalIntegrable (fun y : ℝ => (y:ℂ) ^ r) volume (k:ℝ) (k+1:ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    exact continuousOn_of_forall_continuousAt fun y hy =>
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (by exact ne_of_gt (hk0.trans_le hy.1)))
  change ‖F t _ - F t _ - z‖ ≤ _
  rw [eq,← hz, ← intervalIntegral.integral_sub hi intervalIntegrable_const]
  apply le_trans (b := 16 * |β| * |((k:ℝ)+1) - k|) _ (by simp)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  rw [Set.uIoc_of_le (by linarith)] at hy
  have hy0 := hk0.trans hy.1
  have phase : (y:ℂ) ^ r = e (t * log y) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy0.ne'),← Complex.ofReal_log hy0.le]
    unfold e r
    congr 1
    push_cast
    ring
  rw [phase,norm_sub_rev]
  refine (lip _ _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (logs hy0 hy.2).1,show t = β * a from rfl,abs_mul,
    Nat.abs_cast]
  have h : (a:ℝ) ≤ y := (Nat.cast_le.mpr hk).trans hy.1.le
  have hd : (a:ℝ) * (log (k+1:ℝ)-log y) ≤ 1 := by
    refine (mul_le_mul h (logs hy0 hy.2).2.1 (logs hy0 hy.2).1 hy0.le).trans ?_
    rw [mul_div_cancel₀ _ hy0.ne']
    linarith [hy.1]
  nlinarith [mul_le_mul_of_nonneg_left hd (abs_nonneg β)]

lemma localcost {a b u W : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hw : 1 ≤ W) (h : (b-a)*√u ≤ √b) :
    W*√b + W*√b + (b-a) * (W*√b * (16 * (u * ((b-a)/b))) + 16*u) ≤
    34*W*√b := by
  have hw0 : 0 ≤ W := by linarith
  have hv := sub_nonneg.mpr hab
  have hl : (b-a)^2*u ≤ b := by
    have h' := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow,Real.sq_sqrt hu, Real.sq_sqrt hb.le] at h'
  have h₁ : (b-a)*u ≤ W*√b := by
    have hu₂ : u ≤ √u := (Real.le_sqrt hu hu).mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_left hu₂ hv).trans (h.trans (le_mul_of_one_le_left (by positivity) hw))
  have h₂ : (b-a) * (W*√b * (16 * (u * ((b-a)/b)))) ≤ 16*(W*√b) := by
    calc
      _ = 16*(W*√b) * ((b-a)^2*u/b) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hl hb.le)
  linarith

def E (f : ℕ → ℂ) (c : ℂ) (t : ℝ) (n : ℕ) :=
  (∑ m ∈ Icc 1 n, f m * e (t * log m)) - c * F t n

def term (f : ℕ → ℂ) (c : ℂ) (β : ℝ) (k : ℕ) :=
  (f (k+1) - c) * e (((k+1 : ℕ):ℝ) * β)

set_option maxHeartbeats 800000 in
lemma local_bound (f : ℕ → ℂ) (c : ℂ) (hc : ‖c‖ ≤ 1) (β W : ℝ) (hβ : |β| ≤ 1) (hw : 1 ≤ W)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (h : ((b:ℝ)-a) * √|β| ≤ √b)
    (he : ∀ k ∈ Icc a b, ‖E f c (β*a) k‖ ≤ W * √b) :
    ‖∑ k ∈ Ico a b, term f c β k‖ ≤ 34 * W * √b := by
  let t := β * a
  let u := fun k : ℕ => e (k*β - t*log k)
  let g := E f c t
  let v := fun k => g k * u k
  have hu (k) : ‖u k‖ = 1 := e_norm _
  have hv (k) (hk : k ∈ Icc a b) : ‖v k‖ ≤ W * √b := by
    rw [show v k = g k * u k from rfl, norm_mul, hu, mul_one]
    exact he k hk
  let L := W*√b * (16 * (|β| * (((b:ℝ)-a)/b))) + 16*|β|
  have rem (k) (hk : k ∈ Ico a b) : ‖term f c β k - (v (k+1)-v k)‖ ≤ L := by
    obtain ⟨hka,hkb⟩ := mem_Ico.mp hk
    have heq : term f c β k - (v (k+1)-v k) = g k * (u k - u (k+1)) +
        c * (F t (k+1)-F t k - e (t*log ((k+1:ℕ):ℝ))) * u (k+1) := by
      have hh : e (t*log ((k+1:ℕ):ℝ)) * u (k+1) = e (((k+1:ℕ):ℝ) * β) := by
        dsimp only [u]
        rw [← e_add,add_sub_cancel]
      dsimp only [term,v,g,E]
      rw [sum_Icc_succ_top (by omega : 1 ≤ k+1),← hh]
      ring
    rw [heq]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_mul,hu,mul_one]
    apply add_le_add
    · apply mul_le_mul (he k (mem_Icc.mpr ⟨hka,hkb.le⟩)) _ (norm_nonneg _) (by positivity)
      dsimp only [u,t]
      rw [Nat.cast_succ]
      exact delta (by positivity) (by exact_mod_cast hka) (by exact_mod_cast hkb) _
    · apply (mul_le_of_le_one_left (norm_nonneg _) hc).trans
      rw [Nat.cast_succ]
      exact incr ha hka β
  have hrem := (norm_sum_le _ _).trans (sum_le_sum rem)
  rw [sum_sub_distrib,sum_Ico_sub v hab,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hab] at hrem
  have hvv := (norm_sub_le (v b) (v a)).trans
    (add_le_add (hv b (mem_Icc.mpr ⟨hab,le_rfl⟩)) (hv a (mem_Icc.mpr ⟨le_rfl,hab⟩)))
  have htot := localcost (Nat.cast_nonneg a) (Nat.cast_le.mpr hab)
    (by exact_mod_cast (show 0 < b by omega)) (abs_nonneg β) hβ hw h
  exact (norm_le_norm_sub_add _ (v b - v a)).trans
    ((add_le_add hrem hvv).trans (by rw [add_comm]; exact htot))

lemma chooseBlock (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hl : √(b:ℝ) < ((b:ℝ)-a) * v) :
    ∃ m : ℕ, a ≤ m ∧ m < b ∧ ((b:ℝ)-m) * v ≤ √b ∧ √b ≤ 2 * ((b:ℝ)-m) * v := by
  classical
  have h : ∃ m : ℕ, a ≤ m ∧ ((b:ℝ)-m)*v ≤ √b := ⟨b, hab, by simp⟩
  let m := Nat.find h
  obtain ⟨h₁,h₂⟩ := Nat.find_spec h
  change a ≤ m at h₁
  change ((b:ℝ)-m) * v ≤ _ at h₂
  have hm : a < m := lt_of_le_of_ne h₁ (by intro he; rw [← he] at h₂; exact hl.not_ge h₂)
  have hf := Nat.find_min h (show m-1 < Nat.find h by change m-1 < m; omega)
  have hf' := lt_of_not_ge fun hn => hf ⟨by omega,hn⟩
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at hf'
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (ha.trans hab)
  have hb2 : 1 ≤ √(b:ℝ) := Real.one_le_sqrt.mpr hb1
  have hmb : m < b := by
    by_contra! hn
    have hn' : (b:ℝ) ≤ m := by exact_mod_cast hn
    nlinarith
  refine ⟨m,h₁,hmb,h₂,?_⟩
  have h' : (m:ℝ)+1 ≤ b := by exact_mod_cast hmb
  nlinarith

lemma total (f : ℕ → ℂ) (c : ℂ) (hc : ‖c‖ ≤ 1) (β W : ℝ) (hβ : |β| ≤ 1) (hw : 1 ≤ W)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (he : ∀ m k : ℕ, a ≤ m → m ≤ k → k ≤ b → ‖E f c (β*m) k‖ ≤ W * √k) :
    ‖∑ k ∈ Ico a b, term f c β k‖ ≤ 68 * W * (√b + ((b:ℝ)-a)*√|β|) := by
  have hw0 : 0 ≤ W := by linarith
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    have hlocal (m : ℕ) (hm : a ≤ m) (hmb : m ≤ b) (h : ((b:ℝ)-m)*√|β| ≤ √b) :=
      local_bound f c hc β W hβ hw m b (ha.trans hm) hmb h (fun k hk =>
        (he m k hm (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (mem_Icc.mp hk).2)) hw0))
    by_cases hl : ((b:ℝ)-a)*√|β| ≤ √b
    · refine (hlocal a le_rfl hab hl).trans ?_
      have hnn : 0 ≤ (b:ℝ) - a := sub_nonneg.mpr (Nat.cast_le.mpr hab)
      have hnn' : 0 ≤ W * (((b:ℝ)-a) * √|β|) := by positivity
      nlinarith [show 0 ≤ W * √b by positivity]
    obtain ⟨m,hm,hmb,h₁,h₂⟩ := chooseBlock a b ha hab _ (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.mpr hβ) (lt_of_not_ge hl)
    rw [← sum_Ico_consecutive (f:=term f c β) hm hmb.le]
    apply (norm_add_le _ _).trans
    refine (add_le_add (ih m hmb hm (fun i k hi hk h => he i k hi hk (h.trans hmb.le)))
      (hlocal m hm hmb.le h₁)).trans ?_
    have hs := Real.sqrt_le_sqrt (Nat.cast_le.mpr hmb.le : (m:ℝ) ≤ b)
    linarith only [mul_le_mul_of_nonneg_left h₂ hw0,mul_le_mul_of_nonneg_left hs hw0]

lemma primeExpand (I : Finset ℕ) (x : ℝ) : P I x = ∑ m ∈ I, (w m : ℂ) * e (m*x) := by
  rw [P,sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases hp : m.Prime <;> simp [w,hp]

lemma convertSum (i j : ℕ) (hi : 2 ≤ i) (q a : ℕ) (β : ℝ) :
    P (Icc i j) ((a:ℝ)/q+β) - (c q:ℂ) * V (Icc i j) β =
      ∑ k ∈ Ico (i-1) j, term (fun m => (w m:ℂ)*e (m*((a:ℝ)/q))) (c q) β k := by
  rw [primeExpand,V,mul_sum,← sum_sub_distrib]
  let f := fun m : ℕ => (w m:ℂ)*e (m*((a:ℝ)/q+β)) - (c q:ℂ)*e (m*β)
  have h : Icc i j = Ico (i-1+1) (j+1) := by ext; simp;omega
  change ∑ m ∈ Icc i j, f m = _
  rw [h,← sum_Ico_add' f (i-1) j 1]
  apply sum_congr rfl
  intro k _
  dsimp only [f,term]
  rw [mul_add,e_add]
  ring

end
end SpBWA.Block
