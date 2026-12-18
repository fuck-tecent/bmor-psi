import Mathlib
import Conjectures.TriangleLogSaving.Cx1
import Conjectures.TriangleLogSaving.Cx2
import Conjectures.TriangleLogSaving.Cx3
import Conjectures.TriangleLogSaving.Ix3

/- CX4. Recover bounded translations from the finite logarithmic walk
of CX3. Integrating on a slightly smaller interval avoids losses at
every step. After subtracting the initial slope, CX1 bounds the
remaining Lipschitz constant, so IX3 returns an admissible frequency. -/

open Real MeasureTheory Finset intervalIntegral
namespace FullCurve
noncomputable section
def L := log (5/4:ℝ)
def e (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))
def step (j : ℕ) := log (1+1/(j:ℝ))
def tm (X k : ℕ) := log ((k:ℝ)/X)
def R (X : ℕ) := Finset.Icc X (5*X/4)
def D (F : ℝ → ℂ) (z : ℂ) (h x : ℝ) := ‖F (x+h)-z*F x‖^2
def E (F : ℝ → ℂ) (z : ℂ) (h : ℝ) := ∫ t in (0:ℝ)..(L-h), D F z h t

lemma Ll : 1/5 ≤ L := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/5)
  rw [show (4:ℝ)/5 = (5/4:ℝ)⁻¹ by norm_num,log_inv] at h
  unfold L
  linarith
lemma Lu : L ≤ 1 := (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)).trans (by norm_num)
lemma en (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
lemma ea (x y : ℝ) : e (x+y) = e x*e y := by simp [e,mul_add,Complex.exp_add]
lemma chord (x y : ℝ) : ‖e x - e y‖ ≤ |x-y| := by
  have he : e x - e y = (e (x-y)-1)*e y := by rw [sub_mul,← ea,sub_add_cancel,one_mul]
  rw [he,norm_mul,en,mul_one,e,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le
lemma sq_tri (x y z : ℂ) : ‖x-z‖^2 ≤ 2*(‖x-y‖^2+‖y-z‖^2) := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x y z) 2,
    sq_nonneg (‖x-y‖-‖y-z‖)]

variable {F : ℝ → ℂ} {z : ℂ} {h u v a b d B A : ℝ}
lemma dc (hc : Continuous F) (z : ℂ) (h : ℝ) : Continuous (D F z h) := by unfold D; fun_prop
lemma cap (hf : ∀ x, ‖F x‖ = 1) (hz : ‖z‖ = 1) (h x : ℝ) : D F z h x ≤ 4 := by
  have hp := norm_sub_le (F (x+h)) (z*F x)
  rw [norm_mul,hz,hf,hf] at hp
  exact (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans (by norm_num)

lemma part (hc : Continuous F) (ha : 0 ≤ a+u) (hb : b+u ≤ L-h)
    (hab : a ≤ b) (z : ℂ) :
    (∫ x in a..b, D F z h (x+u)) ≤ E F z h := by
  rw [intervalIntegral.integral_comp_add_right]
  exact integral_mono_interval ha (by linarith) hb (Filter.Eventually.of_forall
    (fun _ => sq_nonneg _)) ((dc hc _ _).intervalIntegrable _ _)

lemma rev (hz : ‖z‖ = 1) (F : ℝ → ℂ) (x y : ℝ) :
    ‖F x-z⁻¹*F y‖^2 = ‖F y-z*F x‖^2 := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  rw [← one_mul ‖F x-z⁻¹*F y‖,← hz,← norm_mul,mul_sub,mul_inv_cancel_left₀ hn,norm_sub_rev]

lemma walk_pt (F : ℝ → ℂ) (P : ℕ → ℝ) (hP : P 0 = 0)
    (w : ℕ → ℂ) (hw : ∀ i, ‖w i‖ = 1) (x : ℝ) (m : ℕ) :
    ‖F (x+P m)-(∏ i ∈ range m, w i)*F x‖^2 ≤
      (m:ℝ)*∑ i ∈ range m, ‖F (x+P (i+1))-w i*F (x+P i)‖^2 := by
  let g := fun i => ‖F (x+P (i+1))-w i*F (x+P i)‖
  have h : ‖F (x+P m)-(∏ i ∈ range m, w i)*F x‖ ≤ ∑ i ∈ range m, g i := by
    induction m with
    | zero => simp [hP]
    | succ m ih =>
      rw [Finset.sum_range_succ,add_comm _ (g m),Finset.prod_range_succ,mul_comm _ (w m),mul_assoc]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (w m*F (x+P m)) _).trans
      apply add_le_add le_rfl
      rw [← mul_sub,norm_mul,hw,one_mul]
      exact ih
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,g] using
    Finset.sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1:ℝ)) g

lemma walk (hc : Continuous F) (P : ℕ → ℝ) (hP : P 0 = 0)
    (w : ℕ → ℂ) (hw : ∀ i, ‖w i‖ = 1) (m : ℕ)
    (hab : a ≤ b) (hs : ∀ i < m,
      (∫ x in a..b, ‖F (x+P (i+1))-w i*F (x+P i)‖^2) ≤ A) :
    (∫ x in a..b, D F (∏ i ∈ range m, w i) (P m) x) ≤ (m:ℝ)^2*A := by
  have h := intervalIntegral.integral_mono_on (μ:=volume) hab
    ((dc hc (∏ i ∈ range m, w i) (P m)).intervalIntegrable a b)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (fun x _ => walk_pt F P hP w hw x m)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum
    (fun _ _ => by apply Continuous.intervalIntegrable; fun_prop)] at h
  apply h.trans
  have h' := Finset.sum_le_sum (s := range m) (fun i hi => hs i (Finset.mem_range.mp hi))
  rw [Finset.sum_const,card_range,nsmul_eq_mul] at h'
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)

lemma trim (hc : Continuous F) (hf : ∀ x, ‖F x‖ = 1) (hz : ‖z‖ = 1)
    (hd : 0 ≤ d) (_hs : d ≤ L-h-d) :
    E F z h ≤ (∫ x in d..L-h-d, D F z h x) + 8*d := by
  have hi := (dc hc z h).intervalIntegrable (μ:=volume)
  have bound (x : ℝ) : (∫ t in x..x+d, D F z h t) ≤ 4*d := by
    apply (intervalIntegral.integral_mono_on (show x ≤ x+d by linarith) (hi x (x+d))
      (continuous_const.intervalIntegrable _ _) (fun t _ => cap hf hz h t)).trans
    simp [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  have h₁ := bound 0
  have h₂ := bound (L-h-d)
  rw [zero_add] at h₁
  rw [sub_add_cancel] at h₂
  unfold E
  linarith only [h₁,h₂,integral_add_adjacent_intervals (hi 0 d) (hi d (L-h-d)),
    integral_add_adjacent_intervals (hi 0 (L-h-d)) (hi (L-h-d) (L-h))]

lemma twice (hc : Continuous F) (hz : ‖z‖ = 1) (hh : 0 ≤ h) (hh' : 2*h ≤ L) :
    E F (z*z) (2*h) ≤ 4*E F z h := by
  have h1 := part (a:=0) (b:=L-2*h) (h:=h) (u:=h) hc (by linarith)
    (by linarith) (by linarith) z
  have h2 := part (a:=0) (b:=L-2*h) (h:=h) (u:=0) hc (by linarith)
    (by linarith) (by linarith) z
  simp only [add_zero] at h2
  have hp (x : ℝ) : D F (z*z) (2*h) x ≤ 2*(D F z h (x+h)+D F z h x) := by
    unfold D
    rw [two_mul,← add_assoc,mul_assoc z]
    apply (sq_tri _ (z*F (x+h)) _).trans
    rw [← mul_sub,norm_mul,hz,one_mul]
  have he := intervalIntegral.integral_mono_on (μ:=volume) (show 0 ≤ L-2*h by linarith)
    ((dc hc (z*z) (2*h)).intervalIntegrable _ _)
    (by apply Continuous.intervalIntegrable; have := dc hc z h; fun_prop)
    (fun x _ => hp x)
  have hd := dc hc z h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable;fun_prop) (hd.intervalIntegrable _ _)] at he
  unfold E at *
  linarith

end
end FullCurve

open Real MeasureTheory Finset intervalIntegral
namespace FullCurve
noncomputable section
variable {F : ℝ → ℂ} {z : ℂ} {h u v a b d B A δ : ℝ}

lemma walk_signed (hc : Continuous F) (P : ℕ → ℝ) (hP : P 0 = 0)
    (m : ℕ) (hab : a ≤ b)
    (hs : ∀ i < m, ∃ z : ℂ, ‖z‖ = 1 ∧
      (∫ x in a..b, ‖F (x+P (i+1))-z*F (x+P i)‖^2) ≤ A) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (∫ x in a..b, D F z (P m) x) ≤ (m:ℝ)^2*A := by
  have hs' : ∀ i, ∃ z : ℂ, ‖z‖ = 1 ∧ (i < m →
      (∫ x in a..b, ‖F (x+P (i+1))-z*F (x+P i)‖^2) ≤ A) := by
    intro i
    by_cases hi : i < m
    · obtain ⟨w,hw,h⟩ := hs i hi
      exact ⟨w,hw,fun _ => h⟩
    exact ⟨1,norm_one,by intro h; contradiction⟩
  choose w hw he using hs'
  exact ⟨_,by rw [norm_prod]; simp [hw],walk hc P hP w hw m hab he⟩

lemma walk_approx (hc : Continuous F) (hf : ∀ x, ‖F x‖ = 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/100)
    (hh : h ∈ Set.Icc (0:ℝ) (1/100))
    (m : ℕ) (P : ℕ → ℝ) (hP : P 0 = 0)
    (hr : ∀ i ≤ m, -δ ≤ P i ∧ P i ≤ h+δ)
    (hs : ∀ i < m, ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ t, E F z t ≤ A ∧
      (P (i+1) = P i+t ∨ P i = P (i+1)+t))
    (hA : (m:ℝ)^2*A ≤ δ)
    (hap : ∀ x ∈ Set.Icc δ (L-h-δ), ‖F (x+h)-F (x+P m)‖ ≤ δ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ E F z h ≤ 12*δ := by
  have hδ : δ ≤ L-h-δ := by linarith [Ll,hh.2]
  have hs' (i) (hi : i < m) : ∃ z : ℂ, ‖z‖ = 1 ∧
      (∫ x in δ..L-h-δ, ‖F (x+P (i+1))-z*F (x+P i)‖^2) ≤ A := by
    obtain ⟨z,hz,t,ht,hp|hp⟩ := hs i hi
    · refine ⟨z,hz,?_⟩
      simp only [hp,← add_assoc]
      apply le_trans _ ht
      exact part (a:=δ) (b:=L-h-δ) (h:=t) (u:=P i) hc (by linarith [(hr i hi.le).1])
        (by linarith [(hr (i+1) hi).2]) hδ z
    · refine ⟨z⁻¹,by simp [hz],?_⟩
      simp_rw [rev hz,hp,← add_assoc]
      apply le_trans _ ht
      exact part (a:=δ) (b:=L-h-δ) (h:=t) (u:=P (i+1)) hc (by linarith [(hr (i+1) hi).1])
        (by linarith [(hr i hi.le).2]) hδ z
  obtain ⟨z,hz,hw⟩ := walk_signed hc P hP m hδ hs'
  refine ⟨z,hz,(trim hc hf hz hd hδ).trans ?_⟩
  have hdc := dc hc z (P m)
  have h₁ : (∫ x in δ..L-h-δ, D F z h x) ≤
      ∫ x in δ..L-h-δ, 2*(δ^2+D F z (P m) x) := by
    apply intervalIntegral.integral_mono_on hδ ((dc hc _ _).intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro x hx
    exact (sq_tri _ (F (x+P m)) _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hap x hx) 2) le_rfl) (by norm_num))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (continuous_const.intervalIntegrable _ _) (hdc.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul] at h₁
  have h₂ := mul_le_of_le_one_left (sq_nonneg δ)
    (by linarith [Lu,hh.1] : L-h-δ-δ ≤ 1)
  nlinarith [hw.trans hA]

lemma exponent_pos {n : ℕ} (hn : 4 ≤ n) : 8 ≤ ⌈exp (4*(n:ℝ))⌉₊ := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h : (8:ℝ) ≤ exp (4*(n:ℝ)) := by linarith [Real.add_one_le_exp (4*(n:ℝ))]
  exact_mod_cast h.trans (Nat.le_ceil _)

lemma recover_shift :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 4 ≤ n →
    ∀ (X δ : ℝ) (F : ℝ → ℂ), Continuous F → (∀ x, ‖F x‖ = 1) →
    0 < δ → δ ≤ 1/100 → 1 ≤ X →
    (∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖F x-F y‖ ≤ (δ*X)*|x-y|) →
    log X ≤ (n:ℝ)^2 →
      exp (-(4*(n:ℝ))) ≤ δ →
      (∀ j ∈ Finset.Icc ⌈exp (4*(n:ℝ))⌉₊ (⌈exp (4*(n:ℝ))⌉₊ + n), ∃ z : ℂ,
        ‖z‖ = 1 ∧ E F z (step j) ≤ δ / exp (12*(n:ℝ))) →
      ∀ h ∈ Set.Icc (1/100:ℝ) (1/50), ∃ z : ℂ, ‖z‖ = 1 ∧ E F z h ≤ 48*δ := by
  obtain ⟨n₀,_,hcx⟩ := Conjectures.TriangleLogSaving.Cx3
  refine ⟨n₀,?_⟩
  intro n hn hn' X δ F hc hf hd hd' hx hl hx' hsmall hstep h hh
  have hh' : h/2 ∈ Set.Icc (0:ℝ) (1/100) := by constructor <;> linarith [hh.1,hh.2]
  obtain ⟨m,j,s,hm,hj,hp,hr⟩ := hcx n hn (h/2) hh'
  let P := fun r => ∑ i ∈ range r, (s i:ℝ)*step (j i)
  let J := ⌈exp (4*(n:ℝ))⌉₊
  have hJ : 0 < (J:ℝ) := by
    exact (Real.exp_pos _).trans_le (Nat.le_ceil _)
  have hstepJ : step J ≤ δ := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1+1/(J:ℝ) by positivity)
    have hi : 1/(J:ℝ) ≤ exp (-(4*(n:ℝ))) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (exp_pos _) (Nat.le_ceil _)
    unfold step; linarith
  have hr' : ∀ i ≤ m, -δ ≤ P i ∧ P i ≤ h/2+δ := by
    intro i hi
    have ht : -step J ≤ P i ∧ P i ≤ h/2+step J := hr i hi
    constructor <;> linarith [ht.1,ht.2]
  have hs (i : ℕ) (hi : i < m) : ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ t,
      E F z t ≤ δ/exp (12*(n:ℝ)) ∧ (P (i+1)=P i+t ∨ P i=P (i+1)+t) := by
    obtain ⟨ha,hb,hu⟩ := hj i hi
    obtain ⟨z,hz,ht⟩ := hstep (j i) (Finset.mem_Icc.mpr ⟨ha,hb⟩)
    refine ⟨z,hz,step (j i),ht,?_⟩
    unfold P
    rw [sum_range_succ]
    rcases abs_eq (show (0:ℤ) ≤ 1 by norm_num) |>.mp hu with he|he
    · left; simp [he]
    · right; rw [he]; push_cast; ring
  have hA : (m:ℝ)^2*(δ/exp (12*(n:ℝ))) ≤ δ := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have he := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2
    rw [sq (exp _), ← Real.exp_add,show 6*(n:ℝ)+6*n=12*n by ring] at he
    nlinarith
  have hp' : |P m-h/2| ≤ exp (-2*(n:ℝ)^2) := hp
  have hap : ∀ x ∈ Set.Icc δ (L-h/2-δ), ‖F (x+h/2)-F (x+P m)‖ ≤ δ := by
    intro x hx''
    obtain ⟨ha,hb⟩ := hx''
    obtain ⟨hc',hd''⟩ := hr' m le_rfl
    have hhx : x+h/2 ∈ Set.Icc 0 L := by constructor <;> linarith [hh.1]
    have hpx : x+P m ∈ Set.Icc 0 L := by constructor <;> linarith
    apply (hl _ hhx _ hpx).trans
    rw [add_sub_add_left_eq_sub,abs_sub_comm]
    have h00 : 0 < X := by linarith
    have hu : X*exp (-2*(n:ℝ)^2) ≤ 1 := by
      conv_lhs => lhs; rw [← Real.exp_log h00]
      rw [← Real.exp_add,Real.exp_le_one_iff]
      linarith [sq_nonneg (n:ℝ)]
    rw [mul_assoc]
    exact mul_le_of_le_one_right hd.le ((mul_le_mul_of_nonneg_left hp' h00.le).trans hu)
  obtain ⟨z,hz,hw⟩ := walk_approx hc hf hd.le hd' hh' m P (by simp [P]) hr' hs hA hap
  refine ⟨z*z,by simp [hz],?_⟩
  have ht := twice hc hz hh'.1 (by linarith [Ll,hh.2])
  rw [show 2*(h/2) = h by ring] at ht
  linarith

end
end FullCurve

open Real MeasureTheory Finset intervalIntegral
namespace FullCurve
noncomputable section

lemma tm_mem {X k : ℕ} (hx : 0 < X) (hk : k ∈ R X) :
    tm X k ∈ Set.Icc 0 L := by
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hk
  have hp : (0:ℝ) < X := by positivity
  have h₁ : (1:ℝ) ≤ k/X := (one_le_div hp).mpr (by exact_mod_cast ha)
  have h₂ : (k:ℝ)/X ≤ 5/4 := by
    have ht : (4:ℝ)*k ≤ 5*X := by exact_mod_cast (show 4*k ≤ 5*X by omega)
    exact (div_le_iff₀ hp).mpr (by linarith)
  exact ⟨Real.log_nonneg h₁,Real.log_le_log (by linarith) h₂⟩

lemma gap {X k : ℕ} (hx : 0 < X) (hk : k ∈ Ico X (5*X/4)) :
    1/(2*(X:ℝ)) ≤ tm X (k+1) - tm X k ∧ tm X (k+1)-tm X k ≤ 1/(X:ℝ) := by
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hk
  have hp : (0:ℝ) < X := by positivity
  have hq : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < ((k:ℝ)+1)/k by positivity)
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < (k:ℝ)/(k+1) by positivity)
  rw [Real.log_div (by positivity) hq.ne'] at h₁
  rw [Real.log_div hq.ne' (by positivity)] at h₂
  unfold tm
  push_cast
  rw [Real.log_div (by positivity) hp.ne',Real.log_div hq.ne' hp.ne']
  constructor
  · have ht : (k:ℝ)+1 ≤ 2*X := by exact_mod_cast (show k+1 ≤ 2*X by omega)
    apply (one_div_le_one_div_of_le (by positivity) ht).trans
    have h : (k:ℝ)/(k+1) + 1/(k+1) = 1 := by field_simp
    linarith
  · have ht : (X:ℝ) ≤ k := by exact_mod_cast ha
    apply le_trans _ (one_div_le_one_div_of_le hp ht)
    have h : ((k:ℝ)+1)/k = 1+1/k := by field_simp
    linarith

lemma transfer {f : ℝ → ℝ} (hc : Continuous f) (hf : ∀ x, 0 ≤ f x)
    (hub : ∀ x, f x ≤ 4) {X : ℕ} (hx : 0 < X)
    {δ : ℝ} (hd : 0 ≤ δ) (hm : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L,
      |x-y| ≤ 1/X → f x ≤ 2*f y+δ) :
    (∑ k ∈ R X, f (tm X k)) ≤ 4+2*X*(2*(∫ t in (0:ℝ)..L, f t)+δ) := by
  have hp : (0:ℝ) < X := by positivity
  let N := 5*X/4
  have hn : X ≤ N := by unfold N; omega
  let F := fun t => 2*f t+δ
  have hF : Continuous F := by unfold F; fun_prop
  have h₁ : (∑ k ∈ Ico X N, f (tm X k)) ≤ 2*X*∫ x in tm X X..tm X N, F x := by
    rw [← sum_integral_adjacent_intervals_Ico (a := tm X) hn
      (fun _ _ => hF.intervalIntegrable _ _),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have h₀ := (tm_mem hx (k:=k) (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1,
      (Finset.mem_Ico.mp hk).2.le⟩)).1
    have h₂ := (tm_mem hx (k:=k+1) (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Ico.mp hk).1.trans (Nat.le_succ _),(Finset.mem_Ico.mp hk).2⟩)).2
    obtain ⟨hlo,hhi⟩ := gap hx hk
    have hle : tm X k ≤ tm X (k+1) := by linarith [show 0 < 1/(2*(X:ℝ)) by positivity]
    have hi : (∫ _ in tm X k..tm X (k+1), f (tm X k)) ≤ ∫ t in tm X k..tm X (k+1), F t := by
      apply intervalIntegral.integral_mono_on hle (continuous_const.intervalIntegrable _ _)
        (hF.intervalIntegrable _ _)
      intro t ht
      apply hm _ ⟨h₀,hle.trans h₂⟩ t ⟨h₀.trans ht.1,ht.2.trans h₂⟩
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    rw [intervalIntegral.integral_const,smul_eq_mul] at hi
    apply le_trans _ (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*(X:ℝ)))
    have hstep := (div_le_iff₀ (show 0 < 2*(X:ℝ) by positivity)).mp hlo
    linarith only [mul_le_mul_of_nonneg_right hstep (hf (tm X k))]
  have htm : tm X X = 0 := by simp [tm, hp.ne']
  rw [htm] at h₁
  have hN := tm_mem hx (Finset.mem_Icc.mpr ⟨hn,le_refl N⟩ : N ∈ R X)
  have h₂ : (∫ x in (0:ℝ)..tm X N, F x) ≤ ∫ x in (0:ℝ)..L, F x :=
    integral_mono_interval le_rfl hN.1 hN.2 (Filter.Eventually.of_forall
      (fun x => add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hf x)) hd))
        (hF.intervalIntegrable _ _)
  unfold F at h₂
  rw [intervalIntegral.integral_add (b := L)
    (by apply Continuous.intervalIntegrable; fun_prop) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h₂
  have h₃ := mul_le_of_le_one_left hd Lu
  have he : (∫ x in (0:ℝ)..tm X N, F x) ≤ 2*(∫ t in (0:ℝ)..L, f t)+δ := by
    apply h₂.trans
    exact add_le_add le_rfl h₃
  unfold R
  rw [← Finset.sum_Ico_add_eq_sum_Icc hn]
  linarith only [h₁,hub (tm X N),mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(X:ℝ))]

lemma diff_lipschitz {φ : ℝ → ℝ} (hf : Differentiable ℝ φ)
    {B : ℝ} (hB : ∀ x ∈ Set.Icc 0 L, |deriv φ x| ≤ B) :
    ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖e (φ x)-e (φ y)‖ ≤ B*|x-y| := by
  have h₁ (x y : ℝ) (hx : x ∈ Set.Icc 0 L) (hy : y ∈ Set.Icc 0 L) (hlt : x < y) :
      |φ y - φ x| ≤ B*|y-x| := by
    obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope φ hlt hf.continuous.continuousOn hf.differentiableOn
    have hv := hB c ⟨hx.1.trans hc.1.le,hc.2.le.trans hy.2⟩
    rw [← (eq_div_iff (sub_pos.mpr hlt).ne').mp he,abs_mul]
    exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  intro x hx y hy
  apply (chord _ _).trans
  rcases lt_trichotomy x y with h|rfl|h
  · rw [abs_sub_comm,abs_sub_comm x y]
    exact h₁ x y hx hy h
  · simp
  · exact h₁ y x hy hx h

end
end FullCurve

open Real MeasureTheory Finset intervalIntegral
namespace FullCurve
noncomputable section

def ϕ (φ : ℝ → ℝ) (t : ℝ) := e (φ t-deriv φ 0*t)
def err (X : ℕ) (φ : ℝ → ℝ) (a : ℕ → ℂ) (k : ℕ) := ‖a k-e (φ (tm X k))‖^2
def amp (φ : ℝ → ℝ) (z : ℂ) (h x : ℝ) := ‖e (φ (x+h)-φ x)-z‖^2

lemma twist (φ : ℝ → ℝ) (z : ℂ) (h x : ℝ) :
    D (ϕ φ) (z*e (-deriv φ 0*h)) h x = amp φ z h x := by
  have he : ϕ φ (x+h) - z*e (-deriv φ 0*h)*ϕ φ x =
      (e (φ (x+h)-φ x)-z)*e (φ x-deriv φ 0*(x+h)) := by
    unfold ϕ
    rw [sub_mul,← ea, mul_assoc z,← ea]
    ring_nf
  rw [D,he,norm_mul,en,mul_one,amp]

lemma point {X j k : ℕ} (hx : 0 < X) (hj : 8 ≤ j) (φ : ℝ → ℝ) (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1)
    (hm : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n)
    (hk : j*k ∈ R X) :
    amp φ (a (j+1)/a j) (step j) (tm X (j*k)) ≤
      2*(err X φ a ((j+1)*k)+err X φ a (j*k)) := by
  have hr : 1 ≤ j := by omega
  have hk' : 1 ≤ k := by
    have h := (Finset.mem_Icc.mp hk).1
    by_contra! h'
    rw [show k = 0 by omega, mul_zero] at h
    omega
  let z := a (j+1)/a j
  have hz : ‖z‖ = 1 := by unfold z;rw [norm_div,ha j hr,ha (j+1) (by omega),div_one]
  have heq : a ((j+1)*k) = z*a (j*k) := by
    rw [hm _ _ (by omega) hk',hm _ _ hr hk',← mul_assoc]
    exact congrArg (· * a k) (div_mul_cancel₀ _ (norm_ne_zero_iff.mp
      (by rw [ha j hr];norm_num) : a j ≠ 0)).symm
  have htm : tm X ((j+1)*k) = tm X (j*k)+step j := by
    have hp : (0:ℝ) < j := by exact_mod_cast hr
    have hq : (0:ℝ) < k := by exact_mod_cast hk'
    unfold tm step
    push_cast
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have eq : e (φ (tm X (j*k)+step j)-φ (tm X (j*k)))*e (φ (tm X (j*k))) =
      e (φ (tm X ((j+1)*k))) := by rw [← ea,sub_add_cancel,htm]
  have eq' : ‖a ((j+1)*k)-z*e (φ (tm X (j*k)))‖ = ‖a (j*k)-e (φ (tm X (j*k)))‖ := by
    rw [heq,← mul_sub,norm_mul,hz,one_mul]
  unfold amp
  rw [← mul_one ‖_‖, ← en (φ (tm X (j*k))),← norm_mul,sub_mul,eq]
  have h := sq_tri (e (φ (tm X ((j+1)*k)))) (a ((j+1)*k)) (z*e (φ (tm X (j*k))))
  rw [eq',norm_sub_rev (e _) (a _)] at h
  exact h

lemma one_step :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → (∀ t ∈ Set.Icc 0 L, |iteratedDeriv 2 φ t| ≤ π*X) →
    ∀ a : ℕ → ℂ, (∀ k, 1 ≤ k → ‖a k‖ = 1) →
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
    ∀ (M : ℝ), (∑ k ∈ R X, err X φ a k) ≤ X*M →
    ∀ j : ℕ, 8 ≤ j → (j:ℝ)^2 ≤ X →
      ∃ z : ℂ, ‖z‖ = 1 ∧ E (ϕ φ) z (step j) ≤ C*(4*j*M+(j:ℝ)^4/(X:ℝ)^2) := by
  obtain ⟨C,hC,X₀,hX₀,h⟩ := Conjectures.TriangleLogSaving.Cx2
  refine ⟨C,hC,X₀,hX₀,?_⟩
  intro X hX φ hd hφ a ha hm M hM j hj hj'
  let z := a (j+1)/a j
  have hz : ‖z‖ = 1 := by unfold z; rw [norm_div,ha j (by omega),ha (j+1) (by omega),div_one]
  have hx : 0 < X := by omega
  have hp : (0:ℝ) < X := by positivity
  refine ⟨z*e (-deriv φ 0*step j),by rw [norm_mul,hz,en,mul_one],?_⟩
  let I := (Finset.range (X+1)).filter (fun k => j*k ∈ R X ∧ (j+1)*k ∈ R X)
  have hsum (v : ℕ) (hv : 0 < v) (hh : ∀ k ∈ I, v*k ∈ R X) :
      (∑ k ∈ I, err X φ a (v*k)) ≤ X*M := by
    apply le_trans _ hM
    have hi : Function.Injective (fun k => v*k) := fun _ _ e => Nat.eq_of_mul_eq_mul_left hv e
    apply Finset.sum_le_sum_of_injOn (fun k => v*k) hi.injOn
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
      exact hh i hi
    · intro i hi; exact le_rfl
    · intro i _ _; exact sq_nonneg _
  have hs := Finset.sum_le_sum (s:=I) (fun k hk => point hx hj φ a ha hm (Finset.mem_filter.mp hk).2.1)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hs
  have hb : (∑ k ∈ I, amp φ z (step j) (tm X (j*k))) ≤ 4*(X*M) := by
    unfold z
    linarith only [hs,hsum j (by omega) (fun k hk => (Finset.mem_filter.mp hk).2.1),
      hsum (j+1) (by omega) (fun k hk => (Finset.mem_filter.mp hk).2.2)]
  have hstep : step j ≤ L := by
    have hj0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hj1 : (8:ℝ) ≤ j := by exact_mod_cast hj
    unfold step L
    apply Real.log_le_log (by positivity)
    linarith [show (1:ℝ)/j ≤ 1/8 from one_div_le_one_div_of_le (by norm_num) hj1]
  unfold E
  simp_rw [twist]
  rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hstep),← MeasureTheory.integral_Icc_eq_integral_Ioc]
  apply (h X hX φ hd hφ j hj hj' z hz).trans
  apply mul_le_mul_of_nonneg_left (add_le_add _ le_rfl) hC.le
  apply (div_le_iff₀ hp).mpr
  apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg j)).trans
  exact le_of_eq (by ring)

end
end FullCurve

open Real MeasureTheory Finset intervalIntegral
namespace FullCurve
noncomputable section

lemma exponent_bound (X Y C : ℝ) (n j : ℕ) (hx : 0 < X) (hL : log X = Y^2)
    (hn : (n:ℝ) ≤ Y+1) (hY : 100 ≤ Y)
    (hC : 0 < C) (hj : j ≤ ⌈exp (4*(n:ℝ))⌉₊ + n) :
    (j:ℝ)^2 ≤ X ∧ C*(4*j*exp (-20*Y)+(j:ℝ)^4/X^2) ≤ (5*C*exp (-Y))/exp (12*(n:ℝ)) := by
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have he := Real.add_one_le_exp (4*(n:ℝ))
  have ht : (j:ℝ) ≤ exp (5*Y) := by
    have h : (j:ℝ) ≤ (⌈exp (4*(n:ℝ))⌉₊:ℝ)+n := by exact_mod_cast hj
    have h' := Nat.ceil_lt_add_one (exp_pos (4*(n:ℝ))).le
    have h₁ : 2*exp (4*(n:ℝ)) ≤ exp (5*Y) := by
      have h₁ : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
      apply (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans
      rw [← exp_add,Real.exp_le_exp]
      linarith
    linarith
  have heq : X = exp (Y^2) := by rw [← hL, Real.exp_log hx]
  have hp : 10*Y ≤ Y^2 := by nlinarith
  constructor
  · apply (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2).trans
    rw [sq,← Real.exp_add,heq,Real.exp_le_exp]
    linarith
  · have h₁ : (j:ℝ)*exp (-20*Y)*exp (12*(n:ℝ)) ≤ exp (-Y) := by
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht
        (exp_pos _).le) (exp_pos _).le).trans
      rw [← exp_add, ← exp_add,Real.exp_le_exp]
      linarith
    have h₂ : (j:ℝ)^4/X^2*exp (12*(n:ℝ)) ≤ exp (-Y) := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 4) (exp_pos _).le).trans
      rw [heq, ← Real.exp_nat_mul, ← Real.exp_nat_mul,← exp_add,← exp_add,Real.exp_le_exp]
      push_cast
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₁ hC.le,
      mul_le_mul_of_nonneg_left h₂ hC.le]

lemma slope_bound {X Y M C : ℝ} (hx : 0 < X) (hL : log X = Y^2) (hY : 100 ≤ Y)
    (hm : 0 ≤ M) (hM : M ≤ exp (-20*Y)) (hC : 0 < C) :
    C*X*(M^(1/5:ℝ)+X^(-(1/3:ℝ))) ≤ (2*C*exp (-Y))*X := by
  have h₁ : M^(1/5:ℝ) ≤ exp (-Y) := by
    apply (Real.rpow_le_rpow hm hM (by norm_num : (0:ℝ) ≤ 1/5)).trans
    rw [← Real.exp_mul,Real.exp_le_exp]
    linarith
  have h₂ : X^(-(1/3:ℝ)) ≤ exp (-Y) := by
    rw [Real.rpow_def_of_pos hx,hL,Real.exp_le_exp]
    nlinarith
  linarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (show 0 ≤ C*X by positivity)]

lemma scales (δ C₁ C₂ : ℝ) (hδ : 0 < δ) (_h₁ : 0 < C₁) (_h₂ : 0 < C₂) (n₀ : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 16 ≤ X →
      let Y := √(log X)
      let n := ⌈Y⌉₊
      n₀ ≤ n ∧ 4 ≤ n ∧ log X ≤ (n:ℝ)^2 ∧ exp (-(4*(n:ℝ))) ≤ δ ∧ 1 ≤ δ*X ∧
      (∀ M : ℝ, 0 ≤ M → M ≤ exp (-20*Y) →
        C₁*X*(M^(1/5:ℝ)+(X:ℝ)^(-(1/3:ℝ))) ≤ δ*X) ∧
      ∀ j ∈ Finset.Icc ⌈exp (4*(n:ℝ))⌉₊ (⌈exp (4*(n:ℝ))⌉₊+n),
         8 ≤ j ∧ (j:ℝ)^2 ≤ X ∧
         C₂*(4*j*exp (-20*Y)+(j:ℝ)^4/(X:ℝ)^2) ≤ δ / exp (12*(n:ℝ)) := by
  let T := 100 + (n₀:ℝ) + (1+2*C₁+5*C₂)/δ
  have ht : 0 < T := by unfold T; positivity
  refine ⟨⌈exp (T^2)⌉₊,?_⟩
  intro X hX h16 Y n
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hl : log X = Y^2 := (Real.sq_sqrt (Real.log_natCast_nonneg X)).symm
  have ht' : T ≤ Y := by
    have hv : exp (T^2) ≤ X := (Nat.le_ceil _).trans (by exact_mod_cast hX)
    have hs := Real.log_le_log (exp_pos _) hv
    rw [Real.log_exp] at hs
    have hh := Real.sqrt_le_sqrt hs
    rwa [Real.sqrt_sq ht.le] at hh
  have h₀ : (0:ℝ) ≤ n₀ := Nat.cast_nonneg _
  have hv : 0 < (1+2*C₁+5*C₂)/δ := by positivity
  have hY : 100 ≤ Y := by unfold T at ht'; linarith
  have hy : Y ≤ (n:ℝ) := Nat.le_ceil _
  have hn : (n:ℝ) ≤ Y+1 := (Nat.ceil_lt_add_one (show 0 ≤ Y by linarith)).le
  have hsmall : (1+2*C₁+5*C₂)*exp (-Y) ≤ δ := by
    rw [exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm δ]
    have h : (1+2*C₁+5*C₂)/δ ≤ exp Y := by
      unfold T at ht'
      linarith [Real.add_one_le_exp Y]
    exact (div_le_iff₀ hδ).mp h
  have hN : (n₀:ℝ) ≤ n := by unfold T at ht'; linarith
  have he := Real.exp_pos (-Y)
  have hsmall₀ : exp (-Y) ≤ δ := by nlinarith
  refine ⟨by exact_mod_cast hN,by exact_mod_cast (show (4:ℝ) ≤ n by linarith),?_,?_,?_,?_,?_⟩
  · rw [hl]
    exact pow_le_pow_left₀ (by linarith) hy _
  · exact le_trans (Real.exp_le_exp.mpr (by linarith)) hsmall₀
  · have hv := mul_le_mul_of_nonneg_right hsmall₀ hx.le
    have he' : 1 ≤ exp (-Y)*X := by
      conv_rhs => rhs;rw [← exp_log hx]
      rw [← exp_add,hl]
      exact Real.one_le_exp (by nlinarith)
    exact he'.trans hv
  · intro M hm hM
    apply (slope_bound hx hl hY hm hM _h₁).trans
    exact mul_le_mul_of_nonneg_right (by nlinarith) hx.le
  · intro j hj
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hj₁,hj₂⟩ := exponent_bound X Y C₂ n j hx hl hn hY _h₂ hb
    exact ⟨(exponent_pos (show 4 ≤ n by exact_mod_cast (show (4:ℝ) ≤ n by linarith))).trans ha,
      hj₁,hj₂.trans (div_le_div_of_nonneg_right (by nlinarith) (exp_pos _).le)⟩

end
end FullCurve

open Real MeasureTheory Finset intervalIntegral
namespace FullCurve
noncomputable section

lemma phase_lip {φ : ℝ → ℝ} (hf : ContDiff ℝ 2 φ)
    {B : ℝ} (hB : ∀ x ∈ Set.Icc 0 L, |deriv φ x-deriv φ 0| ≤ B) :
    ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖ϕ φ x-ϕ φ y‖ ≤ B*|x-y| := by
  have hd := hf.differentiable (by norm_num)
  apply diff_lipschitz (φ:=fun t => φ t-deriv φ 0*t)
    (hd.sub (differentiable_const _ |>.mul differentiable_id))
  intro x hx
  have he := ((hd x).hasDerivAt.sub ((hasDerivAt_id' x).const_mul (deriv φ 0))).deriv
  simp only [mul_one] at he
  change |deriv (φ - fun y => deriv φ 0 * y) x| ≤ B
  rw [he]
  exact hB x hx

lemma phase_cont {φ : ℝ → ℝ} (hf : ContDiff ℝ 2 φ) : Continuous (ϕ φ) := by
  have := hf.continuous
  unfold ϕ e
  fun_prop

lemma final_discrete {X : ℕ} {φ : ℝ → ℝ} {δ K ε b σ : ℝ}
    (hx : 0 < X) (hd : ContDiff ℝ 2 φ) (hK : 0 < K) (hδ : 0 < δ)
    (hs : (K+1)*δ ≤ 1) (ht : 300*(K+1)*δ ≤ ε)
    (hX : 1 ≤ δ*X)
    (hl : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖ϕ φ x-ϕ φ y‖ ≤ δ*X*|x-y|)
    (hσ : |σ| ≤ K*(δ*X))
    (hI : (∫ x in Set.Icc 0 L, ‖ϕ φ x - e (b+σ*x)‖^2) ≤ K*(48*δ)) :
    |σ+deriv φ 0-deriv φ 0| ≤ 4*X ∧
    (∑ k ∈ R X, ‖e (φ (tm X k))-e (b+(σ+deriv φ 0)*tm X k)‖^2) ≤ ε*X := by
  have hp : (0:ℝ) < X := by positivity
  constructor
  · rw [add_sub_cancel_right]
    nlinarith [mul_le_mul_of_nonneg_right hs hp.le]
  let f := fun x => ‖ϕ φ x-e (b+σ*x)‖^2
  have hf : Continuous f := by have := phase_cont hd; unfold f e; fun_prop
  have h₂ (x : ℝ) : f x ≤ 4 := by
    have h := norm_sub_le (ϕ φ x) (e (b+σ*x))
    unfold ϕ at h
    rw [en,en] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)
  have h₃ (x : ℝ) (hx : x ∈ Set.Icc 0 L) (y : ℝ) (hy : y ∈ Set.Icc 0 L)
      (hxy : |x-y| ≤ 1/(X:ℝ)) : f x ≤ 2*f y + 2*((K+1)*δ) := by
    have he := chord (b+σ*x) (b+σ*y)
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul] at he
    have hsx := he.trans (mul_le_mul hσ hxy (abs_nonneg _) (by positivity))
    have hsy := (hl _ hx _ hy).trans (mul_le_mul_of_nonneg_left hxy (by positivity))
    rw [show K*(δ*X)*(1/(X:ℝ))=K*δ by field_simp] at hsx
    rw [show δ*X*(1/(X:ℝ))=δ by field_simp] at hsy
    have hc : ‖(ϕ φ x-e (b+σ*x))-(ϕ φ y-e (b+σ*y))‖ ≤ (K+1)*δ := by
      rw [sub_sub_sub_comm]
      apply (norm_sub_le _ _).trans
      linarith
    have hv := sq_tri (ϕ φ x-e (b+σ*x)) (ϕ φ y-e (b+σ*y)) 0
    simp only [sub_zero] at hv
    have hq : ((K+1)*δ)^2 ≤ (K+1)*δ := by
      rw [sq]
      exact mul_le_of_le_one_left (by positivity) hs
    unfold f
    linarith only [hv,hq,pow_le_pow_left₀ (norm_nonneg _) hc 2]
  have h₄ := transfer hf (fun _ => sq_nonneg _) h₂ hx (by positivity : 0 ≤ 2*((K+1)*δ)) h₃
  rw [intervalIntegral.integral_of_le (show 0 ≤ L by linarith [Ll]),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc] at h₄
  have eq (x : ℝ) : ‖e (φ x)-e (b+(σ+deriv φ 0)*x)‖^2 = f x := by
    unfold f ϕ
    have he : e (φ x)-e (b+(σ+deriv φ 0)*x) =
        (e (φ x-deriv φ 0*x)-e (b+σ*x))*e (deriv φ 0*x) := by
      rw [sub_mul,←ea,←ea,sub_add_cancel,add_mul,add_assoc b]
    rw [he,norm_mul,en,mul_one]
  simp_rw [eq]
  apply h₄.trans
  change (∫ x in Set.Icc 0 L, f x) ≤ K*(48*δ) at hI
  linarith only [mul_le_mul_of_nonneg_left hI hp.le,mul_le_mul_of_nonneg_right ht hp.le,
    hX,show 0 ≤ K*δ*X by positivity]

lemma linearize :
    ∃ K : ℝ, 0 < K ∧
    ∀ (B δ : ℝ) (F : ℝ → ℂ), 1 ≤ B → 0 < δ →
    (∀ x, ‖F x‖ = 1) →
    (∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖F x-F y‖ ≤ B*|x-y|) →
    (∀ h ∈ Set.Icc (1/100:ℝ) (1/50), ∃ z : ℂ, ‖z‖ = 1 ∧ E F z h ≤ 48*δ) →
    ∃ σ b : ℝ, |σ| ≤ K*B ∧
      (∫ x in Set.Icc 0 L, ‖F x - e (b+σ*x)‖^2) ≤ K*(48*δ) := by
  obtain ⟨K,hK,hi⟩ := Conjectures.TriangleLogSaving.Ix3 (1/100) (by norm_num)
  refine ⟨K,hK,?_⟩
  intro B δ F hB hδ hF hl h
  have hvol : 1/100 ≤ (volume (Set.Icc (1/100:ℝ) (1/50))).toReal := by
    rw [Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  apply hi _ measurableSet_Icc (Set.Subset.refl _) hvol B (48*δ) hB (by positivity) F
    (fun t _ => hF t) hl
  intro u hu
  obtain ⟨z,hz,hz'⟩ := h u hu
  unfold E at hz'
  rw [intervalIntegral.integral_of_le (show 0 ≤ L-u by linarith [Ll,hu.2]),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hz'
  exact ⟨z,hz,hz'⟩

end
end FullCurve

open Real FullCurve

theorem Conjectures.TriangleLogSaving.Cx4 :
let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let R := fun X : ℕ => Finset.Icc X (5*X/4)
let L := Real.log (5/4:ℝ)
∀ ε : ℝ, 0 < ε →
∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ →
 (∀ t ∈ Set.Icc 0 L, |iteratedDeriv 2 φ t| ≤ Real.pi*X) →
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
let t := fun k : ℕ => Real.log ((k:ℝ)/X)
(∑ k ∈ R X, ‖a k - e (φ (t k))‖^2) ≤ (X:ℝ)*Real.exp (-20*Real.sqrt (Real.log X)) →
∃ σ b : ℝ, |σ-deriv φ 0| ≤ 4*X ∧
 (∑ k ∈ R X, ‖e (φ (t k))-e (b+σ*t k)‖^2) ≤ ε*X := by
  intro _e _R _L ε hε
  obtain ⟨K,hK,hlin⟩ := linearize
  let δ := min (1/100 : ℝ) (min (1/(K+1)) (ε/(300*(K+1))))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/100 := min_le_left _ _
  have hs : (K+1)*δ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < K+1)).mp
      (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht : 300*(K+1)*δ ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 300*(K+1))).mp
      (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨C₁,hC₁,X₁,hX₁,hder⟩ := Conjectures.TriangleLogSaving.Cx1
  obtain ⟨C₂,hC₂,X₂,hX₂,hstep⟩ := one_step
  obtain ⟨n₀,hwalk⟩ := recover_shift
  obtain ⟨X₃,hscale⟩ := scales δ C₁ C₂ hd hC₁ hC₂ n₀
  refine ⟨max X₁ (max X₂ X₃), hX₁.trans (le_max_left _ _),?_⟩
  intro X hX φ hf hφ a ha hm _t hM
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hX
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₂
  have hx : 0 < X := by omega
  have hp : (0:ℝ) < X := by positivity
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  let Y := √(log X)
  let n := ⌈Y⌉₊
  let M := (∑ k ∈ R X, err X φ a k)/(X:ℝ)
  have hmp : 0 ≤ M := by unfold M err; positivity
  have hmb : M ≤ exp (-20*Y) := by
    apply (div_le_iff₀ hp).mpr
    rw [mul_comm]
    exact hM
  obtain ⟨hn,hn',hy,hu,hXδ,hder',hsize⟩ := hscale X h₃ (hX₁.trans h₁)
  have hl : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖ϕ φ x-ϕ φ y‖ ≤ δ*X*|x-y| := by
    apply phase_lip hf
    intro t h
    exact (hder X h₁ φ hf hφ a ha hm t h).trans (hder' M hmp hmb)
  have hu' : ∀ x, ‖ϕ φ x‖ = 1 := fun _ => en _
  have hw := hwalk n hn hn' X δ (ϕ φ) (phase_cont hf) hu' hd hd' hx' hl hy hu (by
    intro j hj
    obtain ⟨hj₁,hj₂,hj₃⟩ := hsize j hj
    obtain ⟨z,hz,he⟩ := hstep X h₂ φ hf hφ a ha hm (exp (-20*Y)) hM j hj₁ hj₂
    exact ⟨z,hz,he.trans hj₃⟩)
  obtain ⟨σ,b,hσ,hI⟩ := hlin _ δ (ϕ φ) hXδ hd hu' hl hw
  exact ⟨σ+deriv φ 0,b,final_discrete hx hf hK hd hs ht hXδ hl hσ hI⟩
