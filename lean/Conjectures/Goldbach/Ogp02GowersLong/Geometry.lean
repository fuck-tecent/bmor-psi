import Mathlib

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

variable {I J G : Type}

theorem tri (S : Finset I) (f : I → ℂ) :
    ‖𝔼 x ∈ S, f x‖ ≤ 𝔼 x ∈ S, ‖f x‖ := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem av_le {S : Finset I} {f : I → ℂ} {c : ℝ} (hs : S.Nonempty)
    (h : ∀ i ∈ S, ‖f i‖ ≤ c) : ‖𝔼 i ∈ S, f i‖ ≤ c := (tri S f).trans (expect_le hs h)

theorem av_one {S : Finset I} {f : I → ℂ} (h : ∀ i ∈ S, ‖f i‖ ≤ 1) :
    ‖𝔼 i ∈ S, f i‖ ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  exact av_le hs h

theorem star_av (S : Finset I) (f : I → ℂ) :
    star (𝔼 x ∈ S, f x) = 𝔼 x ∈ S, star (f x) := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,star_div₀,star_sum,star_natCast]

theorem sq_av (S : Finset I) (f : I → ℝ) :
    (𝔼 i ∈ S, f i)^2 ≤ 𝔼 i ∈ S, (f i)^2 := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  simpa only [mul_one,one_pow,expect_const h] using
    expect_mul_sq_le_sq_mul_sq S f (fun _ => 1)

theorem cs (S : Finset I) (f : I → ℂ) :
    ‖𝔼 i ∈ S, f i‖^2 ≤ 𝔼 i ∈ S, ‖f i‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (tri S f) 2).trans (sq_av S _)

theorem cs_weight (S : Finset I) (f w : I → ℂ) (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) :
    ‖𝔼 i ∈ S, w i * f i‖^2 ≤ 𝔼 i ∈ S, ‖f i‖^2 := by
  refine (cs S _).trans (expect_le_expect fun i hi => ?_)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw i hi)

theorem cs_nested (S : Finset I) (T : Finset J) (f : I → J → ℂ) :
    ‖𝔼 i ∈ S, 𝔼 j ∈ T, f i j‖^2 ≤ 𝔼 i ∈ S, 𝔼 j ∈ T, ‖f i j‖^2 :=
  (cs S _).trans (expect_le_expect fun i _ => cs T (f i))

theorem square (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.sq_norm,Complex.star_def,Complex.mul_conj]

theorem expand_sq (S : Finset I) (f : I → ℂ) :
    ((‖𝔼 i ∈ S, f i‖^2 : ℝ) : ℂ) = 𝔼 i ∈ S, 𝔼 j ∈ S, f i * star (f j) := by
  rw [square, star_av, expect_mul_expect]

theorem square_mean (S : Finset I) (T : Finset J) (f : I → J → ℂ) :
    (𝔼 i ∈ S, ‖𝔼 j ∈ T, f i j‖^2) ≤
    𝔼 u ∈ T, 𝔼 v ∈ T, ‖𝔼 i ∈ S, f i u * star (f i v)‖ := by
  have h : 0 ≤ 𝔼 i ∈ S, ‖𝔼 j ∈ T, f i j‖^2 :=
    expect_nonneg (fun _ _ => sq_nonneg _)
  rw [← Complex.norm_of_nonneg h,Complex.ofReal_expect]
  simp_rw [expand_sq]
  rw [expect_comm]
  refine (tri _ _).trans (expect_le_expect fun u _ => ?_)
  rw [expect_comm]
  exact tri _ _

theorem avg_prod [Fintype I] [Fintype J] (f : I × J → ℂ) :
    (𝔼 i, f i) = 𝔼 i, 𝔼 j, f (i,j) := by
  rw [← univ_product_univ,expect_product]

theorem translate [AddCommGroup G] [Fintype G] (t : G) (f : G → ℂ) :
    (𝔼 x, f (x+t)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

theorem shift_av [AddCommGroup G] [Fintype G] (t : G) (f : G → ℂ) :
    (𝔼 x, f (x-t)) = 𝔼 x, f x := by
  simp_rw [sub_eq_add_neg]
  exact translate _ _

theorem bound_mul {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx

theorem sign_choice (z : ℂ) : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ u * z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · exact ⟨0, by simp [h]⟩
  exact ⟨‖z‖ / z, by rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)],div_mul_cancel₀ _ h⟩

theorem abs_mean (S : Finset I) (f : I → ℂ) :
    ∃ u : I → ℂ, (∀ i, ‖u i‖ ≤ 1) ∧ (𝔼 i ∈ S, ‖f i‖) = ‖𝔼 i ∈ S, u i * f i‖ := by
  choose u hu he using fun i => sign_choice (f i)
  refine ⟨u,hu,?_⟩
  simp_rw [he]
  rw [← Complex.ofReal_expect,Complex.norm_of_nonneg (expect_nonneg fun _ _ => norm_nonneg _)]

theorem av_shift_nat {A u : ℕ} (hu : u ≤ A) {M : Type}
    [AddCommMonoid M] [Module ℚ≥0 M] (f : ℕ → M)
    (hz : ∀ a, a < A ∨ 2*A ≤ a → f a = 0) :
    (𝔼 a ∈ range (2*A), f (a+u)) = 𝔼 a ∈ range (2*A), f a := by
  have h₁ : ∑ a ∈ range u, f a = 0 := sum_eq_zero fun a ha =>
    hz a (Or.inl ((mem_range.mp ha).trans_le hu))
  have h₂ : ∑ a ∈ range u, f (2*A+a) = 0 :=
    sum_eq_zero fun a _ => hz _ (Or.inr (by omega))
  have he := sum_range_add f (2*A) u
  rw [h₂,add_zero,add_comm (2*A) u,sum_range_add,h₁,zero_add] at he
  simp only [expect, add_comm _ u, he]

theorem offdiag {K : ℕ} {δ : ℝ} (hk : 0 < K) (hd : 0 ≤ δ)
    (hK : 1 / K < δ) (c : ℕ → ℕ → ℝ) (hc : ∀ i, c i i ≤ 1)
    (hm : 2*δ ≤ 𝔼 i ∈ range K, 𝔼 j ∈ range K, c i j) :
    ∃ i ∈ range K, ∃ j ∈ range K, i ≠ j ∧ δ ≤ c i j := by
  have he := nonempty_range_iff.mpr hk.ne'
  by_contra! hn
  have b : (𝔼 i ∈ range K, 𝔼 j ∈ range K, c i j) ≤ δ + 1 / K := by
    refine expect_le he (fun i hi => ?_)
    have h : (𝔼 j ∈ range K, c i j) ≤ 𝔼 j ∈ range K, (δ + (if i = j then 1 else 0)) := by
      refine expect_le_expect (fun j hj => ?_)
      by_cases h : i = j
      · subst j
        simp only [ite_true]
        linarith [hc i]
      · simp only [h,ite_false,add_zero]
        exact (hn i hi j hj h).le
    refine h.trans (le_of_eq ?_)
    rw [expect_add_distrib,expect_const he,expect_eq_sum_div_card]
    simp [hi]
  linarith

theorem av_pair (S : Finset I) (T : Finset J) (g : I → ℂ)
    (f : J → I → ℂ) (b : ∀ x ∈ S, ‖g x‖ ≤ 1) :
    ‖𝔼 j ∈ T, 𝔼 x ∈ S, g x * f j x‖^2 ≤
    𝔼 i ∈ T, 𝔼 j ∈ T, ‖𝔼 x ∈ S, f i x * star (f j x)‖ := by
  rw [expect_comm]
  simp_rw [← mul_expect]
  exact (cs_weight S _ g b).trans (square_mean S T fun x i => f i x)

theorem av_vdc {K : ℕ} {δ : ℝ} {S : Finset I} (hk : 0 < K) (hK : 1 / K < δ^2 / 2)
    (g : I → ℂ) (f : ℕ → I → ℂ)
    (hg : ∀ x ∈ S, ‖g x‖ ≤ 1) (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (hδ : 0 ≤ δ) (hm : δ ≤ ‖𝔼 j ∈ range K, 𝔼 x ∈ S, g x * f j x‖) :
    ∃ i j : ℕ, i < j ∧ j < K ∧ δ^2/2 ≤ ‖𝔼 x ∈ S, f i x * star (f j x)‖ := by
  let c := fun i j => ‖𝔼 x ∈ S, f i x * star (f j x)‖
  have hc (i) : c i i ≤ 1 :=
    av_one fun x _ => bound_mul (hf i x) (by simpa using hf i x)
  have h : 2*(δ^2/2) ≤ 𝔼 i ∈ range K, 𝔼 j ∈ range K, c i j := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact (pow_le_pow_left₀ hδ hm 2).trans (av_pair S _ g f hg)
  obtain ⟨i,hi,j,hj,hn,hl⟩ := offdiag hk (by positivity) hK c hc h
  rcases lt_or_gt_of_ne hn with hij | hij
  · exact ⟨i,j,hij,mem_range.mp hj,hl⟩
  refine ⟨j,i,hij,mem_range.mp hi,?_⟩
  rw [← norm_star,star_av]
  simp only [star_mul,star_star]
  exact hl

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G]

inductive Lines (G : Type) [AddCommGroup G] : ℕ → (ℕ → G → ℂ) → Prop
  | nil : Lines G 0 (fun _ _ => 1)
  | cons {l : ℕ} {v : ℕ → G → ℂ} (t : G) (g : G → ℂ) (hb : ∀ x, ‖g x‖ ≤ 1)
      (hv : Lines G l v) : Lines G (l+1) (fun a x => g (x+a • t) * v a x)

def diff (u : ℕ × G) (W : ℕ → G → ℂ) (a : ℕ) (x : G) :=
  W a x * star (W (a+u.1) (x+u.2))

def chain : List (ℕ × G) → (ℕ → G → ℂ) → ℕ → G → ℂ
  | [], W => W
  | u::L, W => diff u (chain L W)

def boxSupport (A : ℕ) (W : ℕ → G → ℂ) : Prop :=
  (∀ a x, ‖W a x‖ ≤ 1) ∧ ∀ a, a < A ∨ 2*A ≤ a → ∀ x, W a x = 0

def size [Fintype G] (A : ℕ) (W : ℕ → G → ℂ) :=
  𝔼 a ∈ range (2*A), ‖𝔼 x, W a x‖

def steps (A : ℕ) (D : ℝ) (wide : Bool) (L : List (ℕ × G)) : Prop :=
  ∀ u ∈ L, 0 < u.1 ∧ u.1 ≤ A ∧
    (if wide then (A : ℝ) ≤ D * u.1 else (u.1 : ℝ) ≤ D)

omit [AddCommGroup G] in
theorem steps.mono {A : ℕ} {D E : ℝ} {wide : Bool} {L : List (ℕ × G)}
    (h : steps A D wide L) (he : D ≤ E) : steps A E wide L := by
  intro u hu
  obtain ⟨hp,ha,hd⟩ := h u hu
  refine ⟨hp,ha,?_⟩
  cases wide <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hd ⊢
  · exact hd.trans he
  · exact hd.trans (mul_le_mul_of_nonneg_right he (by positivity))

theorem boxSupport.difference {A : ℕ} {W : ℕ → G → ℂ} (h : boxSupport A W) (u : ℕ × G) :
    boxSupport A (diff u W) := by
  constructor
  · intro a x
    exact bound_mul (h.1 a x) (by rw [norm_star]; exact h.1 _ _)
  · intro a ha x
    rw [diff,h.2 a ha,zero_mul]

theorem boxSupport.chain {A : ℕ} {W : ℕ → G → ℂ} (h : boxSupport A W) (L : List (ℕ × G)) :
    boxSupport A (High.chain L W) := by
  induction L with
  | nil => exact h
  | cons u _ ih => exact ih.difference u

theorem diff_mul (u : ℕ × G) (V W : ℕ → G → ℂ) (a : ℕ) (x : G) :
    diff u (fun i y => V i y * W i y) a x = diff u V a x * diff u W a x := by
  simp only [diff,star_mul]
  ring

theorem Lines.bound {l : ℕ} {v : ℕ → G → ℂ} (h : Lines G l v) (a : ℕ) (x : G) :
    ‖v a x‖ ≤ 1 := by
  induction h with
  | nil => simp
  | cons _ _ hg _ ih => exact bound_mul (hg _) ih

theorem Lines.difference {l : ℕ} {v : ℕ → G → ℂ} (h : Lines G l v) (u : ℕ × G) :
    Lines G l (diff u v) := by
  induction h with
  | nil =>
    unfold diff
    simp only [star_one,mul_one]
    exact Lines.nil
  | @cons l v t g hg hv ih =>
    have he : diff u (fun a x => g (x+a • t) * v a x) =
        fun a x => (g (x+a • t) * star (g (x+a • t+(u.2+u.1 • t)))) * diff u v a x := by
      ext a x
      rw [diff_mul]
      simp only [diff,add_smul]
      rw [show x+u.2+(a • t+u.1 • t) = x+a • t+(u.2+u.1 • t) by abel]
    rw [he]
    exact Lines.cons t (fun y => g y * star (g (y+(u.2+u.1 • t))))
      (fun _ => bound_mul (hg _) (by rw [norm_star]; exact hg _)) ih

theorem Lines.mul {l k : ℕ} {v w : ℕ → G → ℂ} (h : Lines G l v) (h' : Lines G k w) :
    Lines G (l+k) (fun a x => v a x * w a x) := by
  induction h with
  | nil => simpa
  | @cons l v t g hg hv ih =>
    simp only [Nat.succ_add,mul_assoc]
    exact Lines.cons t g hg ih

theorem Lines.conj {l : ℕ} {v : ℕ → G → ℂ} (h : Lines G l v) :
    Lines G l (fun a x => star (v a x)) := by
  induction h with
  | nil => simp only [star_one]; exact Lines.nil
  | cons t g hg _ ih =>
    simp only [star_mul']
    exact Lines.cons t (fun y => star (g y)) (fun _ => by rw [norm_star]; exact hg _) ih

theorem Lines.add_step {l : ℕ} {v : ℕ → G → ℂ} (h : Lines G l v) (s : G) :
    Lines G l (fun a x => v a (x+a • s)) := by
  induction h with
  | nil => exact Lines.nil
  | cons t g hg _ ih =>
    simp only [add_assoc,← smul_add]
    exact Lines.cons (s+t) g hg ih

variable [Fintype G]

theorem drop_core {A K R : ℕ} {δ : ℝ} (hk : 0 < K) (hK : 1/K < δ^2/2)
    (hs : K*R ≤ A) (g : G → ℂ) (t : G) (W : ℕ → G → ℂ)
    (hg : ∀ x, ‖g x‖ ≤ 1) (hw : boxSupport A W) (hδ : 0 ≤ δ)
    (h : δ ≤ size A (fun a x => g (x+a • t) * W a x)) :
    ∃ d : ℕ, R ≤ d ∧ d ≤ K*R ∧ δ^2/2 ≤ size A (diff (d,- (d • t)) W) := by
  let S := range (2*A)
  obtain ⟨u,hu,he⟩ := abs_mean S (fun a => 𝔼 x, g (x+a • t) * W a x)
  let U := fun a (x : G) => u a * W a (x-a • t)
  let E := fun a => 𝔼 x, g x * U a x
  have heq (a : ℕ) : u a * (𝔼 x, g (x+a • t) * W a x) = E a := by
    rw [mul_expect]
    change _ = 𝔼 x, g x * (u a * W a (x-a • t))
    refine Fintype.expect_equiv (Equiv.addRight (a • t)) _ _ fun x => ?_
    simp only [Equiv.coe_addRight,add_sub_cancel_right]
    ring
  have hz (a : ℕ) (ha : a < A ∨ 2*A ≤ a) : E a = 0 :=
    expect_eq_zero fun _ _ => by simp [U,hw.2 a ha]
  simp_rw [heq] at he
  let T := S ×ˢ (univ : Finset G)
  let w : ℕ → ℕ × G → ℂ := fun i ax => U (ax.1+i*R) ax.2
  let G₀ : ℕ × G → ℂ := fun ax => g ax.2
  have hb (i : ℕ) (ax : ℕ × G) : ‖w i ax‖ ≤ 1 :=
    bound_mul (hu _) (hw.1 _ _)
  have hend : δ ≤ ‖𝔼 j ∈ range K, 𝔼 ax ∈ T, G₀ ax * w j ax‖ := by
    have haux (j) (hj : j ∈ range K) :
        (𝔼 ax ∈ T, G₀ ax * w j ax) = 𝔼 a ∈ S, E a := by
      have hl := (Nat.mul_le_mul_right R (mem_range.mp hj).le).trans hs
      rw [expect_product]
      exact av_shift_nat hl E hz
    rw [expect_congr rfl haux,expect_const (nonempty_range_iff.mpr hk.ne'),← he]
    exact h
  obtain ⟨i,j,hij,hj,hl⟩ := av_vdc hk hK G₀ w (fun _ _ => hg _) hb hδ hend
  let d := (j-i)*R
  have hd : R ≤ d := Nat.le_mul_of_pos_left R (by omega)
  have hd' : d ≤ K*R := Nat.mul_le_mul_right R (by omega)
  refine ⟨d,hd,hd',hl.trans ?_⟩
  let v := diff (d,- (d • t)) W
  have hi : i*R ≤ A := (Nat.mul_le_mul_right R (by omega : i ≤ K)).trans hs
  have hv : (𝔼 a ∈ S, ‖𝔼 x, v (a+i*R) x‖) = size A v :=
    av_shift_nat hi (fun a => ‖𝔼 x, v a x‖) (fun a ha => by
      simp [v,(hw.difference (d,-(d • t))).2 a ha])
  change _ ≤ size A v
  rw [← hv,expect_product]
  refine (tri _ _).trans (expect_le_expect fun a _ => ?_)
  have hji : a+j*R = a+i*R+d := by
    rw [show d = j*R-i*R by unfold d; rw [Nat.sub_mul]]
    have := Nat.mul_le_mul_right R hij.le
    omega
  have hc : (𝔼 x : G, w i (a,x) * star (w j (a,x))) =
      (u (a+i*R) * star (u (a+j*R))) * (𝔼 x, v (a+i*R) x) := by
    rw [mul_expect]
    refine Fintype.expect_equiv (Equiv.subRight ((a+i*R) • t)) _ _ fun x => ?_
    simp only [w,U,v,diff,hji,Equiv.subRight_apply,star_mul]
    rw [add_smul (a+i*R) d, show x - ((a+i*R) • t + d • t) =
      x - (a+i*R) • t + -(d • t) by abel]
    ring
  rw [hc,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (bound_mul (hu _) (by rw [norm_star]; exact hu _))

theorem stride {D : ℝ} {A : ℕ} (hd : 16 ≤ D) (ha : D^4 ≤ A) (wide : Bool) :
    ∃ K R : ℕ, 0 < K ∧ 1 / (K:ℝ) < (1/D)^2/2 ∧ 0 < R ∧ K*R ≤ A ∧
      ∀ d : ℕ, R ≤ d → d ≤ K*R → (if wide then (A:ℝ) ≤ D^4*d else (d:ℝ) ≤ D^4) := by
  have hp : 0 < D := by linarith
  let K := ⌊D^3⌋₊
  have hK : (K : ℝ) ≤ D^3 := Nat.floor_le (by positivity)
  have hk : 2*D^2 < K := by
    have ht : D^3 < (K : ℝ)+1 := Nat.lt_floor_add_one _
    have : 1 ≤ D^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg D)]
  have hk0 : 0 < (K:ℝ) := lt_trans (by positivity) hk
  have hk' : 0 < K := by exact_mod_cast hk0
  have hd4 : 2 * (K:ℝ) ≤ D^4 := by
    linarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ D^3)]
  have hKA : K ≤ A := by exact_mod_cast (show (K:ℝ) ≤ A by linarith)
  refine ⟨K,if wide then A/K else 1,hk',?_,?_,?_,?_⟩
  · rw [div_pow,one_pow,div_div,one_div_lt_one_div hk0 (by positivity)]
    linarith
  · split
    · exact Nat.div_pos hKA hk'
    · exact Nat.one_pos
  · split
    · exact Nat.mul_div_le _ _
    · simpa
  intro d hd₁ hd₂
  cases wide <;> simp only [Bool.false_eq_true,ite_false,ite_true,mul_one] at *
  · have h' : (d:ℝ) ≤ K := by exact_mod_cast hd₂
    linarith
  · have h₁ := Nat.mod_add_div A K
    have h₂ := Nat.mod_lt A hk'
    have h₃ : K ≤ K*d := Nat.le_mul_of_pos_right _ ((Nat.div_pos hKA hk').trans_le hd₁)
    have h₄ := Nat.mul_le_mul_left K hd₁
    have ha' : A ≤ 2*K*d := by nlinarith
    exact le_trans (by exact_mod_cast ha') (mul_le_mul_of_nonneg_right hd4 (by positivity))

omit [Fintype G] in
theorem chain_append (L M : List (ℕ × G)) (W : ℕ → G → ℂ) :
    chain (L++M) W = chain L (chain M W) := by
  induction L with
  | nil => rfl
  | cons u L ih => simp only [List.cons_append,chain,ih]

theorem eliminate {l : ℕ} {V : ℕ → G → ℂ} (hV : Lines G l V)
    (wide : Bool) {A : ℕ} {D : ℝ} {W : ℕ → G → ℂ}
    (hd : 16 ≤ D) (ha : D^(4^l) ≤ A) (hw : boxSupport A W)
    (hl : 1/D ≤ size A (fun a x => V a x * W a x)) :
    ∃ L : List (ℕ × G), L.length = l ∧ steps A (D^(4^l)) wide L ∧
        1 / D^(4^l) ≤ size A (chain L W) := by
  induction l generalizing A D V W with
  | zero =>
    cases hV
    refine ⟨[],rfl,(fun _ hu => by simp at hu),?_⟩
    simpa only [one_mul,pow_zero,pow_one,chain] using hl
  | succ l ih =>
    cases hV with
    | @cons _ v t g hg hv =>
      have hp : 0 < D := by linarith
      have h4 : 16 ≤ D^4 := by
        have : (16:ℝ)^4 ≤ D^4 := by gcongr
        linarith
      have he : D^(4^(l+1)) = (D^4)^(4^l) := by rw [← pow_mul,pow_succ',mul_comm]
      rw [he] at ha ⊢
      have hmono : D^4 ≤ (D^4)^(4^l) :=
        le_self_pow₀ (by linarith) (by positivity)
      obtain ⟨K,R,hk,hK,hr,hs,hstep⟩ := stride hd (hmono.trans ha) wide
      let F := fun a x => v a x * W a x
      have hf : boxSupport A F :=
        ⟨fun _ _ => bound_mul (hv.bound _ _) (hw.1 _ _), fun a ha x => by
          simp only [F,hw.2 a ha,mul_zero]⟩
      simp only [mul_assoc] at hl
      obtain ⟨d,hd₁,hd₂,hl'⟩ := drop_core hk hK hs g t F hg hf (by positivity) hl
      let u := (d,-(d • t))
      have hb : 1/D^4 ≤ size A (fun a x => diff u v a x * diff u W a x) := by
        refine le_trans (b := (1/D)^2/2) ?_ ?_
        · rw [div_pow,one_pow,div_div,one_div_le_one_div (by positivity) (by positivity)]
          have hh : 2 ≤ D^2 := by nlinarith
          linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg D)]
        · have eq : diff u F = (fun a x => diff u v a x * diff u W a x) :=
            funext fun a => funext fun x => diff_mul u v W a x
          rw [← eq]
          exact hl'
      obtain ⟨L,hL,hS,hc⟩ := ih (hv.difference u) h4 ha (hw.difference u) hb
      refine ⟨L++[u],by simp [hL],?_,?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with hz|hz
        · exact hS z hz
        · obtain rfl := List.mem_singleton.mp hz
          have h₁ : steps A (D^4) wide [u] := by
            intro z hz
            obtain rfl := List.mem_singleton.mp hz
            exact ⟨hr.trans_le hd₁,hd₂.trans hs,hstep d hd₁ hd₂⟩
          exact h₁.mono hmono _ (List.mem_singleton_self _)
      · rw [chain_append]
        exact hc

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

variable {G V : Type}

def Good : List (ℕ × G) → (ℕ → Prop) → ℕ → Prop
  | [], P, a => P a
  | u::L, P, a => Good L P a ∧ Good L P (a+u.1)

def spanD (L : List (ℕ × G)) : ℕ := (L.map Prod.fst).sum

def prodD (L : List (ℕ × G)) : ℕ := (L.map Prod.fst).prod

theorem Good.origin {P : ℕ → Prop} {L : List (ℕ × G)} {a : ℕ}
    (h : Good L P a) : P a := by
  induction L with
  | nil => exact h
  | cons _ _ ih => exact ih h.1

theorem Good.top {P : ℕ → Prop} {L : List (ℕ × G)} {a : ℕ}
    (h : Good L P a) : P (a+spanD L) := by
  induction L generalizing a with
  | nil => simpa [spanD] using (show P a from h)
  | cons u L ih =>
    simpa only [spanD,List.map_cons,List.sum_cons,add_assoc] using ih h.2

theorem Good.mono {P Q : ℕ → Prop} {L : List (ℕ × G)} {a : ℕ} (h : Good L P a)
    (hp : ∀ b, P b → Q b) : Good L Q a := by
  induction L generalizing a with
  | nil => exact hp a h
  | cons _ _ ih => exact ⟨ih h.1,ih h.2⟩

def walk [AddCommGroup V] : List (ℕ × G) → (ℕ → V) → ℕ → V
  | [], f, a => f a
  | u::L, f, a => walk L f a - walk L f (a+u.1)

theorem walk_shift [AddCommGroup V] (L : List (ℕ × G)) (f : ℕ → V) (a b : ℕ) :
    walk L (fun n => f (n+b)) a = walk L f (a+b) := by
  induction L generalizing a with
  | nil => rfl
  | cons u L ih => rw [walk,walk,ih,ih,add_right_comm a u.1 b]

theorem walk_sub [AddCommGroup V] (L : List (ℕ × G)) (f g : ℕ → V) (a : ℕ) :
    walk L (fun n => f n - g n) a = walk L f a - walk L g a := by
  induction L generalizing a with
  | nil => rfl
  | cons u L ih =>
    simp only [walk,ih]
    abel

theorem walk_front [AddCommGroup V] (L : List (ℕ × G)) (f : ℕ → V) (a : ℕ) (u : ℕ × G) :
    walk (u::L) f a = walk L (fun x => f x - f (x+u.1)) a := by
  rw [walk_sub,walk_shift,walk]

theorem walk_add (L : List (ℕ × G)) (f g : ℕ → ℝ) (a : ℕ) :
    walk L (fun n => f n + g n) a = walk L f a + walk L g a := by
  induction L generalizing a with
  | nil => rfl
  | cons u L ih =>
    simp only [walk,ih]
    abel

theorem walk_mul (L : List (ℕ × G)) (f : ℕ → ℝ) (a : ℕ) (c : ℝ) :
    walk L (fun n => c * f n) a = c * walk L f a := by
  induction L generalizing a with
  | nil => rfl
  | cons u L ih => rw [walk,walk,ih,ih,mul_sub]

theorem walk_congr (L : List (ℕ × G)) (f g : ℕ → ℝ) (a : ℕ)
    (h : ∀ b, a ≤ b → f b = g b) : walk L f a = walk L g a := by
  induction L generalizing a with
  | nil => exact h a le_rfl
  | cons u L ih =>
    rw [walk,walk,ih _ h,ih _ (fun b hb => h b (by omega))]

def Positive (G : Type) (m : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ L : List (ℕ × G), L.length ≤ m → ∀ a : ℕ, 0 < a → 0 ≤ walk L f a

theorem Positive.base {m : ℕ} {f : ℕ → ℝ} (h : Positive G m f) (a : ℕ)
    (ha : 0 < a) : 0 ≤ f a := h [] (by simp) a ha

theorem Positive.shifting {m : ℕ} {f : ℕ → ℝ} (h : Positive G m f) (d : ℕ) :
    Positive G m (fun n => f (n+d)) := by
  intro L hl a ha
  rw [walk_shift]
  exact h L hl _ (by omega)

theorem Positive.dec {m : ℕ} {f : ℕ → ℝ} (h : Positive G (m+1) f) (u : ℕ × G) :
    Positive G m (fun n => f n - f (n+u.1)) := by
  intro L hl a ha
  rw [← walk_front]
  exact h _ (by simpa) _ ha

theorem Positive.down {m n : ℕ} {f : ℕ → ℝ} (h : Positive G m f) (hn : n ≤ m) :
    Positive G n f := fun L hl => h L (hl.trans hn)

theorem walk_product (L : List (ℕ × G)) {f g : ℕ → ℝ}
    (hf : Positive G L.length f) (hg : Positive G L.length g)
    (a : ℕ) (ha : 0 < a) :
    walk L f a * g (a+spanD L) ≤ walk L (fun n => f n * g n) a := by
  induction L generalizing f g with
  | nil => simp [walk,spanD]
  | cons u L ih =>
    have he (n : ℕ) : f n*g n - f (n+u.1)*g (n+u.1) =
        (f n-f (n+u.1))*g (n+u.1) + f n*(g n-g (n+u.1)) := by ring
    rw [List.length_cons] at hf hg
    rw [walk_front L f,walk_front]
    simp_rw [he]
    rw [walk_add]
    have h₁ := ih (hf.dec u) ((hg.down (Nat.le_succ _)).shifting u.1)
    have h₂ := ih (hf.down (Nat.le_succ _)) (hg.dec u)
    have ht : 0 ≤ walk L (fun n => f n * (g n - g (n+u.1))) a :=
      le_trans (mul_nonneg (hf L (Nat.le_succ _) a ha)
        ((hg.dec u).base _ (by omega))) h₂
    have hspan : a + spanD (u :: L) = a + spanD L + u.1 := by
      simp only [spanD,List.map_cons,List.sum_cons]
      omega
    rw [hspan]
    exact h₁.trans (le_add_of_nonneg_right ht)

def recip (n : ℕ) : ℝ := 1/n

theorem recip_step (L : List (ℕ × G)) (u : ℕ × G) (a : ℕ) (ha : 0 < a) :
    walk (u::L) recip a = u.1 * walk L (fun n => recip n * recip (n+u.1)) a := by
  rw [walk_front,← walk_mul]
  refine walk_congr L _ _ a ?_
  intro n hn
  have : 0 < n := by omega
  unfold recip
  have hn' : (0:ℝ) < n+ (u.1:ℝ) := by positivity
  rw [Nat.cast_add]
  field_simp
  ring

theorem recip_positive (G : Type) (m : ℕ) : Positive G m recip := by
  induction m with
  | zero =>
    intro L h a ha
    obtain rfl : L = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [walk,recip]
    positivity
  | succ m ih =>
    intro L h a ha
    cases L with
    | nil =>
      simp only [walk,recip]
      positivity
    | cons u L =>
      have hl : L.length ≤ m := by simpa using h
      rw [recip_step L u a ha]
      apply mul_nonneg (by positivity)
      exact le_trans (mul_nonneg (ih L hl a ha) (ih.base _ (by omega)))
        (walk_product L (ih.down hl) ((ih.down hl).shifting u.1) a ha)

theorem recip_lower (L : List (ℕ × G)) (a : ℕ) (ha : 0 < a) :
    (prodD L : ℝ) / ((a + spanD L : ℕ) : ℝ)^(L.length+1) ≤ walk L recip a := by
  induction L with
  | nil => simp [walk,recip,prodD,spanD]
  | cons u L ih =>
    have hpos := recip_positive G L.length
    have hn := walk_product L hpos (hpos.shifting u.1) a ha
    rw [recip_step L u a ha]
    have ht : (a+spanD (u::L)) = a+spanD L + u.1 := by
      simp only [spanD,List.map_cons,List.sum_cons]
      omega
    rw [ht,List.length_cons]
    have hp : ((a+spanD L:ℕ):ℝ) ≤ ((a+spanD L+u.1:ℕ):ℝ) := by
      exact_mod_cast Nat.le_add_right (a+spanD L) u.1
    have hle : (prodD L:ℝ) / ((a+spanD L+u.1:ℕ):ℝ)^(L.length+1) ≤ walk L recip a :=
      le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hp _)) ih
    have h' := (mul_le_mul_of_nonneg_right hle
      (hpos.base (a+spanD L+u.1) (by omega))).trans hn
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg u.1))
    rw [show prodD (u::L) = u.1 * prodD L by simp [prodD],Nat.cast_mul,pow_succ]
    unfold recip
    ring

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

open Polynomial

def near (x e : ℝ) := ∃ z : ℤ, |x-z| ≤ e

def many (A : ℕ) (D : ℝ) (P : ℕ → Prop) : Prop :=
  1 / D ≤ 𝔼 a ∈ range (2*A), (if P a then (1:ℝ) else 0)

theorem near.mono {x e e' : ℝ} (h : near x e) (he : e ≤ e') : near x e' := by
  obtain ⟨z,h⟩ := h
  exact ⟨z,h.trans he⟩

theorem near.sub {x y e e' : ℝ} (h : near x e) (h' : near y e') :
    near (x-y) (e+e') := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := h'
  refine ⟨m-n,?_⟩
  rw [Int.cast_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hm hn)

theorem near.neg {x e : ℝ} (h : near x e) : near (-x) e := by
  obtain ⟨m,hm⟩ := h
  refine ⟨-m,?_⟩
  rwa [Int.cast_neg,neg_sub_neg,abs_sub_comm]

theorem near.scale {x e : ℝ} (h : near x e) (q : ℤ) :
    near (q*x) (|(q:ℝ)| * e) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨q*m,?_⟩
  rw [Int.cast_mul,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)

theorem near.exact_of_small {x e : ℝ} (h : near x e) (hx : |x| < 1/2) : |x| ≤ e := by
  obtain ⟨m,hm⟩ := h
  by_contra! hn
  have ht : |(m:ℝ)| < 1 := by
    have h₀ : |(m:ℝ)| ≤ |x| + |x-m| := by
      simpa only [sub_sub_cancel] using abs_sub x (x-m)
    linarith
  have : |m| < 1 := by exact_mod_cast ht
  have : m = 0 := by have := abs_lt.mp this; omega
  simp [this] at hm
  linarith

theorem many.weaken {D E : ℝ} {A : ℕ} {P Q : ℕ → Prop} (h : many A D P)
    (hd : 0 < D) (he : D ≤ E) (hp : ∀ a, P a → Q a) : many A E Q := by
  refine (one_div_le_one_div_of_le hd he).trans (h.trans (expect_le_expect ?_))
  intro a _
  by_cases h : P a
  · simp [h,hp a h]
  · simp [h]; split <;> norm_num

theorem many.exists_pt {D : ℝ} {A : ℕ} {P : ℕ → Prop} (h : many A D P)
    (hd : 0 < D) : ∃ a, P a := by
  by_contra! hn
  unfold many at h
  simp only [ite_eq_right (hn _),expect_eq_zero (f:=fun _ : ℕ => (0:ℝ)) (fun _ _ => rfl)] at h
  exact (by positivity : (0:ℝ) < 1/D).not_ge h

theorem many.diff {D : ℝ} {A : ℕ} {P : ℕ → Prop} (h : many A D P)
    (hd : 16 ≤ D) (ha : D^4 ≤ A) (hp : ∀ a, P a → A ≤ a ∧ a < 2*A) :
    ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ D^4 ∧ many A (D^4) (fun a => P a ∧ P (a+d)) := by
  have hD : 0 < D := by linarith
  obtain ⟨K,R,hk,hK,hr,hs,hstep⟩ := stride hd ha false
  let W : ℕ → ZMod 1 → ℂ := fun a _ => if P a then 1 else 0
  have hw : boxSupport A W := by
    constructor
    · intro a x
      unfold W
      split <;> simp
    · intro a h x
      have : ¬ P a := by intro h₁; have := hp a h₁; omega
      simp [W,this]
  have hv : 1/D ≤ size A (fun a x => (fun _ : ZMod 1 => (1:ℂ)) (x+a • (0:ZMod 1)) * W a x) := by
    simpa only [many,size,W,one_mul,Fintype.expect_const,apply_ite norm,norm_one,norm_zero] using h
  obtain ⟨d,h₁,h₂,h₃⟩ := drop_core hk hK hs (fun _ : ZMod 1 => 1) 0 W
    (fun _ => by simp) hw (by positivity) hv
  refine ⟨d,hr.trans_le h₁,by simpa using hstep d h₁ h₂,?_⟩
  have h₄ : 1/D^4 ≤ (1/D)^2/2 := by
    rw [div_pow,one_pow,div_div,one_div_le_one_div (by positivity) (by positivity)]
    have hh : 2 ≤ D^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg D)]
  refine (h₄.trans h₃).trans (expect_le_expect ?_)
  intro a _
  by_cases h₁ : P a <;> by_cases h₂ : P (a+d) <;> simp [High.diff,W,h₁,h₂]

theorem poly_step {p : ℤ[X]} (hn : 0 < p.natDegree) {d : ℕ} (hd : 0 < d) :
    p - taylor (d:ℤ) p ≠ 0 ∧ (p - taylor (d:ℤ) p).natDegree < p.natDegree := by
  have h₀ : p ≠ 0 := by intro h; simp [h] at hn
  have hnz : p - taylor (d:ℤ) p ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    have hall (k : ℕ) : p.eval ((k:ℤ)*d) = p.eval 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ,add_mul,one_mul,← taylor_eval,← he,ih]
    have hin : Set.Infinite (Set.range (fun k : ℕ => (k:ℤ)*d)) := by
      apply Set.infinite_range_of_injective
      intro i j h
      exact_mod_cast mul_right_cancel₀ (by positivity : (d:ℤ) ≠ 0) h
    have hp : p = C (p.eval 0) := by
      refine eq_of_infinite_eval_eq _ _ (hin.mono ?_)
      rintro _ ⟨k,rfl⟩
      simp [hall]
    have : p.natDegree = 0 := by rw [hp,natDegree_C]
    omega
  have hdeg := degree_sub_lt_left (show p.degree = (taylor (d:ℤ) p).degree by
    rw [degree_taylor]) h₀ (leadingCoeff_taylor _ _).symm
  exact ⟨hnz, (natDegree_lt_natDegree hnz hdeg)⟩

def tame (p : ℤ[X]) (D : ℝ) (k : ℕ) : Prop :=
  ∀ a : ℕ, |((p.eval (a:ℤ) : ℤ):ℝ)| ≤ (D * (1+a))^k

theorem tame_step {D : ℝ} {k : ℕ} {d : ℕ} {p : ℤ[X]} (h : tame p D k)
    (hd : 16 ≤ D) (hk : 1 ≤ k) (hd' : (d:ℝ) ≤ D^4) :
    tame (p - taylor (d:ℤ) p) (D^6) k := by
  have hp : 0 < D := by linarith
  intro a
  rw [eval_sub,taylor_eval,← Nat.cast_add,Int.cast_sub]
  have h₁ : (D * (1+a))^k ≤ (D * (1+↑(a+d : ℕ)))^k := by gcongr; omega
  have h₂ : 1 ≤ D^4 := one_le_pow₀ (by linarith)
  have h₃ : 2*D*(1+d) ≤ D^6 := by
    have h₄ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ D^5)
    have h₅ := mul_le_mul_of_nonneg_left (by linarith : 1+(d:ℝ) ≤ 2*D^4) hp.le
    linarith [show 0 ≤ D^5 by positivity]
  have h₆ : 2*(D*(1+↑(a+d : ℕ))) ≤ D^6 * (1+a) := by
    rw [Nat.cast_add]
    have h₇ := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ 1+(a:ℝ))
    linarith [show 0 ≤ D * (d:ℝ) * a by positivity]
  refine (abs_sub _ _).trans ((add_le_add ((h _).trans h₁) (h _)).trans ?_)
  rw [← two_mul]
  calc
    _ ≤ (2:ℝ)^k * (D * (1+↑(a+d : ℕ)))^k :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    _ ≤ _ := by rw [← mul_pow]; gcongr

theorem poly_const {k A : ℕ} {D e ψ : ℝ} {P : ℕ → Prop} {p : ℤ[X]}
    (hD : 0 < D) (hp : p ≠ 0) (hdeg : p.natDegree = 0) (ht : tame p D k)
    (hm : many A D P) (hn : ∀ a : ℕ, P a → near (((p.eval ↑a : ℤ) : ℝ) * ψ) e) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ D^k ∧ near (q*ψ) e := by
  obtain ⟨a,h⟩ := hm.exists_pt hD
  have h₀ := eq_C_of_natDegree_eq_zero hdeg
  have h₁ : p.eval (a:ℤ) = p.eval 0 := by rw [h₀,eval_C,eval_C]
  have h₂ : p.eval 0 ≠ 0 := by
    intro h
    have hh := congrArg (eval 0) h₀
    rw [eval_C] at hh
    apply hp
    rw [h₀,← hh,h,map_zero]
  have ha₀ := hn a h
  rw [h₁] at ha₀
  refine ⟨(p.eval 0).natAbs,Int.natAbs_pos.mpr h₂,?_,?_⟩
  · simpa using ht 0
  · have hh : ((p.eval 0).natAbs:ℝ) = |((p.eval 0:ℤ):ℝ)| := by simp
    rw [hh,abs_eq_max_neg]
    rcases le_total ((p.eval 0 : ℤ):ℝ) (-((p.eval 0 : ℤ):ℝ)) with h | h
    · rw [max_eq_right h,neg_mul]
      exact ha₀.neg
    · rw [max_eq_left h]
      exact ha₀

theorem poly_return {m k A : ℕ} {D e ψ : ℝ} {P : ℕ → Prop} {p : ℤ[X]}
    (hd : 16 ≤ D) (ha : D^(6^m) ≤ A) (hk : 1 ≤ k)
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ m) (ht : tame p D k)
    (hm : many A D P) (hb : ∀ a, P a → A ≤ a ∧ a < 2*A)
    (he : 0 ≤ e) (hn : ∀ a : ℕ, P a → near (((p.eval ↑a : ℤ) : ℝ) * ψ) e) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (D^(6^m))^k ∧ near (q*ψ) ((2:ℝ)^m*e) := by
  induction m generalizing D e P p with
  | zero =>
    simpa only [pow_zero,pow_one,one_mul] using
      poly_const (by linarith : 0 < D) hp (Nat.eq_zero_of_le_zero hdeg) ht hm hn
  | succ m ih =>
    have hD : 0 < D := by linarith
    have h₆ : 16 ≤ D^6 := hd.trans (le_self_pow₀ (by linarith) (by norm_num))
    have hx : D^(6^(m+1)) = (D^6)^(6^m) := by rw [← pow_mul,pow_succ']
    have h₄ : D^4 ≤ D^(6^(m+1)) := by
      gcongr
      · linarith
      · rw [pow_succ]; have := Nat.one_le_pow m 6 (by decide); omega
    by_cases hzero : p.natDegree = 0
    · obtain ⟨q,hq,h₁,h₂⟩ := poly_const hD hp hzero ht hm hn
      have hle : D ≤ D^(6^(m+1)) := le_self_pow₀ (by linarith) (by positivity)
      refine ⟨q,hq,h₁.trans (by gcongr),h₂.mono ?_⟩
      exact le_mul_of_one_le_left he (one_le_pow₀ (by norm_num))
    obtain ⟨d,hp',hd',hm'⟩ := hm.diff hd (h₄.trans ha) hb
    obtain ⟨hz,hl⟩ := poly_step (Nat.pos_of_ne_zero hzero) hp'
    rw [hx] at ha ⊢
    have hle : D^4 ≤ D^6 := by gcongr <;> linarith
    let P' := fun a => P a ∧ P (a+d)
    have h₀ : many A (D^6) P' := hm'.weaken (by positivity) hle (fun _ h => h)
    have hn' (a : ℕ) (h : P' a) :
        near ((((p - taylor (d:ℤ) p).eval ↑a : ℤ) : ℝ) * ψ) (e+e) := by
      rw [eval_sub,taylor_eval,← Nat.cast_add,Int.cast_sub,sub_mul]
      exact (hn a h.1).sub (hn (a+d) h.2)
    obtain ⟨q,hq,hq',hq''⟩ :=
      ih h₆ ha hz (by omega) (tame_step ht hd hk hd') h₀ (fun a h => hb a h.1)
        (add_nonneg he he) hn'
    refine ⟨q,hq,hq',?_⟩
    rwa [pow_succ, mul_assoc,two_mul]

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

open Polynomial
variable {G : Type}

def denD : List (ℕ × G) → ℕ → ℕ
  | [], a => a
  | u::L, a => denD L a * denD L (a+u.1)

def tailD : List (ℕ × G) → ℕ → ℕ
  | [], _ => 1
  | u::L, a => tailD L a * denD L (a+u.1)

def numerator : List (ℕ × G) → (ℕ → ℤ) → ℕ → ℤ
  | [], j, a => j a
  | u::L, j, a => numerator L j a * denD L (a+u.1) - numerator L j (a+u.1) * denD L a

def denPoly : List (ℕ × G) → ℤ[X]
  | [] => X
  | u::L => denPoly L * taylor (u.1:ℤ) (denPoly L)

def numPoly : List (ℕ × G) → ℤ[X]
  | [] => 1
  | u::L => numPoly L * taylor (u.1:ℤ) (denPoly L) -
    taylor (u.1:ℤ) (numPoly L) * denPoly L

theorem denD_eq (L : List (ℕ × G)) (a : ℕ) : denD L a = a * tailD L a := by
  induction L with
  | nil => simp [denD,tailD]
  | cons u L ih => rw [denD,tailD,ih,mul_assoc]

theorem denD_pos (L : List (ℕ × G)) {a : ℕ} (ha : 0 < a) : 0 < denD L a := by
  induction L generalizing a with
  | nil => exact ha
  | cons u L ih => exact Nat.mul_pos (ih ha) (ih (by omega))

theorem denD_bound (L : List (ℕ × G)) {a A : ℕ} (ha : a+spanD L ≤ A) :
    denD L a ≤ A^(2^L.length) := by
  induction L generalizing a with
  | nil => simpa [denD,spanD] using ha
  | cons u L ih =>
    have h : a+(u.1+spanD L) ≤ A := ha
    rw [denD,List.length_cons,pow_succ,pow_mul,sq]
    exact Nat.mul_le_mul (ih (by omega)) (ih (by omega))

theorem den_eval (L : List (ℕ × G)) (a : ℕ) : (denPoly L).eval (a:ℤ) = (denD L a:ℤ) := by
  induction L generalizing a with
  | nil => rw [denPoly,denD,eval_X]
  | cons u L ih =>
    rw [denPoly,eval_mul,taylor_eval,← Nat.cast_add,ih,ih,denD,Nat.cast_mul]

theorem num_eval (L : List (ℕ × G)) (a : ℕ) :
    (numPoly L).eval (a:ℤ) = numerator L (fun _ => 1) a := by
  induction L generalizing a with
  | nil => rw [numPoly,numerator,eval_one]
  | cons u L ih =>
    rw [numPoly,eval_sub,eval_mul,eval_mul,taylor_eval,taylor_eval,← Nat.cast_add,
      den_eval,den_eval,ih,ih,numerator]

theorem num_walk (L : List (ℕ × G)) (j : ℕ → ℤ) {a : ℕ} (ha : 0 < a) :
    (numerator L j a : ℝ) = denD L a * walk L (fun b => (j b:ℝ) / b) a := by
  induction L generalizing a with
  | nil =>
    simp only [numerator,denD,walk]
    field_simp
  | cons u L ih =>
    rw [numerator,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      ih ha,ih (by omega : 0 < a+u.1),denD,Nat.cast_mul,walk]
    ring

theorem num_recip (L : List (ℕ × G)) {a : ℕ} (ha : 0 < a) :
    (((numPoly L).eval (a:ℤ) : ℤ):ℝ) = denD L a * walk L recip a := by
  simp only [num_eval,num_walk L (fun _ => 1) ha,Int.cast_one]
  rfl

theorem num_nonzero (L : List (ℕ × G)) (hp : ∀ u ∈ L, 0 < u.1) : numPoly L ≠ 0 := by
  suffices h : 0 < (numPoly L).eval 0 by intro he; simp [he] at h
  induction L with
  | nil => simp [numPoly]
  | cons u L ih =>
    have hd : 0 < (denPoly L).eval (u.1:ℤ) := by
      rw [den_eval]
      exact_mod_cast denD_pos L (hp u (List.mem_cons_self ..))
    have hz : (denPoly L).eval 0 = 0 := by simpa [denD_eq] using den_eval L 0
    rw [numPoly,eval_sub,eval_mul,eval_mul,taylor_eval,zero_add,hz,mul_zero,sub_zero]
    exact mul_pos (ih (fun v hv => hp v (List.mem_cons_of_mem _ hv))) hd

theorem poly_degree (L : List (ℕ × G)) :
    (denPoly L).natDegree ≤ 2^L.length ∧ (numPoly L).natDegree ≤ 2^L.length := by
  induction L with
  | nil => simp [denPoly,numPoly]
  | cons u L ih =>
    rw [denPoly,numPoly,List.length_cons,pow_succ,mul_two]
    constructor
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_taylor]
      exact add_le_add ih.1 ih.1
    · refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
        (natDegree_mul_le.trans ?_)) <;> rw [natDegree_taylor] <;> exact add_le_add ih.2 ih.1

theorem num_eval_bound (L : List (ℕ × G)) {a A : ℕ} (ha : a+spanD L ≤ A) :
    |(((numPoly L).eval (a:ℤ) : ℤ):ℝ)| ≤ (2*(1+(A:ℝ)))^(2^L.length) := by
  induction L generalizing a with
  | nil =>
    simp only [numPoly,eval_one,Int.cast_one,abs_one,List.length_nil,pow_zero,pow_one]
    linarith [Nat.cast_nonneg (α:=ℝ) A]
  | cons u L ih =>
    let n := 2^L.length
    let B := 1+(A:ℝ)
    have h : a+(u.1+spanD L) ≤ A := ha
    have h₁ : a + spanD L ≤ A := by omega
    have h₂ : a+u.1+spanD L ≤ A := by omega
    have hden (b : ℕ) (hb : b+spanD L ≤ A) : |((denD L b:ℤ):ℝ)| ≤ B^n := by
      rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
      refine le_trans (b:= (A:ℝ)^n) (by exact_mod_cast denD_bound L hb) ?_
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by unfold B; linarith) _
    rw [numPoly,eval_sub,eval_mul,eval_mul,taylor_eval,taylor_eval,← Nat.cast_add,
      den_eval,den_eval,Int.cast_sub,Int.cast_mul,Int.cast_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,List.length_cons,pow_succ,pow_mul,sq]
    have hb : 0 < B := by unfold B; positivity
    have h₃ := mul_le_mul (ih h₁) (hden _ h₂) (abs_nonneg _) (by positivity)
    have h₄ := mul_le_mul (ih h₂) (hden _ h₁) (abs_nonneg _) (by positivity)
    refine (add_le_add h₃ h₄).trans ?_
    change (2*B)^n * B^n + (2*B)^n * B^n ≤ (2*B)^n * (2*B)^n
    rw [← mul_add,← two_mul]
    exact mul_le_mul_of_nonneg_left (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by unfold n; positivity))
        (by positivity)) (by positivity)

theorem span_bound (L : List (ℕ × G)) {D : ℝ} (hd : ∀ u ∈ L, (u.1:ℝ) ≤ D) :
    (spanD L:ℝ) ≤ L.length * D := by
  induction L with
  | nil => simp [spanD]
  | cons u L ih =>
    rw [show spanD (u::L) = u.1+spanD L by rfl,Nat.cast_add,List.length_cons,
      Nat.cast_succ,add_mul,one_mul,add_comm (_*D)]
    exact add_le_add (hd u (by simp)) (ih (fun v hv => hd v (List.mem_cons_of_mem _ hv)))

theorem num_tame (L : List (ℕ × G)) {D : ℝ} (hD : 16 ≤ D)
    (hl : (L.length : ℝ) ≤ D) (hd : ∀ u ∈ L, (u.1:ℝ) ≤ D) :
    tame (numPoly L) (D^4) (2^L.length) := by
  have hp : 0 < D := by linarith
  have hs : (spanD L:ℝ) ≤ D^2 := by
    rw [sq]
    exact (span_bound L hd).trans (mul_le_mul_of_nonneg_right hl hp.le)
  intro a
  refine (num_eval_bound L (le_refl (a+spanD L))).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  rw [Nat.cast_add]
  have h₁ : 16 ≤ D^2 := by nlinarith
  have h₂ : 16*D^2 ≤ D^4 := by nlinarith [sq_nonneg (D^2 - 16)]
  have h₃ : 2 ≤ D^4 := by linarith
  linarith [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) a)]

theorem walk_error {L : List (ℕ × G)} {a : ℕ} {f g : ℕ → ℝ} {e : ℝ}
    (h : Good L (fun b => |f b - g b| ≤ e) a) :
    |walk L f a - walk L g a| ≤ 2^L.length * e := by
  induction L generalizing a with
  | nil => simpa [walk] using (show |f a-g a| ≤ e from h)
  | cons u L ih =>
    rw [walk,walk,sub_sub_sub_comm,List.length_cons,pow_succ']
    exact (abs_sub _ _).trans ((add_le_add (ih h.1) (ih h.2)).trans (le_of_eq (by ring)))

theorem walk_int {L : List (ℕ × G)} {a : ℕ} {f : ℕ → ℝ}
    (h : Good L (fun b => ∃ z : ℤ, f b = z) a) : ∃ z : ℤ, walk L f a = z := by
  induction L generalizing a with
  | nil => exact h
  | cons u L ih =>
    obtain ⟨z,hz⟩ := ih h.1
    obtain ⟨w,hw⟩ := ih h.2
    exact ⟨z-w,by rw [walk,hz,hw,Int.cast_sub]⟩

theorem near_num {L : List (ℕ × G)} {a : ℕ} {v : ℕ → ℝ} {e ψ : ℝ} (ha : 0 < a)
    (j : ℕ → ℤ)
    (hclose : Good L (fun b => |v b - ((j b:ℝ) / b + ψ * recip b)| ≤ e) a)
    (hzero : ∃ r : ℤ, walk L v a = r) :
    near ((((numPoly L).eval (a:ℤ) : ℤ):ℝ) * ψ) ((denD L a:ℝ)*(2^L.length*e)) := by
  obtain ⟨r,hr⟩ := hzero
  have h := walk_error (f:=v) (g:=fun b => (j b:ℝ) / b + ψ * recip b) hclose
  rw [walk_add,walk_mul,hr] at h
  refine ⟨(denD L a:ℤ)*r - numerator L j a,?_⟩
  rw [num_recip L ha,Int.cast_sub,Int.cast_mul,Int.cast_natCast,num_walk L j ha]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  have he (x y z t : ℝ) (hx : 0 ≤ x) :
      |x*y*ψ - (x*z-x*t)| = x * |z - (t + ψ*y)| := by
    rw [show x*y*ψ - (x*z-x*t) = -(x*(z-(t+ψ*y))) by ring,abs_neg,abs_mul,abs_of_nonneg hx]
  exact he _ _ _ _ (Nat.cast_nonneg _)

theorem tail_coprime {L : List (ℕ × G)} {a A : ℕ}
    (ha : a.Prime) (ha₁ : A ≤ a) (hs : ∀ u ∈ L, 0 < u.1)
    (h : Good L (fun b => b < 2*A) a) : Nat.Coprime a (tailD L a) := by
  have h' (L' : List (ℕ × G)) (b : ℕ) (hb : a < b) (hg : Good L' (fun c => c < 2*A) b) :
      Nat.Coprime a (denD L' b) := by
    induction L' generalizing b with
    | nil =>
      rw [denD,ha.coprime_iff_not_dvd]
      intro hd
      have h₂ : b < 2*A := hg
      have h₃ : a ∣ b-a := Nat.dvd_sub hd (dvd_refl _)
      have := Nat.le_of_dvd (by omega : 0 < b-a) h₃
      omega
    | cons u R ih =>
      rw [denD]
      exact (ih b hb hg.1).mul_right (ih _ (by omega) hg.2)
  induction L with
  | nil => simp [tailD]
  | cons u L ih =>
    rw [tailD]
    refine (ih (fun v hv => hs v (by simp [hv])) h.1).mul_right (h' _ _ ?_ h.2)
    exact Nat.lt_add_of_pos_right (hs u (by simp))

theorem num_dvd {L : List (ℕ × G)} (j : ℕ → ℤ) (a : ℕ) :
    (a:ℤ) ∣ numerator L j a - j a * tailD L a := by
  induction L with
  | nil => simp [numerator,tailD]
  | cons u L ih =>
    rw [numerator,tailD,Nat.cast_mul,denD_eq L a,Nat.cast_mul]
    rw [show numerator L j a * (denD L (a+u.1):ℤ) -
      numerator L j (a+u.1) * (a * (tailD L a:ℤ)) -
      j a * ((tailD L a:ℤ) * denD L (a+u.1)) =
      (numerator L j a - j a * tailD L a) * denD L (a+u.1) -
      (a:ℤ) * (numerator L j (a+u.1) * tailD L a) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ih _) (dvd_mul_right _ _)

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

variable {G : Type}

theorem prod_steps {T : ℝ} {A : ℕ} {L : List (ℕ × G)} (hs : steps A T true L)
    (ht : 0 < T) : (A:ℝ)^L.length ≤ T^L.length * prodD L := by
  induction L with
  | nil => simp [prodD]
  | cons u L ih =>
    have h : (A:ℝ) ≤ T*u.1 := (hs u (by simp)).2.2
    have h₁ := ih (fun v hv => hs v (List.mem_cons_of_mem _ hv))
    have h₂ := mul_le_mul h h₁ (by positivity) (by positivity)
    rw [List.length_cons,pow_succ',pow_succ' T,show prodD (u::L) = u.1 * prodD L by
      simp [prodD],Nat.cast_mul]
    exact h₂.trans (le_of_eq (by ring))

theorem recip_wide {T W : ℝ} {a A : ℕ} {L : List (ℕ × G)} (hs : steps A T true L)
    (hT : 1 ≤ T) (ha : 0 < a) (hA : 0 < A) (hb : a+spanD L ≤ 2*A)
    (hw : (2*T)^(L.length+1) ≤ W) :
    1 ≤ (A:ℝ) * W * walk L recip a := by
  have ht : 0 < T := by linarith
  have h₁ := prod_steps hs ht
  have h₂ : 1 ≤ (A:ℝ) * (2*T)^(L.length+1) *
      ((prodD L:ℝ) / (2*A:ℝ)^(L.length+1)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,mul_pow,mul_pow 2 T]
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hT (Nat.le_succ _)) (Nat.cast_nonneg _))
    calc
      _ = (A:ℝ) * 2^(L.length+1) * A^L.length := by rw [pow_succ (A:ℝ)]; ring
      _ ≤ (A:ℝ) * 2^(L.length+1) * (T^(L.length+1) * prodD L) :=
        mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = _ := by ring
  refine h₂.trans (mul_le_mul (by gcongr) (le_trans ?_ (recip_lower L a ha))
    (by positivity) (by have : 0 < W := lt_of_lt_of_le (by positivity) hw; positivity))
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hb) _

theorem near.remove_int {z : ℤ} {x e : ℝ} (h : near x e) : near (x-z) e := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n-z,?_⟩
  rwa [Int.cast_sub,sub_sub_sub_cancel_right]

theorem sharpen {L : List (ℕ × G)} {a A q : ℕ} {p : ℤ} {ψ e W : ℝ}
    (ha : 0 < a) (hw : 0 ≤ W)
    (hl : 1 ≤ (A:ℝ)*W*walk L recip a)
    (hs : |(((numPoly L).eval (a:ℤ) : ℤ):ℝ)| * |q*ψ-p| < 1/2)
    (hn : near ((((numPoly L).eval (a:ℤ) : ℤ):ℝ) * ψ) ((denD L a:ℝ)*(2^L.length*e))) :
    |q*ψ-p| ≤ (A:ℝ)*W*(q*(2^L.length*e)) := by
  let b := (numPoly L).eval (a:ℤ)
  have h₁ := (hn.scale (q:ℤ)).remove_int (z:=b*p)
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),Int.cast_mul] at h₁
  change near (q * ((b:ℝ)*ψ) - (b:ℝ)*p) _ at h₁
  rw [show (q:ℝ)*((b:ℝ)*ψ) - (b:ℝ)*p = b*(q*ψ-p) by ring] at h₁
  have h₂ := h₁.exact_of_small (by rw [abs_mul]; exact hs)
  have hc : 0 ≤ walk L recip a := recip_positive G L.length _ le_rfl a ha
  have hb : (b:ℝ) = denD L a * walk L recip a := num_recip L ha
  rw [abs_mul,hb,abs_of_nonneg (by positivity : (0:ℝ) ≤ denD L a * walk L recip a),
    mul_assoc,mul_left_comm (q:ℝ)] at h₂
  have h₃ := le_of_mul_le_mul_left h₂ (by exact_mod_cast denD_pos L ha)
  calc
    _ ≤ (A:ℝ)*W*walk L recip a * |q*ψ-p| :=
      le_mul_of_one_le_left (abs_nonneg _) hl
    _ ≤ _ := by rw [mul_assoc ((A:ℝ)*W)]; exact mul_le_mul_of_nonneg_left h₃ (by positivity)

theorem prime_recover {L : List (ℕ × G)} {a A : ℕ} {f : ℕ → ℝ} {e : ℝ}
    (ha : a.Prime) (ha₁ : A ≤ a) (hs : ∀ u ∈ L, 0 < u.1)
    (hb : Good L (fun b => b < 2*A) a) (j : ℕ → ℤ)
    (hc : Good L (fun b => |f b - (j b:ℝ) / b| ≤ e) a)
    (hz : ∃ z : ℤ, walk L f a = z)
    (he : (denD L a:ℝ) * (2^L.length * e) < 1) : near (f a) e := by
  obtain ⟨z,hz⟩ := hz
  have h := walk_error (f:=f) (g:=fun b => (j b:ℝ) / b) hc
  have hs' := lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) he
  rw [hz,← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (denD L a)),← abs_mul,mul_sub,
    ← num_walk L j ha.pos] at hs'
  have hi : |(denD L a:ℤ)*z - numerator L j a| < 1 := by exact_mod_cast hs'
  have heq : numerator L j a = (denD L a:ℤ)*z := by have := abs_lt.mp hi; omega
  have hdiv : (a:ℤ) ∣ numerator L j a := by
    rw [heq,denD_eq,Nat.cast_mul,mul_assoc]
    exact dvd_mul_right _ _
  have hg : (a:ℤ) ∣ j a * (tailD L a:ℤ) := by
    simpa using dvd_sub hdiv (num_dvd (L:=L) j a)
  obtain ⟨r,hr⟩ := (tail_coprime ha ha₁ hs hb).isCoprime.dvd_of_dvd_mul_right hg
  have hx : (0:ℝ) < a := by exact_mod_cast ha.pos
  have hv : (j a:ℝ)/a = r := by rw [hr,Int.cast_mul,Int.cast_natCast]; field_simp
  refine ⟨r,?_⟩
  rw [← hv]
  exact hc.origin

theorem recenter {A b q : ℕ} {W e ψ M f : ℝ} {j p : ℤ}
    (hA : 0 < A) (hb : A ≤ b) (hw : 2 ≤ W) (he : 0 ≤ e)
    (hm : M ≤ W) (hq : (q:ℝ) ≤ W) (hψ : |q*ψ-p| ≤ (A:ℝ)*W*(q*(M*e)))
    (hf : |f - ((j:ℝ) / b + ψ * recip b)| ≤ e) :
    |q*f - ((((q:ℤ)*j+p:ℤ):ℝ) / b)| ≤ W^4 * e := by
  have hx : (0:ℝ) < b := by exact_mod_cast hA.trans_le hb
  have hp : 0 < W := by linarith
  have h₁ : |(q*ψ-p) / b| ≤ W * (q * (W*e)) := by
    rw [abs_div,abs_of_pos hx,div_le_iff₀ hx]
    refine hψ.trans ?_
    rw [mul_comm _ (b:ℝ),← mul_assoc (b:ℝ) W]
    exact mul_le_mul (by gcongr) (by gcongr) (by
      have hpp : 0 ≤ (q:ℝ)*(M*e) := nonneg_of_mul_nonneg_right
        ((abs_nonneg _).trans hψ) (by positivity)
      exact hpp) (by positivity)
  have h₂ : |q*(f - ((j:ℝ)/b + ψ*recip b))| ≤ (q:ℝ)*e := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [show (q:ℝ)*f - ((q:ℝ)*j+p)/b =
    q*(f - ((j:ℝ)/b + ψ*recip b)) + (q*ψ-p)/b by unfold recip; ring]
  refine (abs_add_le _ _).trans ((add_le_add h₂ h₁).trans ?_)
  have hr : 1+W^2 ≤ W^3 := by
    have : 1 ≤ W^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg W)]
  calc
    _ = (q:ℝ) * (1+W^2) * e := by ring
    _ ≤ W * W^3 * e := by gcongr
    _ = _ := by ring

def rankCost (l : ℕ) : ℕ := 4 * 6^(2^l) * 2^l + 2 * (l+1)

def smallScale (l A : ℕ) : ℝ := (2*(A:ℝ))^(2*(2^l)+4)

theorem scale_facts {A l : ℕ} (ha : (2:ℝ) ≤ A) :
    1 ≤ smallScale l A ∧ (A:ℝ) ≤ smallScale l A ∧
    (2*A:ℝ)^(2^l) ≤ smallScale l A ∧
    (2*(1+↑(2*A : ℕ)):ℝ)^(2^l) ≤ smallScale l A ∧
    (2:ℝ)^(2^l) ≤ smallScale l A := by
  have h₁ : (1:ℝ) ≤ 2 * A := by linarith
  have h₂ : (2*A:ℝ)^(2^l) ≤ smallScale l A :=
    pow_le_pow_right₀ h₁ (by omega)
  have h₃ : (2*A:ℝ) ≤ (2*A:ℝ)^(2^l) :=
    le_self_pow₀ h₁ (by positivity)
  refine ⟨h₁.trans (h₃.trans h₂), (by linarith : (A:ℝ) ≤ 2*A).trans (h₃.trans h₂),
    h₂,?_,le_trans (pow_le_pow_left₀ (by norm_num) (by linarith) _) h₂⟩
  refine le_trans (b:=((2*A:ℝ)^2)^(2^l)) (pow_le_pow_left₀ (by positivity) ?_ _) ?_
  · push_cast
    nlinarith
  · rw [← pow_mul]
    exact pow_le_pow_right₀ h₁ (by omega)

theorem rank_facts {l : ℕ} {D : ℝ} (hd : 16 ≤ D) :
    (D^4)^(6^(2^l)) ≤ D^rankCost l ∧
      ((D^4)^(6^(2^l)))^(2^l) ≤ D^rankCost l ∧
      (2*D)^(l+1) ≤ D^rankCost l ∧ D ≤ D^rankCost l := by
  have hp : 1 ≤ D := by linarith
  have hn : 1 ≤ 2^l := Nat.one_le_pow _ _ (by decide)
  have h : ((D^4)^(6^(2^l)))^(2^l) ≤ D^rankCost l := by
    rw [← pow_mul,← pow_mul,← mul_assoc]
    exact pow_le_pow_right₀ hp (Nat.le_add_right ..)
  refine ⟨(le_self_pow₀ (one_le_pow₀ (one_le_pow₀ hp)) (by omega)).trans h,h,?_,
    le_self_pow₀ hp (by unfold rankCost; positivity)⟩
  refine le_trans (b:=(D^2)^(l+1)) (pow_le_pow_left₀ (by nlinarith) (by nlinarith) _) ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hp (Nat.le_add_left ..)

end OGPLongProof.High

end
