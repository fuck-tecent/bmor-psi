import Conjectures.Erdos.P82.Part007

section SourceEntCap
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {F : Type} [AddCommGroup F] [Fintype F]
variable {m : ℕ} {C l : ℝ} {p : F → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cap_contraction (hg : GGMT m C) (hC : 1 ≤ C) (hm : ∀ x : F, m • x = 0)
    (hp : Prob p) (hc : Cap p l) (hl : 0 < l) (hl' : l ≤ 1)
    {t : ℝ} (ht : ∀ x, p x ≤ t) :
    let v := -log (energy (conv p p))
    let u := -log t
    u ≤ v ∧ l*(log (Nat.card F)-v) ≤ 13*C*(v-u) := by
  let v := -log (energy (conv p p))
  let u := -log t
  let q := collision (conv p p)
  let k := halves p
  have hq : Prob q := prob_collision (prob_conv hp hp)
  have hd : Dom q (conv p p) := dom_collision (prob_conv hp hp)
  obtain ⟨huv,hi,hΔ,hh,hkl⟩ := collision_info hp ht
  change u ≤ v at huv
  change pairInfo q k ≤ v-u at hi
  change delta q k ≤ v-u at hΔ
  change av q (fun s => H (k s)) ≤ v at hh
  change av q (fun s => KL (k s) p) ≤ v-u at hkl
  obtain ⟨V,hV,hW⟩ := halves_mean_subgroup hg hC hm hp hq hd
  have hc' : l*log (Nat.card F) - l*av q (fun s => log (Nat.card (V s))) ≤
      av q (fun s => residual (k s) (V s)) + av q (fun s => KL (k s) p) := by
    have h := av_mono hq fun s hs => cap_entropy hp (halves_prob hp (hd s hs))
      (halves_dom hp s) hc (V s)
    rw [av_mul, av_sub, av_const hq, av_add, mul_sub] at h
    exact h
  have he : 2*C*(pairInfo q k + 2*delta q k) ≤ 6*C*(v-u) := by
    have h := mul_le_mul_of_nonneg_left
      (show pairInfo q k + 2*delta q k ≤ 3*(v-u) by linarith) (show 0 ≤ 2*C by linarith)
    linarith
  have h1 : av q (fun s => residual (k s) (V s)) ≤ 6*C*(v-u) := hV.trans he
  have h2 : av q (fun s => log (Nat.card (V s))) ≤ v+6*C*(v-u) :=
    hW.trans (add_le_add hh he)
  have h3 := mul_le_mul_of_nonneg_left h2 hl.le
  have h4 := mul_le_mul_of_nonneg_right hl' (mul_nonneg
    (show 0 ≤ 6*C by linarith) (sub_nonneg.mpr huv))
  have h5 := mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr huv)
  refine ⟨huv,?_⟩
  change l*(log (Nat.card F)-v) ≤ 13*C*(v-u)
  linarith only [hc',h1,h3,h4,h5,hkl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cap_step_numeric (hC : 1 ≤ C) (_hl : 0 < l) (hl' : l ≤ 1)
    {R u v A : ℝ} (huv : u ≤ v) (hs : l*(R-v) ≤ 13*C*(v-u))
    (hA : 0 ≤ A) (hu : R-u ≤ A) :
    R-v ≤ A*exp (-(1/(100*C))*l*2) := by
  have hc : 0 < C := by linarith
  have h : 0 ≤ 1 + (-(1/(100*C))*l*2) := by
    field_simp
    linarith
  have h1 := mul_le_mul_of_nonneg_right hu h
  have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (-(1/(100*C))*l*2)) hA
  have h3 : R-v ≤ (R-u)*(1 + (-(1/(100*C))*l*2)) := by
    have h4 := mul_le_mul_of_nonneg_right hl' (sub_nonneg.mpr huv)
    have h5 := mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr huv)
    field_simp
    linarith only [h4,h5,hs,huv]
  linarith only [h1,h2,h3]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cap_decay (hg : GGMT m C) (hC : 1 ≤ C) (hm : ∀ x : F, m • x = 0)
    (hp : Prob p) (hc : Cap p l) (hl : 0 < l) (hl' : l ≤ 1) (j : ℕ) :
    log (Nat.card F) - (-log (energy (dyad p j))) ≤
      2*log (Nat.card F)*exp (-(1/(100*C))*l*j) := by
  have hr := log_nat_card_nn F
  have he (n : ℕ) : log (energy (dyad p n)) ≤ 0 :=
    log_nonpos (energy_pos (prob_dyad hp n)).le (energy_le (prob_dyad hp n))
  induction j using Nat.twoStepInduction with
  | zero =>
    rw [Nat.cast_zero,mul_zero,exp_zero,mul_one]
    linarith [he 0]
  | one =>
    have hc' : 0 < C := by linarith
    have h : 1/2 ≤ exp (-(1/(100*C))*l*1) := by
      apply le_trans _ (add_one_le_exp _)
      field_simp
      linarith
    rw [Nat.cast_one]
    linarith [he 1,mul_le_mul_of_nonneg_left h hr]
  | more n ih _ =>
    obtain ⟨h1,h2⟩ := cap_contraction hg hC hm (prob_dyad hp (n+1)) (cap_dyad hp hc _)
      hl hl' (t := energy (dyad p n)) (conv_le_energy (dyad p n))
    have h := cap_step_numeric hC hl hl' h1 h2
      (show 0 ≤ 2*log (Nat.card F)*exp (-(1/(100*C))*l*n) by positivity) ih
    rw [mul_assoc,← exp_add,← mul_add,← Nat.cast_ofNat (n := 2),← Nat.cast_add] at h
    exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cap_energy (hg : GGMT m C) (hC : 1 ≤ C) (hm : ∀ x : F, m • x = 0)
    (hp : Prob p) (hc : Cap p l) (hl : 0 < l) (hl' : l ≤ 1)
    {j : ℕ} (hj : 100*C*log 8 ≤ l*j) :
    energy (dyad p j) ≤ exp (-3*log (Nat.card F)/4) := by
  have hc' : 0 < C := by linarith
  have h : exp (-(1/(100*C))*l*j) ≤ 1/8 := by
    have h1 : -(1/(100*C))*l*j ≤ -log 8 := by
      field_simp
      linarith
    apply (exp_le_exp.mpr h1).trans
    rw [exp_neg, exp_log (by norm_num)]
    norm_num
  have hs := cap_decay hg hC hm hp hc hl hl' j
  have he := mul_le_mul_of_nonneg_left h (log_nat_card_nn F)
  rw [← log_le_log_iff (energy_pos (prob_dyad hp j)) (exp_pos _), log_exp]
  linarith
end
end Bounty.Regular82.Ent
end SourceEntCap
section SourcePairBase
namespace Bounty.Regular82.Pairing
open Finset Ent
open scoped Classical ComplexConjugate
noncomputable section
variable {X Y F G : Type} [Fintype X] [Fintype Y]
variable [AddCommGroup F] [AddCommGroup G] [Fintype F] [Fintype G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Bichar (K : F → G → ℂ) : Prop where
  norm (x : F) (y : G) : ‖K x y‖ = 1
  left (x x' : F) (y : G) : K (x + x') y = K x y * K x' y
  right (x : F) (y y' : G) : K x (y + y') = K x y * K x y'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Separates (K : F → G → ℂ) : Prop :=
  ∀ y, (∀ x, K x y = 1) → y = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def trans (K : X → Y → ℂ) : Y → X → ℂ := fun y x => K x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fourier (K : X → Y → ℂ) (a : X → ℂ) (y : Y) : ℂ :=
  ∑ x, a x * K x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bil (K : X → Y → ℂ) (a : X → ℂ) (b : Y → ℂ) : ℂ :=
  ∑ x, ∑ y, a x * K x y * b y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def major (K : X → Y → ℂ) (a : X → ℂ) (q : Y → ℝ) : ℝ :=
  ∑ y, q y * ‖fourier K a y‖
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def double (a : F → ℂ) (s : F) : ℂ := ∑ x, a x * a (s - x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def iter (a : F → ℂ) : ℕ → F → ℂ
  | 0 => a
  | j+1 => double (iter a j)
variable {K : F → G → ℂ}
omit [Fintype F] [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Bichar.transpose (h : Bichar K) : Bichar (trans K) :=
  ⟨fun y x => h.norm x y, fun y z x => h.right x y z, fun y x u => h.left x u y⟩
omit [Fintype F] [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Bichar.conj (h : Bichar K) (x : F) (y : G) :
    K x y * (starRingEnd ℂ) (K x y) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm]
  norm_num
omit [Fintype F] [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Bichar.sub (h : Bichar K) (x : F) (y z : G) :
    K x (y - z) = K x y * (starRingEnd ℂ) (K x z) := by
  calc
    _ = K x (y - z) * (K x z * (starRingEnd ℂ) (K x z)) := by rw [h.conj, mul_one]
    _ = _ := by rw [← mul_assoc, ← h.right, sub_add_cancel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem orthogonal (h : Bichar K) (hs : Separates K) (y z : G) :
    ∑ x, K x y * conj (K x z) = if y = z then (Fintype.card F : ℂ) else 0 := by
  by_cases hy : y = z
  · subst z
    simp [h.conj]
  rw [ite_eq_right hy]
  simp_rw [← h.sub]
  obtain ⟨u, hu⟩ : ∃ u, K u (y - z) ≠ 1 := by
    by_contra! hh
    exact hy (sub_eq_zero.mp (hs _ hh))
  have he : (K u (y - z) - 1) * (∑ x, K x (y - z)) = 0 := by
    rw [sub_mul, one_mul, mul_sum]
    simp_rw [← h.left]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addLeft u) (fun x => K x (y - z)))
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hu)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem parseval (h : Bichar K) (hs : Separates K) (b : G → ℂ) :
    ∑ x, ‖fourier (trans K) b x‖ ^ 2 =
      (Fintype.card F : ℝ) * ∑ y, ‖b y‖ ^ 2 := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj, fourier, trans, map_sum, map_mul]
  calc
    _ = ∑ y, ∑ z, b z * conj (b y) * (∑ x, K x z * conj (K x y)) := by
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by
      simp_rw [orthogonal h hs]
      simp [mul_sum, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem jensen {p : X → ℝ} (hp : Prob p) (f : X → ℝ) :
    (∑ x, p x * f x) ^ 2 ≤ ∑ x, p x * f x ^ 2 := by
  let c := ∑ x, p x * f x
  have h : 0 ≤ ∑ x, (p x * f x ^ 2 - (p x * f x) * (2 * c) + p x * c ^ 2) := by
    apply sum_nonneg
    intro x _
    have := mul_nonneg (hp.1 x) (sq_nonneg (f x - c))
    linarith
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hp.2] at h
  change 0 ≤ _ - c * (2 * c) + 1 * c ^ 2 at h
  change c ^ 2 ≤ _
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iter_le {a : F → ℂ} {p : F → ℝ} (ha : ∀ x, ‖a x‖ ≤ p x) (j : ℕ) :
    ∀ x, ‖iter a j x‖ ≤ dyad p j x := by
  induction j with
  | zero => exact ha
  | succ j ih =>
    intro x
    rw [iter, dyad]
    refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (ih s) (ih _) (norm_nonneg _) ((norm_nonneg _).trans (ih s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourier_double (h : Bichar K) (a : F → ℂ) (y : G) :
    fourier K (double a) y = fourier K a y ^ 2 := by
  unfold fourier double
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply Fintype.sum_equiv (Equiv.subRight x)
  intro s
  change a x * a (s - x) * K s y = a (s - x) * K (s - x) y * (a x * K x y)
  have he : K x y * K (s - x) y = K s y := by rw [← h.left, add_comm, sub_add_cancel]
  rw [← he]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem major_nn {q : Y → ℝ} (hq : Prob q) (J : X → Y → ℂ) (a : X → ℂ) :
    0 ≤ major J a q := sum_nonneg fun y _ => mul_nonneg (hq.1 y) (norm_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem major_pow (h : Bichar K) {q : G → ℝ} (hq : Prob q) (a : F → ℂ) (j : ℕ) :
    major K a q ^ (2 ^ j) ≤ major K (iter a j) q := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
    rw [pow_succ, pow_mul, iter]
    refine (pow_le_pow_left₀ (pow_nonneg (major_nn hq K a) _) ih 2).trans ?_
    unfold major
    simp_rw [fourier_double h, norm_pow]
    exact jensen hq (fun y => ‖fourier K (iter a j) y‖)
end
end Bounty.Regular82.Pairing
end SourcePairBase
section SourcePairMoment
namespace Bounty.Regular82.Pairing
open Finset Ent Real
open scoped Classical
noncomputable section
variable {X F G : Type} [Fintype X]
variable [AddCommGroup F] [AddCommGroup G] [Fintype F] [Fintype G]
variable {K : F → G → ℂ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iter_real (p : G → ℝ) (j : ℕ) :
    iter (fun y => (p y : ℂ)) j = fun y => (dyad p j y : ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext y
    simp only [iter, dyad, ih, double, conv, Complex.ofReal_sum, Complex.ofReal_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourier_iter (h : Bichar K) (a : F → ℂ) (j : ℕ) (y : G) :
    fourier K (iter a j) y = fourier K a y ^ (2 ^ j) := by
  induction j with
  | zero => simp [iter]
  | succ j ih => rw [iter, fourier_double h, ih, pow_succ (2 : ℕ) j, pow_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourier_moment (h : Bichar K) (hs : Separates K) (p : G → ℝ) (j : ℕ) :
    ∑ x, ‖∑ y, (p y : ℂ) * K x y‖ ^ (2 ^ (j + 1)) =
      (Fintype.card F : ℝ) * energy (dyad p j) := by
  have he := parseval h hs (iter (fun y => (p y : ℂ)) j)
  simp_rw [fourier_iter h.transpose, norm_pow, iter_real] at he
  simpa only [pow_succ (2 : ℕ) j, pow_mul, fourier, trans, energy, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pos_energy {p : X → ℝ} (hp : Prob p) : 0 < energy p := by
  obtain ⟨x, hx⟩ : ∃ x, 0 < p x := by
    by_contra! hn
    have he := sum_nonpos (s := univ) (fun x _ => hn x)
    rw [hp.2] at he
    norm_num at he
  exact (sq_pos_of_pos hx).trans_le
    (single_le_sum (f := fun y => p y ^ 2) (fun y _ => sq_nonneg _) (mem_univ x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_fourier_moment (h : Bichar K) (hs : Separates K)
    {p : G → ℝ} (hp : Prob p) (j : ℕ) :
    log (∑ x, ‖∑ y, (p y : ℂ) * K x y‖ ^ (2 ^ (j + 1))) =
      log (Nat.card F) - (-log (energy (dyad p j))) := by
  rw [fourier_moment h hs, log_mul (by positivity) (pos_energy (prob_dyad hp j)).ne',
    Nat.card_eq_fintype_card, sub_neg_eq_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_sign_moment {s : F → G → ℝ} (h : Bichar (fun x y => (s x y : ℂ)))
    (hs : Separates (fun x y => (s x y : ℂ))) {p : G → ℝ} (hp : Prob p) (j : ℕ) :
    log (∑ x, |∑ y, p y * s x y| ^ (2 ^ (j + 1))) =
      log (Nat.card F) - (-log (energy (dyad p j))) := by
  simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs] using log_fourier_moment h hs hp j
end
end Bounty.Regular82.Pairing
end SourcePairMoment
section SourceEntMoment
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {F : Type} [AddCommGroup F] [Fintype F]
variable {p q : F → ℝ} {K : ℝ}
omit [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_bound {a b : X → ℝ} (h : ∀ x, a x ≤ K*b x) (f : X → Y) (y : Y) :
    push a f y ≤ K * push b f y := by
  unfold push
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  split_ifs
  · exact h x
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyad_bound (hp : Prob p) (hq : Prob q) (hK : 0 ≤ K) (h : ∀ x, q x ≤ K*p x)
    (j : ℕ) (x : F) : dyad q j x ≤ K^(2^j : ℕ)*dyad p j x := by
  induction j generalizing x with
  | zero => simpa [dyad] using h x
  | succ j ih =>
    rw [dyad,dyad,conv,conv,pow_succ (2:ℕ) j,Nat.mul_two,pow_add,mul_sum]
    apply sum_le_sum
    intro y _
    have he := mul_le_mul (ih y) (ih (x-y)) ((prob_dyad hq j).1 _)
      (mul_nonneg (by positivity) ((prob_dyad hp j).1 _))
    exact he.trans_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem energy_bound (hp : Prob p) (hq : Prob q) (hK : 0 ≤ K)
    (h : ∀ x, q x ≤ K*p x) (j : ℕ) :
    energy (dyad q j) ≤ K^(2^(j+1) : ℕ)*energy (dyad p j) := by
  unfold energy
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  have he := pow_le_pow_left₀ ((prob_dyad hq j).1 x) (dyad_bound hp hq hK h j x) 2
  rwa [mul_pow, ← pow_mul, ← pow_succ] at he
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {m : ℕ} {C l : ℝ} {s : G → F → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem moment_bound (hg : GGMT m C) (hC : 1 ≤ C) (hm : ∀ x : F, m • x = 0)
    (hp : Prob p) (hq : Prob q) (hc : Cap p l) (hl : 0 < l) (hl' : l ≤ 1)
    (hK : 0 < K) (h : ∀ x, q x ≤ K*p x)
    (hb : Pairing.Bichar (fun x y => (s x y : ℂ)))
    (hs : Pairing.Separates (fun x y => (s x y : ℂ))) (he : Nat.card G = Nat.card F) (j : ℕ) :
    log (∑ x, |∑ y, q y * s x y| ^ (2 ^ (j + 1))) ≤
      2*log (Nat.card F)*exp (-(1/(100*C))*l*j) + (2:ℝ)^(j+1)*log K := by
  rw [Pairing.log_sign_moment hb hs hq j,he]
  have h1 := log_le_log (energy_pos (prob_dyad hq j)) (energy_bound hp hq hK.le h j)
  rw [log_mul (pow_pos hK _).ne' (energy_pos (prob_dyad hp j)).ne',log_pow,
    Nat.cast_pow, Nat.cast_ofNat] at h1
  linarith [cap_decay hg hC hm hp hc hl hl' j]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem moment_labels (hg : GGMT m C) (hC : 1 ≤ C) (hm : ∀ x : F, m • x = 0)
    {a b : X → ℝ} (ha : Prob a) (hb : Prob b) (f : X → F)
    (hc : Cap (push a f) l) (hl : 0 < l) (hl' : l ≤ 1)
    (hK : 0 < K) (h : ∀ x, b x ≤ K*a x)
    (hχ : Pairing.Bichar (fun x y => (s x y : ℂ)))
    (hs : Pairing.Separates (fun x y => (s x y : ℂ))) (he : Nat.card G = Nat.card F) (j : ℕ) :
    ∑ z, |∑ x, b x * s z (f x)| ^ (2 ^ (j + 1)) ≤
      exp (2*log (Nat.card F)*exp (-(1/(100*C))*l*j) + (2:ℝ)^(j+1)*log K) := by
  have heq (z : G) : ∑ x, b x * s z (f x) = ∑ y, push b f y * s z y := av_push b f (s z)
  simp_rw [heq]
  have h1 := moment_bound hg hC hm (prob_push ha f) (prob_push hb f)
    hc hl hl' hK (push_bound h f) hχ hs he j
  exact le_exp_of_log_le h1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_depth {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) (hC : 1 ≤ C) (hl : 0 < l) :
    ∃ j : ℕ, 2*D*exp (-(1/(100*C))*l*j) ≤ ε/2 := by
  have hC' : 0 < C := by linarith
  have hc : 0 < (1/(100*C))*l := by positivity
  obtain ⟨j,hj⟩ := exists_nat_gt ((-log (ε / 2 / (2*D))) / ((1/(100*C))*l))
  refine ⟨j,?_⟩
  rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < 2*D)]
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp]
  have h := (div_lt_iff₀ hc).mp hj
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cb_moment (hg : GGMT m C) (hC : 1 ≤ C) (hl : 0 < l) (hl' : l ≤ 1)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∃ g : ℕ, 0 < g ∧ Even g ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ (L : ℝ), 0 ≤ L → ∀ (F G X : Type) [AddCommGroup F] [AddCommGroup G]
      [Fintype F] [Fintype G] [Fintype X], (∀ x : F, m • x = 0) →
      log (Nat.card F) ≤ D*L → Nat.card G = Nat.card F →
      ∀ (s : G → F → ℝ), Pairing.Bichar (fun x y => (s x y : ℂ)) →
      Pairing.Separates (fun x y => (s x y : ℂ)) →
      ∀ (f : X → F) (a b : X → ℝ), Prob a → Prob b → Cap (push a f) l →
      (∀ x, b x ≤ exp (δ*L) * a x) → ∑ z, |∑ x, b x * s z (f x)| ^ g ≤ exp (ε*L) := by
  obtain ⟨j,hj⟩ := choose_depth hD hε hC hl
  let δ := ε / 2 / (2:ℝ)^(j+1)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨2^(j+1),by positivity,?_,δ,hδ,?_⟩
  · exact Even.pow_of_ne_zero even_two (Nat.succ_ne_zero _)
  intro L hL F G X _ _ _ _ _ hm hR he s hχ hs f a b ha hb hc h
  refine (moment_labels hg hC hm ha hb f hc hl hl' (exp_pos (δ*L)) h hχ hs he j).trans ?_
  rw [exp_le_exp,log_exp]
  have h1 := mul_le_mul_of_nonneg_right hR (exp_pos (-(1/(100*C))*l*j)).le
  have h2 := mul_le_mul_of_nonneg_right hj hL
  have h3 : (2:ℝ)^(j+1)*(δ*L) = ε/2 * L := by
    unfold δ
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  linarith only [h1,h2,h3]
end
end Bounty.Regular82.Ent
end SourceEntMoment
section SourceEntOrthogonal
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {F : Type} [AddCommGroup F] [Fintype F]
omit [Fintype F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binary_value (hm : ∀ x : F, (2:ℕ) • x = 0) (z : AddChar F ℂ) (x : F) :
    z x = 1 ∨ z x = -1 := by
  rw [← sq_eq_one_iff, pow_two, ← z.map_add_eq_mul, ← two_nsmul, hm x, z.map_zero_eq_one]
omit [Fintype F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binary_real (hm : ∀ x : F, (2:ℕ) • x = 0) (z : AddChar F ℂ) (x : F) :
    ((z x).re : ℂ) = z x := by
  rcases binary_value hm z x with h|h <;> simp [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binary_bichar (hm : ∀ x : F, (2:ℕ) • x = 0) :
    Pairing.Bichar (fun (z : AddChar F ℂ) x => ((z x).re : ℂ)) := by
  simp_rw [binary_real hm]
  exact ⟨fun z x => z.norm_apply x, AddChar.add_apply, AddChar.map_add_eq_mul⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binary_separates (hm : ∀ x : F, (2:ℕ) • x = 0) :
    Pairing.Separates (fun (z : AddChar F ℂ) x => ((z x).re : ℂ)) := by
  intro x h
  by_contra hx
  obtain ⟨z,hz⟩ := AddChar.exists_apply_ne_zero.mpr hx
  exact hz ((binary_real hm z x).symm.trans (h z))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binary_card (F : Type) [AddCommGroup F] [Fintype F] :
    Nat.card (AddChar F ℂ) = Nat.card F := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,AddChar.card_eq]
omit [Fintype F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sign_is_char {s : F → ℝ} (hu : ∀ x, s x = 1 ∨ s x = -1)
    (ha : ∀ x y, s (x+y) = s x*s y) :
    ∃ z : AddChar F ℂ, ∀ x, (z x).re = s x := by
  have h0 : s 0 = 1 := by
    have h := ha 0 0
    rw [zero_add] at h
    rcases hu 0 with h'|h'
    · exact h'
    · rw [h'] at h
      norm_num at h
  let z : AddChar F ℂ := ⟨fun x => (s x : ℂ), by simp [h0], fun x y => by simp [ha]⟩
  exact ⟨z,fun x => Complex.ofReal_re _⟩
omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_restrict {s t : Finset X} (hs : s.Nonempty) (ht : t.Nonempty)
    (hst : t ⊆ s) {K : ℝ} (hk : 0 ≤ K) (h : (s.card : ℝ) ≤ K*t.card) (x : X) :
    Trace.uniform t x ≤ K*Trace.uniform s x := by
  have h1 : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h2 : (0:ℝ) < t.card := by exact_mod_cast ht.card_pos
  by_cases hx : x ∈ t
  · simp only [Trace.uniform, ite_eq_left hx, ite_eq_left (hst hx)]
    field_simp
    rw [mul_comm]
    exact h
  · rw [Trace.uniform,ite_eq_right hx]
    apply mul_nonneg hk
    unfold Trace.uniform
    split <;> positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def χ (z : AddChar F ℂ) (x : F) : ℝ := (z x).re
omit [Fintype F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem χ_sign (hm : ∀ x : F, (2:ℕ) • x = 0) (z : AddChar F ℂ) (x : F) :
    χ z x = 1 ∨ χ z x = -1 := by
  rcases binary_value hm z x with h|h <;> simp [χ,h]
omit [Fintype F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem χ_abs (hm : ∀ x : F, (2:ℕ) • x = 0) (z : AddChar F ℂ) (x : F) :
    |χ z x| = 1 := by
  rcases χ_sign hm z x with h|h <;> simp [h]
omit [Fintype F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem χ_add_left (hm : ∀ x : F, (2:ℕ) • x = 0) (z w : AddChar F ℂ) (x : F) :
    χ (z+w) x = χ z x * χ w x := by
  apply Complex.ofReal_inj.mp
  unfold χ
  rw [Complex.ofReal_mul, binary_real hm, binary_real hm, binary_real hm, AddChar.add_apply]
omit [Fintype F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem χ_add_right (hm : ∀ x : F, (2:ℕ) • x = 0) (z : AddChar F ℂ) (x y : F) :
    χ z (x+y) = χ z x * χ z y := by
  apply Complex.ofReal_inj.mp
  unfold χ
  rw [Complex.ofReal_mul, binary_real hm, binary_real hm, binary_real hm, AddChar.map_add_eq_mul]
omit [Fintype F] [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem χ_sum (hm : ∀ x : F, (2:ℕ) • x = 0) (z : AddChar F ℂ) (a : Finset X)
    (f : X → F) : χ z (∑ x ∈ a, f x) = ∏ x ∈ a, χ z (f x) := by
  induction a using Finset.induction_on with
  | empty => simp [χ]
  | @insert x a hx ih => rw [sum_insert hx, prod_insert hx, χ_add_right hm, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binaryOrthogonal [DecidableEq F] (hm : ∀ x : F, (2:ℕ) • x = 0) (s y : F) :
    ∑ z : AddChar F ℂ, χ z s * χ z y =
      if y = s then (Fintype.card (AddChar F ℂ) : ℝ) else 0 := by
  have h : s + y = 0 ↔ y = s := by
    have h0 : s + s = 0 := by rw [← two_nsmul,hm s]
    exact ⟨fun hy => add_left_cancel (hy.trans h0.symm), fun he => by rw [he,h0]⟩
  simp_rw [← χ_add_right hm]
  apply Complex.ofReal_inj.mp
  simp only [χ,Complex.ofReal_sum,binary_real hm,AddChar.sum_apply_eq_ite,h,
    apply_ite Complex.ofReal,Complex.ofReal_natCast,Complex.ofReal_zero,AddChar.card_eq]
end
end Bounty.Regular82.Ent
end SourceEntOrthogonal
section SourceSpectrumShort
namespace Bounty.Regular82.Spectrum
open Finset
open scoped Classical
noncomputable section
variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [AddCommGroup Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_product (a : I → Z → ℝ) (i j : I) (hij : j ≠ i) (r : Z)
    {τ M : ℝ} (hτ : 0 ≤ τ) (hunit : ∀ l z, |a l z| ≤ 1)
    (hbin : ∀ z : Z, z + z = 0)
    (hshort : ∀ z ∈ large a τ, ∀ w ∈ large a τ, z + w ≠ r)
    (s : Finset I) (hi : i ∉ s) (hj : j ∉ s) (hs : 0 < s.card)
    (hm : ∀ l ∈ s, ∑ z, |a l z| ^ s.card ≤ M) :
    (∑ z, |a i (z + r)| * ∏ l ∈ univ.erase i, |a l z|) ≤ τ * M := by
  calc
    _ ≤ ∑ z, τ * ∏ l ∈ s, |a l z| := by
      refine sum_le_sum fun z _ => ?_
      have hsub : insert j s ⊆ univ.erase i := by
        simp only [subset_iff, mem_insert, mem_erase, mem_univ, and_true]
        rintro l (rfl | hl)
        · exact hij
        · exact fun e => hi (e ▸ hl)
      have hprod := prod_le_prod_of_subset_of_le_one₀ (f := fun l => |a l z|) hsub
        (fun _ _ => abs_nonneg _) (fun l _ _ => hunit l z)
      rw [prod_insert hj] at hprod
      refine (mul_le_mul_of_nonneg_left hprod (abs_nonneg (a i (z + r)))).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => abs_nonneg _)
      by_cases h : |a j z| ≤ τ
      · exact (mul_le_of_le_one_left (abs_nonneg _) (hunit _ _)).trans h
      refine (mul_le_of_le_one_right (abs_nonneg _) (hunit _ _)).trans ?_
      by_contra! hh
      exact hshort z ((mem_large _ _ _).mpr ⟨j, lt_of_not_ge h⟩)
        (z + r) ((mem_large _ _ _).mpr ⟨i, hh⟩) (by rw [← add_assoc, hbin z, zero_add])
    _ ≤ τ * M := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (holder a s hs hm) hτ
variable {Y F : Type*} [Fintype Y] [AddCommMonoid F]
omit [AddCommGroup Z] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem walsh_sum (χ : Z → F → ℝ) (p : Y → F) (s : F)
    (horth : ∀ x, (∑ z, χ z s * χ z x) = if x = s then (Fintype.card Z : ℝ) else 0)
    (hmul : ∀ z (x : I → F), χ z (∑ i, x i) = ∏ i, χ z (x i))
    (w : I → Y → ℝ) :
    (Fintype.card Z : ℝ) * (∑ y : I → Y, if ∑ i, p (y i) = s then ∏ i, w i (y i) else 0)
      = ∑ z, χ z s * ∏ i, ∑ y, w i y * χ z (p y) := by
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset Z))]
  refine sum_congr rfl fun y _ => ?_
  calc
    _ = (∑ z, χ z s * χ z (∑ i, p (y i))) * ∏ i, w i (y i) := by
      rw [horth]
      split <;> simp
    _ = _ := by
      rw [sum_mul]
      refine sum_congr rfl fun z _ => ?_
      rw [hmul z (fun i => p (y i)), prod_mul_distrib]
      ring
omit [Fintype Z] [AddCommMonoid F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_field (χ : Z → F → ℝ) (p : Y → F)
    (hadd : ∀ z r x, χ (z + r) x = χ z x * χ r x)
    (w : I → Y → ℝ) (r z : Z) (i : I) :
    (∏ l, ∑ y, (w l y * (if l = i then χ r (p y) else 1)) * χ z (p y)) =
      (∑ y, w i y * χ (z + r) (p y)) *
        ∏ l ∈ univ.erase i, ∑ y, w l y * χ z (p y) := by
  rw [← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · refine sum_congr rfl fun y _ => ?_
    rw [ite_eq_left rfl, hadd]
    ring
  · refine prod_congr rfl fun l hl => ?_
    simp [(mem_erase.mp hl).1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_mass (χ : Z → F → ℝ) (p : Y → F) (s : F)
    (horth : ∀ x, (∑ z, χ z s * χ z x) = if x = s then (Fintype.card Z : ℝ) else 0)
    (hmul : ∀ z (x : I → F), χ z (∑ i, x i) = ∏ i, χ z (x i))
    (hadd : ∀ z r x, χ (z + r) x = χ z x * χ r x)
    (hsign : ∀ z x, |χ z x| = 1)
    (w : I → Y → ℝ) (hw : ∀ i y, 0 ≤ w i y) (hw' : ∀ i, ∑ y, w i y = 1)
    (i j : I) (hij : j ≠ i) (r : Z)
    {τ M : ℝ} (hτ : 0 ≤ τ) (hbin : ∀ z : Z, z + z = 0)
    (a : I → Z → ℝ) (ha : ∀ i z, a i z = ∑ y, w i y * χ z (p y))
    (hshort : ∀ z ∈ large a τ, ∀ v ∈ large a τ, z + v ≠ r)
    (t : Finset I) (hi : i ∉ t) (hj : j ∉ t) (ht : 0 < t.card)
    (hm : ∀ l ∈ t, ∑ z, |a l z| ^ t.card ≤ M) :
    (Fintype.card Z : ℝ) * |∑ y : I → Y, if ∑ l, p (y l) = s then
      (∏ l, w l (y l)) * χ r (p (y i)) else 0| ≤ τ * M := by
  have hu : ∀ l z, |a l z| ≤ 1 := by
    intro l z
    rw [ha]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul, hsign, mul_one, abs_of_nonneg (hw _ _)]
    exact (hw' l).le
  let v : I → Y → ℝ := fun l y => w l y * (if l = i then χ r (p y) else 1)
  have hv : ∀ y : I → Y, ∏ l, v l (y l) = (∏ l, w l (y l)) * χ r (p (y i)) := by
    intro y
    simp only [v, prod_mul_distrib]
    simp
  simp_rw [← hv]
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card Z)), ← abs_mul,
    walsh_sum χ p s horth hmul v]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (short_product a i j hij r hτ hu hbin hshort t hi hj ht hm))
  refine sum_le_sum fun z _ => ?_
  dsimp [v]
  rw [shift_field χ p hadd w r z i, abs_mul, hsign, one_mul, abs_mul, ← Finset.abs_prod]
  simp only [ha, le_refl]
end
end Bounty.Regular82.Spectrum
end SourceSpectrumShort
section SourceSpectrumCondition
namespace Bounty.Regular82.Spectrum
open Finset
open scoped Classical
noncomputable section
variable {I Y F Z J : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [AddCommMonoid F]
  [Fintype Z] [AddCommGroup Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem precondition (χ : Z → F → ℝ) (p : Y → F) (s : F)
    (horth : ∀ x, (∑ z, χ z s * χ z x) = if x = s then (Fintype.card Z : ℝ) else 0)
    (hmul : ∀ z (x : I → F), χ z (∑ i, x i) = ∏ i, χ z (x i))
    (hadd : ∀ z r x, χ (z + r) x = χ z x * χ r x)
    (hsign : ∀ z x, |χ z x| = 1)
    (w : I → Y → ℝ) (hw : ∀ i y, 0 ≤ w i y) (hw' : ∀ i, ∑ y, w i y = 1)
    (hatom : 0 < Fourier.mass (joint w) (fun y : I → Y => ∑ i, p (y i)) s)
    (i : I) (r : Z) {τ M : ℝ} (hτ : 0 ≤ τ) (hbin : ∀ z : Z, z + z = 0)
    (a : I → Z → ℝ) (ha : ∀ i z, a i z = ∑ y, w i y * χ z (p y))
    (hshort : ∀ z ∈ large a τ, ∀ v ∈ large a τ, z + v ≠ r)
    (g : ℕ) (hg : 0 < g) (ht : g + 2 ≤ Fintype.card I)
    (hm : ∀ l, ∑ z, |a l z| ^ g ≤ M)
    (f : Y → ℝ) (b : ℝ) (hb : |b| = 1) (hf : ∀ y, f y = b * χ r (p y)) :
    |Fourier.cond (joint w) (fun y : I → Y => ∑ l, p (y l)) s (fun y => f (y i))| ≤
      τ * M / (Fintype.card Z * Fourier.mass (joint w) (fun y : I → Y => ∑ l, p (y l)) s) := by
  have hc : (univ.erase i).card = Fintype.card I - 1 := by simp
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (univ.erase i).card by omega)
  have hc' := card_erase_of_mem hj
  obtain ⟨t,ht',he⟩ := exists_subset_card_eq
    (show g ≤ ((univ.erase i).erase j).card by omega)
  have hi : i ∉ t := fun hi => (mem_erase.mp ((erase_subset _ _) (ht' hi))).1 rfl
  have hj' : j ∉ t := fun h => (mem_erase.mp (ht' h)).1 rfl
  have h := short_mass χ p s horth hmul hadd hsign w hw hw' i j (mem_erase.mp hj).1
    r hτ hbin a ha hshort t hi hj' (by omega) (M := M) (by rw [he]; exact fun l _ => hm l)
  let S : (I → Y) → F := fun y => ∑ l, p (y l)
  have hs : Fourier.slice (joint w) S s (fun y => f (y i)) =
      b * Fourier.slice (joint w) S s (fun y => χ r (p (y i))) := by
    unfold Fourier.slice
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    split
    · simp only [hf]
      ring
    · simp
  change |Fourier.cond (joint w) S s (fun y => f (y i))| ≤ _
  rw [Fourier.cond, abs_div, hs, abs_mul, hb, one_mul, abs_of_pos hatom]
  change _ ≤ τ * M / ((Fintype.card Z : ℝ) * Fourier.mass (joint w) S s)
  rw [← div_div]
  exact div_le_div_of_nonneg_right
    ((le_div_iff₀' (by positivity : 0 < (Fintype.card Z : ℝ))).mpr h) hatom.le
end
end Bounty.Regular82.Spectrum
end SourceSpectrumCondition
section SourceSpectrumSigns
namespace Bounty.Regular82.Spectrum
open Finset
open scoped Classical
noncomputable section
variable {I Y F Z J : Type} [Fintype I] [DecidableEq I] [Fintype Y] [AddCommMonoid F]
  [Fintype Z] [AddCommGroup Z] [DecidableEq J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prior_signs (χ : Z → F → ℝ) (p : Y → F) (s : F)
    (horth : ∀ x, (∑ z, χ z s * χ z x) = if x = s then (Fintype.card Z : ℝ) else 0)
    (hmul : ∀ z (x : I → F), χ z (∑ i, x i) = ∏ i, χ z (x i))
    (hadd : ∀ z r x, χ (z + r) x = χ z x * χ r x)
    (hsign : ∀ z x, |χ z x| = 1)
    (w : I → Y → ℝ) (hw : ∀ i y, 0 ≤ w i y) (hw' : ∀ i, ∑ y, w i y = 1)
    (hatom : 0 < Fourier.mass (joint w) (fun y : I → Y => ∑ i, p (y i)) s)
    {τ M : ℝ} (hτ : 0 ≤ τ) (hbin : ∀ z : Z, z + z = 0)
    (a : I → Z → ℝ) (ha : ∀ i z, a i z = ∑ y, w i y * χ z (p y))
    (g : ℕ) (hg : 0 < g) (ht : g + 2 ≤ Fintype.card I)
    (hm : ∀ l, ∑ z, |a l z| ^ g ≤ M)
    (r : ℕ) (hr : 1 ≤ r) (v : Finset J → Z) (D : Finset (Finset J))
    (hrel : ∀ U : Finset J, U.card ≤ 2 * r → ∀ z ∈ large a τ, ∀ w ∈ large a τ,
      v U = z + w → U ∈ D)
    (hgap : ∀ A ∈ D, A ≠ ∅ → 3 ≤ A.card)
    (ε : J → Y → ℝ) (hv : ∀ A : Finset J, ∃ b : ℝ, |b| = 1 ∧
      ∀ y, ∏ j ∈ A, ε j y = b * χ (v A) (p y))
    (B : (I → Y) → I → J → ℝ) (hb : ∀ y i j, Moment.signOf (B y i j) = -ε j (y i)) :
    Moment.Signs (Moment.priorLaw (joint w) (fun y : I → Y => ∑ i, p (y i)) s
      (joint_nonneg w hw) hatom) B
      (τ * M / (Fintype.card Z * Fourier.mass (joint w) (fun y : I → Y => ∑ l, p (y l)) s)) := by
  let S : (I → Y) → F := fun y => ∑ i, p (y i)
  let μ := Moment.priorLaw (joint w) S s (joint_nonneg w hw) hatom
  have he (i : I) (A : Finset J) (hn : A ≠ ∅) (hc : A.card ≤ 2) :
      |μ.mean (fun y => ∏ j ∈ A, ε j (y i))| ≤
        τ * M / (Fintype.card Z * Fourier.mass (joint w) S s) := by
    have hx : ∀ z ∈ large a τ, ∀ v' ∈ large a τ, z + v' ≠ v A := by
      intro z hz v' hv' heq
      have hh := hgap A (hrel A (by omega) z hz v' hv' heq.symm) hn
      omega
    obtain ⟨b, hb', he'⟩ := hv A
    have h := precondition χ p s horth hmul hadd hsign w hw hw' hatom i (v A)
      hτ hbin a ha hx g hg ht hm (fun y => ∏ j ∈ A, ε j y) b hb' he'
    rw [Fourier.cond_prior] at h
    exact h
  constructor
  · intro i j
    have h := he i {j} (by simp) (by simp)
    simp only [prod_singleton] at h
    simp only [hb]
    change |μ.mean (fun y => -ε j (y i))| ≤ _
    have heq : μ.mean (fun y => -ε j (y i)) = -μ.mean (fun y => ε j (y i)) := by
      simp [Selection.Law.mean]
    rw [heq, abs_neg]
    exact h
  · intro i j l hjl
    have h := he i {j,l} (by simp) (by simp [hjl])
    simpa only [hb, neg_mul_neg, prod_insert (show j ∉ ({l} : Finset J) by simp [hjl]),
      prod_singleton] using h
end
end Bounty.Regular82.Spectrum
end SourceSpectrumSigns
section SourceEntPrior
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {F I J Y : Type} [AddCommGroup F] [Fintype F] [Fintype Y]
variable [Fintype I] [DecidableEq I] [DecidableEq J]
omit [Fintype F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dual_binary (hm : ∀ x : F, (2:ℕ) • x = 0) (z : AddChar F ℂ) : z+z = 0 := by
  ext1 x
  rw [AddChar.add_apply, ← z.map_add_eq_mul, ← two_nsmul, hm x, z.map_zero_eq_one]
  rfl
omit [Fintype F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem χ_sum_left (hm : ∀ x : F, (2:ℕ) • x = 0) (r : J → AddChar F ℂ) (x : F)
    (a : Finset J) : χ (∑ j ∈ a, r j) x = ∏ j ∈ a, χ (r j) x := by
  induction a using Finset.induction_on with
  | empty => simp [χ]
  | @insert j a hj ih => rw [sum_insert hj, prod_insert hj, χ_add_left hm, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def momentCost (C l R K : ℝ) (d : ℕ) :=
  exp (2*R*exp (-(1/(100*C))*l*d) + (2:ℝ)^(d+1)*log K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rowMoment (p : Y → F) (w : I → Y → ℝ) (i : I) (z : AddChar F ℂ) :=
  ∑ y, w i y * χ z (p y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prior_signs {C l K : ℝ} (hg : GGMT 2 C) (hC : 1 ≤ C)
    (hm : ∀ x : F, (2:ℕ) • x = 0) (p : Y → F) (s : F)
    {baseLaw : Y → ℝ} (hbaseLaw : Prob baseLaw) (hc : Cap (push baseLaw p) l) (hl : 0 < l) (hl' : l ≤ 1)
    (w : I → Y → ℝ) (hw : ∀ i, Prob (w i)) (hK : 0 < K) (hk : ∀ i y, w i y ≤ K*baseLaw y)
    (hatom : 0 < Fourier.mass (Spectrum.joint w) (fun y : I → Y => ∑ i, p (y i)) s)
    {τ : ℝ} (hτ : 0 ≤ τ) (d : ℕ) (ht : 2^(d+1)+2 ≤ Fintype.card I)
    (r : J → AddChar F ℂ) (D : Finset (Finset J))
    (hrel : ∀ U : Finset J, U.card ≤ 2 → ∀ z ∈ Spectrum.large (rowMoment p w) τ,
      ∀ v ∈ Spectrum.large (rowMoment p w) τ, ∑ j ∈ U, r j = z+v → U ∈ D)
    (hgap : ∀ A ∈ D, A ≠ ∅ → 3 ≤ A.card)
    (b : J → ℝ) (hb : ∀ j, |b j| = 1)
    (B : (I → Y) → I → J → ℝ)
    (he : ∀ y i j, Moment.signOf (B y i j) = -(b j * χ (r j) (p (y i)))) :
    Moment.Signs (Moment.priorLaw (Spectrum.joint w) (fun y : I → Y => ∑ i, p (y i)) s
      (Spectrum.joint_nonneg w (fun i => (hw i).1)) hatom) B
      (τ * momentCost C l (log (Nat.card F)) K d /
        (Fintype.card (AddChar F ℂ) * Fourier.mass (Spectrum.joint w)
          (fun y : I → Y => ∑ i, p (y i)) s)) := by
  have hmo (i : I) : ∑ z, |rowMoment p w i z| ^ (2^(d+1)) ≤
      momentCost C l (log (Nat.card F)) K d :=
    moment_labels (s := χ) hg hC hm hbaseLaw (hw i) p hc hl hl' hK (hk i)
      (binary_bichar hm) (binary_separates hm) (binary_card F) d
  have hprod (A : Finset J) : ∃ c : ℝ, |c| = 1 ∧
      ∀ y, ∏ j ∈ A, (b j * χ (r j) (p y)) = c * χ (∑ j ∈ A, r j) (p y) := by
    refine ⟨∏ j ∈ A, b j,by simp [abs_prod,hb],?_⟩
    intro y
    rw [prod_mul_distrib, χ_sum_left hm]
  exact Spectrum.prior_signs χ p s (binaryOrthogonal hm s) (fun z x => χ_sum hm z univ x)
    (χ_add_left hm) (χ_abs hm) w (fun i => (hw i).1) (fun i => (hw i).2) hatom hτ
    (dual_binary hm) (rowMoment p w) (fun _ _ => rfl) (2^(d+1)) (by positivity) ht hmo
    1 le_rfl (fun A => ∑ j ∈ A, r j) D hrel hgap (fun j y => b j * χ (r j) (p y))
    hprod B he
end
end Bounty.Regular82.Ent
end SourceEntPrior
section SourceCBSBase
namespace Bounty.Regular82.CBS
open Filter Real Scale
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cutoff (A L : ℝ) : ℕ := ⌊A * L / (10 * log (A * L) ^ 325)⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_power (p : ℕ) (X : ℝ) :
    ∀ᶠ L : ℝ in atTop, X * (log L) ^ p ≤ L := by
  filter_upwards [(raw_tendsto p).eventually (eventually_ge_atTop X),
    tendsto_log_atTop.eventually (eventually_gt_atTop (0:ℝ))] with L h he
  exact (le_div_iff₀ (by positivity : 0 < log L ^ p)).mp h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cutoff_large {A : ℝ} (hA : 1 ≤ A) (p : ℕ) (X : ℝ) :
    ∀ᶠ L : ℝ in atTop, X * (log L) ^ p ≤ cutoff A L := by
  let Y := max X 1
  have hY : 1 ≤ Y := le_max_right _ _
  have ha : 0 < A := zero_lt_one.trans_le hA
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually (log_power (p+325) (20 * Y)),
    eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with L h hL he
  change 20 * Y * log (A * L) ^ (p+325) ≤ A * L at h
  have he' := Real.log_le_log hL (le_mul_of_one_le_left hL.le hA)
  have hp : 0 < log (A * L) := zero_lt_one.trans_le (he.trans he')
  have hz : X * log L ^ p ≤ Y * log (A * L) ^ p :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (zero_le_one.trans he) he' _)
      (pow_nonneg (zero_le_one.trans he) _) (zero_le_one.trans hY)
  have h1 := one_le_mul_of_one_le_of_one_le hY (one_le_pow₀ (n := p) (he.trans he'))
  have h2 : 2 * (Y * log (A * L) ^ p) ≤ A * L / (10 * log (A * L) ^ 325) := by
    rw [le_div_iff₀ (by positivity)]
    rw [pow_add] at h
    linarith only [h]
  have h3 : A * L / (10 * log (A * L) ^ 325) < (cutoff A L : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  linarith only [hz,h1,h2,h3]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem senders_large (p : ℕ) (X : ℝ) :
    ∀ᶠ L : ℝ in atTop, X * (log L) ^ p + 3 ≤ senders L := by
  filter_upwards [log_power (p+24) (X+3),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with L h he
  have hp : 0 < log L := zero_lt_one.trans_le he
  refine le_trans ?_ (senders_low L)
  rw [raw,le_div_iff₀ (by positivity)]
  rw [pow_add] at h
  have h1 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := p) he) (pow_nonneg hp.le 24)
  linarith only [h,h1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem senders_upper :
    ∀ᶠ L : ℝ in atTop, (senders L : ℝ) ≤ L := by
  filter_upwards [(raw_tendsto 24).eventually (eventually_ge_atTop (2:ℝ)),
    tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ)), eventually_gt_atTop (0:ℝ)]
    with L h he hL
  refine (senders_high h).trans ?_
  rw [raw, ← mul_div_assoc]
  have hp : 2 ≤ log L ^ 24 := he.trans (le_self_pow₀ (by linarith only [he]) (by decide))
  rw [div_le_iff₀ (by linarith only [hp])]
  nlinarith only [hp,hL]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_count {A : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ L : ℝ in atTop, 2 * A * L ≤ L ^ 2 := by
  filter_upwards [eventually_ge_atTop (2 * A)] with L hL
  nlinarith only [hL,hA]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_log_small {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, (senders L : ℝ) * (C * log L) ≤ ε * L := by
  filter_upwards [(raw_tendsto 24).eventually (eventually_ge_atTop (2:ℝ)),
    tendsto_log_atTop.eventually (eventually_ge_atTop (max (2*C/ε) 1)), eventually_gt_atTop (0:ℝ)]
    with L h he hL
  have hp : 1 ≤ log L := (le_max_right _ _).trans he
  have h1 : 0 < log L := zero_lt_one.trans_le hp
  have h2 : 2*C/ε ≤ log L ^ 23 :=
    (le_max_left _ _).trans (he.trans (le_self_pow₀ hp (by decide)))
  have h3 := (div_le_iff₀ hε).mp h2
  calc
    _ ≤ 2 * raw L 24 * (C * log L) := mul_le_mul_of_nonneg_right (senders_high h) (by positivity)
    _ = L / log L ^ 23 * (2*C) := by unfold raw; field_simp
    _ ≤ L / log L ^ 23 * (log L ^ 23 * ε) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = ε * L := by field_simp
end
end Bounty.Regular82.CBS
end SourceCBSBase
section SourceCBSDecay
namespace Bounty.Regular82.CBS
open Filter Real Scale
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_small {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    exp x ≤ 1 + 2 * x := by
  have h : 1 - x ≤ exp (-x) := by linarith only [Real.add_one_le_exp (-x)]
  apply le_of_mul_le_mul_right _ (show 0 < 1 - x by linarith only [hx'])
  calc
    _ ≤ exp x * exp (-x) := mul_le_mul_of_nonneg_left h (exp_pos x).le
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    _ ≤ _ := by nlinarith only [hx,hx']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pow_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (1 + x) ^ n ≤ exp ((n : ℝ) * x) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp x]) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_poly {L X : ℝ} (hL : 0 < L) {N : ℕ} (h : X ≤ -(N:ℝ) * log L) :
    exp X ≤ 1 / L ^ N := by
  apply (Real.exp_le_exp.mpr h).trans
  rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hL,one_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem geom_poly {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (ha' : a < 1)
    {N n : ℕ} (h : (N:ℝ) / (1 - a) * log L ≤ n) :
    a ^ n ≤ 1 / L ^ N := by
  have h' : (N:ℝ) * log L ≤ (n:ℝ) * (1 - a) := by
    rw [← div_le_iff₀ (sub_pos.mpr ha')]
    rw [div_mul_eq_mul_div] at h
    exact h
  have h1 : a ≤ exp (a - 1) := by linarith only [Real.add_one_le_exp (a-1)]
  refine (pow_le_pow_left₀ ha h1 n).trans ?_
  rw [← exp_nat_mul]
  exact exp_poly hL (by linarith only [h'])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pay_poly {L x y : ℝ} (hL : 0 < L) {m n : ℕ}
    (hx : x ≤ L ^ m) (hy : y ≤ 1 / L ^ (m+n)) (hy' : 0 ≤ y) :
    x * y ≤ 1 / L ^ n := by
  calc
    _ ≤ L ^ m * (1 / L ^ (m+n)) := mul_le_mul hx hy hy' (by positivity)
    _ = _ := by rw [pow_add]; field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_scale {L : ℝ} (hL : 1 ≤ L) (n : ℕ) :
    1 / L ^ (n+1) ≤ 1 / L := by
  have hL' : 0 < L := zero_lt_one.trans_le hL
  exact one_div_le_one_div_of_le hL' (le_self_pow₀ hL (Nat.succ_ne_zero n))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem absorb_const {L c : ℝ} (hL : 0 < L) (hc : c ≤ L) (n : ℕ) :
    c * (1 / L ^ (n+1)) ≤ 1 / L ^ n := by
  calc
    _ ≤ L * (1 / L ^ (n+1)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [pow_succ]; field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_angle {t : ℝ} (ht : 0 < t) {h ε : ℝ} (hh : |h - t/2| ≤ ε) :
    |2 * (h/t) - 1| ≤ 2*ε/t := by
  rw [show 2 * (h/t) - 1 = 2*(h-t/2)/t by field_simp, abs_div, abs_mul,
    abs_of_pos ht, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (by gcongr) ht.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_window {A η : ℝ} (hA : 1 ≤ A) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ h : ℝ, |h - (senders L : ℝ)/2| ≤ 3 * tol A L →
      |2 * (h / (senders L : ℝ)) - 1| ≤ η := by
  have hA' := zero_lt_one.trans_le hA
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually (eventually_gt_atTop (0:ℝ)),
    log_power_large 56 (by decide) (6*A/η)] with L hL he hη' h hh
  have ht : 0 < (senders L : ℝ) := lt_of_lt_of_le (by unfold raw; positivity) (senders_low L)
  refine (tilt_angle ht hh).trans ((div_le_iff₀ ht).mpr ?_)
  calc
    _ ≤ (6*A) * raw L 80 := by linarith only [tol_le hA hL he]
    _ ≤ (log L ^ 56 * η) * raw L 80 :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hη') (by unfold raw; positivity)
    _ = η * raw L 24 := by unfold raw; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (senders_low L) hη.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem moment_window {A : ℝ} (hA : 1 ≤ A) (R : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ h : ℝ, |h - (senders L : ℝ)/2| ≤ 3 * tol A L →
      1/4 ≤ h / (senders L : ℝ) ∧ h / (senders L : ℝ) ≤ 3/4 ∧
      240 * (|2 * (h / (senders L : ℝ)) - 1| + 32 / √(senders L : ℝ)) ≤ exp (-R) := by
  let η := exp (-R) / 480
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [tilt_window hA hη, tilt_window hA (by norm_num : (0:ℝ) < 1/2),
    (tendsto_natCast_atTop_atTop.comp senders_tendsto).eventually
      (eventually_ge_atTop ((32/η)^2))] with L h1 h2 h3 h hh
  obtain ⟨hl, hu⟩ := abs_le.mp (h2 h hh)
  change (32/η)^2 ≤ (senders L : ℝ) at h3
  have ht : 0 < (senders L : ℝ) := lt_of_lt_of_le (by positivity) h3
  have h4 : 32/η ≤ √(senders L : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt ht.le]
    exact h3
  have h5 : 32 / √(senders L : ℝ) ≤ η := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hη).mp h4
  have h6 := h1 h hh
  unfold η at h5 h6
  exact ⟨by linarith only [hl], by linarith only [hu], by linarith only [h5,h6]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem M_pos_uniform {A : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ h l : ℕ, |(h:ℝ) - (senders L : ℝ)/2| ≤ 3 * tol A L →
      0 < l → l ≤ senders L →
      ‖Angle.M (h / (senders L : ℝ)) (senders L) h l‖ ≤ ((97/100:ℝ) ^ 3) ^ l * (1/16) := by
  filter_upwards [moment_window hA (log 16), senders_tendsto.eventually (eventually_ge_atTop 2)]
    with L hs ht h l hh hl hu
  obtain ⟨h1,h2,h3⟩ := hs _ hh
  have ht' : 0 < (senders L : ℝ) := by exact_mod_cast (show 0 < senders L by omega)
  apply (Angle.M_geometric ht h1 h2 (div_mul_cancel₀ _ ht'.ne') hl hu h3).trans
  rw [exp_neg,exp_log (by norm_num : (0:ℝ)<16),one_div]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalizer (N : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      36 * √(senders L : ℝ) * (4/5:ℝ) ^ (senders L-3) ≤ 1 / L ^ N := by
  filter_upwards [senders_large 1 (((2+N:ℕ):ℝ)/(1-4/5)), senders_upper,
    eventually_ge_atTop (36:ℝ), senders_tendsto.eventually (eventually_ge_atTop 3)]
      with L hs ht hL h3
  have hL' : 0 < L := by linarith only [hL]
  have hr : √(senders L : ℝ) ≤ L := by
    apply le_of_sq_le_sq _ hL'.le
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [ht,hL]
  refine pay_poly (m:=2) hL' ?_ ?_ (by positivity)
  · rw [sq]
    exact mul_le_mul hL hr (by positivity) hL'.le
  · apply geom_poly hL' (by norm_num) (by norm_num)
    rw [Nat.cast_sub h3]
    rw [pow_one] at hs
    push_cast
    push_cast at hs
    linarith only [hs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_power {A : ℝ} (hA : 1 ≤ A) (N : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (k : ℕ) (x : ℝ), (k : ℝ) ≤ 2 * A * L → 0 ≤ x →
      x ≤ 36 * √(senders L : ℝ) * (4/5:ℝ) ^ (senders L-3) →
      (1 + x) ^ k ≤ 2 ∧ (k:ℝ) * x * ((1+x)^k * 8^2) ≤ 1 / L ^ N := by
  filter_upwards [normalizer (2+(N+1)), log_count hA, eventually_ge_atTop (128:ℝ)]
      with L h h' hL k x hk hx hx'
  have hL' : 0 < L := by linarith only [hL]
  have hz := pay_poly (m:=2) (n:=N+1) hL' (hk.trans h') (hx'.trans h) hx
  have hz' : (k:ℝ) * x ≤ 1/2 := hz.trans ((unit_scale (by linarith only [hL]) N).trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith only [hL])))
  have hm : (1 + x)^k ≤ 2 := (pow_exp hx k).trans
    ((exp_small (by positivity) hz').trans (by linarith only [hz']))
  refine ⟨hm, ?_⟩
  rw [mul_comm ((k:ℝ)*x)]
  exact (mul_le_mul (show (1+x)^k * 8^2 ≤ 128 by linarith only [hm]) hz
    (by positivity) (by norm_num)).trans (absorb_const hL' hL N)
end
end Bounty.Regular82.CBS
end SourceCBSDecay
section SourceScaleCBRows
namespace Bounty.Regular82.ScaleCB
open Real Filter Scale CBS Bounty.Regular82.Fourier
noncomputable section
variable {A δ L : ℝ} {J : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tilt (L : ℝ) (h : J → ℕ) (j : J) := (h j : ℝ) / senders L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prior_window (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ P : ℝ, exp (-√L) ≤ P → 0 < P ∧ P⁻¹ ≤ exp (δ * L / 100) := by
  filter_upwards [eventually_ge_atTop ((100/δ)^2)] with L hL P hp
  have hpos := (exp_pos _).trans_le hp
  have hz := lt_of_lt_of_le (show 0 < (100/δ)^2 by positivity) hL
  have h1 : 100/δ ≤ √L := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [Real.sq_sqrt hz.le]
    exact hL
  have h2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ).mp h1) (sqrt_nonneg L)
  rw [← mul_assoc, Real.mul_self_sqrt hz.le] at h2
  refine ⟨hpos, (inv_anti₀ (exp_pos _) hp).trans ?_⟩
  rw [← Real.exp_neg, neg_neg, Real.exp_le_exp]
  linarith only [h2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row_uniform (hA : 1 ≤ A) (N : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ k u : ℕ, (k:ℝ) ≤ 2*A*L → u ≤ 2 →
      rowError (senders L) k u ≤ 1 / L^N := by
  filter_upwards [norm_power hA N] with L hb k u hk hu
  have ht := Angle.loss_nonneg (senders L)
  apply le_trans _ (hb k (Angle.loss (senders L)) hk ht le_rfl).2
  unfold rowError
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hu)
      (by positivity)) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem counts (hA : 1 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ h : ℕ, |(h:ℝ) - (senders L:ℝ)/2| ≤ 3 * tol A L →
      1/4 ≤ h / (senders L:ℝ) ∧ h / (senders L:ℝ) ≤ 3/4 ∧
      h / (senders L:ℝ) * senders L = h ∧
      240 * (|2 * (h / (senders L:ℝ)) - 1| + 32 / √(senders L:ℝ)) ≤ 1/16 := by
  filter_upwards [moment_window hA (log 16),
    senders_tendsto.eventually (eventually_gt_atTop 0)] with L hw ht h hh
  obtain ⟨h1,h2,h3⟩ := hw _ hh
  rw [exp_neg, exp_log (by norm_num : (0:ℝ) < 16), ← one_div] at h3
  exact ⟨h1, h2, div_mul_cancel₀ _ (by positivity), h3⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem demand_range (hA : 1 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ h : ℕ, |(h:ℝ) - (senders L:ℝ)/2| ≤ 1 + tol A L →
      |(h:ℝ) - (senders L:ℝ)/2| ≤ 3 * tol A L := by
  have ha := zero_lt_one.trans_le hA
  have ht : Tendsto (fun L : ℝ => tol A L) atTop atTop :=
    (raw_tendsto 80).comp (tendsto_id.const_mul_atTop ha)
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with L h1 h hh
  change 1 ≤ tol A L at h1
  linarith only [h1, hh]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_range (g : ℕ) :
    ∀ᶠ L : ℝ in atTop, 12 ≤ senders L ∧ ∀ n b : ℕ,
      n + b = senders L → b ≤ 3 → g < n ∧ 2 * (b + 1 + g) ≤ senders L := by
  filter_upwards [senders_tendsto.eventually (eventually_ge_atTop (12+2*g))] with L ht
  exact ⟨by omega, fun n b he hb => by constructor <;> omega⟩
end
end Bounty.Regular82.ScaleCB
end SourceScaleCBRows
section SourceCBSCount
namespace Bounty.Regular82.CBS
open Filter Real Scale
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_bound {v d i m : ℕ} {X Y : ℝ}
    (hv : (v : ℝ) ≤ exp (X/1000)) (hd : (d:ℝ) ≤ exp Y)
    (hm : m ≤ 3) (hX : 0 ≤ X) (hi : i * Y ≤ X/200) :
    ((v * (d ^ i * v ^ m) : ℕ) : ℝ) ≤ exp (X/100) := by
  have hm' : (m:ℝ) ≤ 3 := by exact_mod_cast hm
  push_cast
  calc
    _ ≤ exp (X/1000) * (exp Y ^ i * exp (X/1000) ^ m) := by gcongr
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_right hm' hX,hi,hX]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_count {m t : ℕ} (hm : m ≤ 3) (ht : t ≤ 2) :
    ((2:ℝ) ^ t) ^ m ≤ 64 ∧ ((2:ℝ) ^ m) ^ t ≤ 64 := by
  have h : ((2:ℝ) ^ t) ^ m ≤ 64 := by
    apply le_trans _ (show ((2:ℝ)^2)^3 ≤ 64 by norm_num)
    exact (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht) m).trans
      (pow_le_pow_right₀ (by norm_num) hm)
  rw [← pow_mul] at h
  rw [← pow_mul,← pow_mul,Nat.mul_comm m t]
  exact ⟨h,h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restore_bound {n M D V H C X : ℝ} (hX : 200 ≤ X)
    (hn : 0 ≤ n) (hn' : n ≤ exp (X/100))
    (hM : 0 ≤ M) (hM' : M ≤ exp (X/100))
    (hD : 0 < D) (hD' : D⁻¹ ≤ exp (X/100))
    (hV : 0 ≤ V) (hV' : V ≤ exp (X/100)) (hH : 0 ≤ H) (hH' : H ≤ 64)
    (hC : 0 ≤ C) (hC' : C ≤ 2) :
    n * (exp (-X) * M) / D * ((V + H) * C) ≤ exp (-X/2) := by
  have h : exp (X/100) + 64 ≤ exp (X/100 + 64) := by
    have h1 : 1 ≤ exp (X/100) := one_le_exp_iff.mpr (by linarith only [hX])
    have h2 : 65 ≤ exp 64 := by linarith only [Real.add_one_le_exp 64]
    rw [exp_add]
    nlinarith only [h1,h2]
  have h2 : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  rw [div_eq_mul_inv]
  calc
    _ ≤ exp (X/100) * (exp (-X) * exp (X/100)) * exp (X/100) *
        (exp (X/100 + 64) * exp 1) := by
      have h3 := (add_le_add hV' hH').trans h
      have h4 := hC'.trans h2
      gcongr
    _ ≤ _ := by
      simp only [← exp_add,exp_le_exp]
      linarith only [hX]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_sum {x y s : ℝ} (hx : x ≤ exp s) (hy : y ≤ exp s) :
    x + y ≤ exp (s+1) := by
  rw [Real.exp_add]
  have h2 : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  linarith only [hx,hy,mul_le_mul_of_nonneg_left h2 (exp_pos s).le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arc_bound {N D Y P X Z : ℝ} (hX : 20 ≤ X)
    (hN : N ≤ exp (-X/4)) (hZ : Z ≤ X/100)
    (hY : Y * P ≤ exp (-X/4))
    (hD : 0 < D) (hD' : D⁻¹ ≤ exp (X/100)) :
    (N * exp Z + Y * P) / D ≤ exp (-X/8) := by
  have h1 : N * exp Z ≤ exp (-X/4 + X/100) := by
    rw [exp_add]
    exact mul_le_mul hN (exp_le_exp.mpr hZ) (exp_pos _).le (exp_pos _).le
  have h2 : Y * P ≤ exp (-X/4 + X/100) := hY.trans (exp_le_exp.mpr (by linarith only [hX]))
  rw [div_eq_mul_inv]
  refine (mul_le_mul (exp_sum h1 h2) hD' (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [hX]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem near_bound {i : ℕ} {K M δ ε r X : ℝ} (hX : 20 ≤ X)
    (hi : (i:ℝ) ≤ exp (X/100)) (hK : 0 ≤ K) (hK' : K ≤ exp (X/50))
    (hM : 0 ≤ M) (hM' : M ≤ exp (X/50))
    (hδ : 0 ≤ δ) (hδ' : δ ≤ exp (-X/2)) (hε : 0 ≤ ε)
    (hε' : (i:ℝ) * (ε * exp (r / 4)) ≤ 1) :
    (1 + K * i) * δ * M * (1 + ε * exp (r / 4))^i ≤ exp (-X / 4) := by
  have h1 : K * i ≤ exp (X/50 + X/100) := by
    rw [exp_add]
    exact mul_le_mul hK' hi (by positivity) (by positivity)
  have h2 := exp_sum (one_le_exp_iff.mpr (by linarith only [hX] : 0 ≤ X/50 + X/100)) h1
  have h3 : (1 + ε * exp (r / 4))^i ≤ exp 1 := by
    apply le_trans _ (exp_le_exp.mpr hε')
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith only [Real.add_one_le_exp (ε * exp (r/4))]) i
  refine (mul_le_mul (mul_le_mul (mul_le_mul h2 hδ' hδ (exp_pos _).le) hM' hM
    (by positivity)) h3 (by positivity) (by positivity)).trans ?_
  simp only [← exp_add, exp_le_exp]
  linarith only [hX]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mid_bound {i : ℕ} {z K ε γ r X Y S : ℝ} (hS : 4 ≤ S)
    (hz : 0 ≤ z) (hz' : z ≤ exp Y) (hK : 0 ≤ K) (hK' : K ≤ exp (X/50))
    (hr : 64*S ≤ r) (hε : 0 ≤ ε) (hε' : ε ≤ exp (-r))
    (hγ : 0 ≤ γ) (hγ' : γ ≤ exp (-S))
    (hi : 4 * (1 + Y + X/50) ≤ i * S) :
    2 * z * K * (exp (-(1/64)*r) + ε + γ)^i ≤ exp (-(i:ℝ) * S / 4) := by
  have h1 : exp (-(1/64)*r) ≤ exp (-S) := exp_le_exp.mpr (by linarith only [hr])
  have h2 := exp_sum h1 (hε'.trans (exp_le_exp.mpr (by linarith only [hr,hS] : -r ≤ -S)))
  have h3 := exp_sum h2 (hγ'.trans (exp_le_exp.mpr (by linarith : -S ≤ -S + 1)))
  have h4 := h3.trans (exp_le_exp.mpr (by linarith only [hS] : -S + 1 + 1 ≤ -S/2))
  have h5 : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine (mul_le_mul (mul_le_mul (mul_le_mul h5 hz' hz (exp_pos _).le) hK' hK
    (by positivity)) (pow_le_pow_left₀ (by positivity) h4 i) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add,exp_le_exp]
  linarith only [hi]
end
end Bounty.Regular82.CBS
end SourceCBSCount
section SourceCBSTail
namespace Bounty.Regular82.CBS
open Filter Real Scale
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem linear_log {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C * log L ≤ δ * L := by
  filter_upwards [log_power 1 (C/δ)] with L h
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hδ,mul_comm L] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_linear {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∀ᶠ L : ℝ in atTop, exp (-δ*L) ≤ 1 / L ^ N := by
  filter_upwards [linear_log hδ N, eventually_gt_atTop (0:ℝ)] with L h hL
  exact exp_poly hL (by linarith only [h])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_senders {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, (senders L:ℝ) + 1 ≤ exp (δ*L) := by
  filter_upwards [linear_log hδ 2, senders_upper, eventually_ge_atTop (2:ℝ)] with L h ht hL
  apply le_trans _ (exp_le_exp.mpr h)
  rw [two_mul, Real.exp_add, Real.exp_log (by linarith only [hL])]
  nlinarith only [hL,ht]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pattern_uniform {δ : ℝ} (hδ : 0 < δ) (C : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ v d n s : ℕ,
      (v:ℝ) ≤ exp (δ * L / 1000) → (d:ℝ) ≤ L ^ C → n ≤ senders L → s ≤ 3 →
      ((v * (d ^ n * v ^ s) : ℕ) : ℝ) ≤ exp (δ*L/100) := by
  filter_upwards [sender_log_small (Nat.cast_nonneg C) (show 0 < δ/200 by positivity),
      eventually_gt_atTop (1:ℝ)] with L h hL v d n s hv hd hn hs
  have hL' : 0 < L := zero_lt_one.trans hL
  have he := Real.log_pos hL
  apply count_bound (Y:=(C:ℝ)*log L) hv _ hs (by positivity)
  · apply (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ senders L by exact_mod_cast hn)
      (by positivity)).trans
    linarith only [h]
  · rw [exp_nat_mul,exp_log hL']
    exact hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restoration_uniform {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (N C : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (v d n s k : ℕ) (M D : ℝ),
      (v:ℝ) ≤ exp (δ * L / 1000) → (d:ℝ) ≤ L ^ C → n ≤ senders L → s ≤ 3 →
      (k:ℝ) ≤ 2*A*L → 0 ≤ M → M ≤ exp (δ*L/100) → 0 < D → D⁻¹ ≤ exp (δ*L/100) →
      ((n:ℝ)+1) * (exp (-(δ*L))*M) / D *
        (((v * (d ^ n * v ^ s) : ℕ) : ℝ) * (1 + Angle.loss (senders L)) ^ k) ≤ 1 / L ^ N := by
  filter_upwards [pattern_uniform hδ C, norm_power hA N,
    (tendsto_id.const_mul_atTop hδ).eventually (eventually_ge_atTop (200:ℝ)),
    exp_senders (show 0 < δ/100 by positivity),exp_linear (show 0 < δ/2 by positivity) N]
      with L hp hc hx ht hy v d n s k M D hv hd hn hs hk hM hM' hD hD'
  change 200 ≤ δ * L at hx
  have hit : (n:ℝ)+1 ≤ exp (δ * L / 100) := by
    rw [show δ*L/100 = δ/100*L by ring]
    exact (add_le_add_left (by exact_mod_cast hn : (n:ℝ) ≤ senders L) 1).trans ht
  have hC := (hc k (Angle.loss (senders L)) hk (Angle.loss_nonneg _) le_rfl).1
  have hP := hp v d n s hv hd hn hs
  have h := restore_bound hx (by positivity) hit hM hM' hD hD' (by positivity)
    hP (H:=0) le_rfl (by norm_num) (by have := Angle.loss_nonneg (senders L); positivity) hC
  rw [add_zero] at h
  exact h.trans (by convert hy using 2; ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem triple_estimate {k n : ℕ} {x y z ε : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h1 : k*x ≤ ε) (h2 : n*y ≤ ε) (h3 : z ≤ ε) (he : ε ≤ 1/6) :
    (1+x)^k * ((1+y)^n * (1+z)) - 1 ≤ 6*ε := by
  have h4 : 1+z ≤ exp z := by linarith only [Real.add_one_le_exp z]
  have h := mul_le_mul (pow_exp hx k)
    (mul_le_mul (pow_exp hy n) h4 (by positivity) (by positivity)) (by positivity) (by positivity)
  rw [← exp_add,← exp_add] at h
  have h5 := exp_small (show 0 ≤ k*x + (n*y+z) by positivity) (by linarith only [h1,h2,h3,he])
  linarith only [h,h1,h2,h3,h5]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem support_decay {A : ℝ} (hA : 1 ≤ A) (C N : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ d : ℕ, (d:ℝ) ≤ L ^ C → ∀ x : ℝ, 0 ≤ x → x ≤ 97/100 →
      d * x ^ cutoff A L ≤ 1 / L ^ N := by
  filter_upwards [cutoff_large hA 1 (((C+N:ℕ):ℝ)/(1-97/100)), eventually_gt_atTop (0:ℝ)]
    with L h hL d hd x hx hx'
  rw [pow_one] at h
  exact pay_poly (m:=C) (n:=N) hL hd
    ((pow_le_pow_left₀ hx hx' _).trans (geom_poly hL (by norm_num) (by norm_num) h)) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_uniform {A : ℝ} (hA : 1 ≤ A) (N C : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ k n s u d e : ℕ,
      (k:ℝ) ≤ 2*A*L → n+s = senders L → s ≤ 3 → u ≤ 2 → (d:ℝ) ≤ L ^ C → (e:ℝ) ≤ L ^ C →
      (1 + Angle.loss (senders L)) ^ k * (((2 : ℝ) ^ s) ^ u *
        ((1 + (97/100:ℝ) ^ n) ^ k *
        ((1 + d * (97/100:ℝ) ^ cutoff A L) ^ n *
          (1 + e * ((2 : ℝ) ^ s * (1/16)) ^ cutoff A L)) - 1)) ≤ 1 / L ^ N := by
  filter_upwards [eventually_ge_atTop (768:ℝ), log_count hA, norm_power hA N,
    senders_upper, senders_large 1 (((2+(N+1):ℕ):ℝ)/(1-97/100)),
    support_decay hA C (2+(N+1)), support_decay hA C (N+1)]
    with L hL hl hc ht hn hd' he' k n s u d e hk hns hs hu hd he
  have hL' : 0 < L := by linarith only [hL]
  have h0 : 1 ≤ L := by linarith only [hL]
  have heps : 1/L^(N+1) ≤ 1/6 := (unit_scale h0 N).trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith only [hL]))
  have hC := (hc k (Angle.loss (senders L)) hk (Angle.loss_nonneg _) le_rfl).1
  have hit : (n:ℝ) ≤ L ^ 2 := (show (n:ℝ) ≤ senders L by
    exact_mod_cast (show n ≤ senders L by omega)).trans
      (ht.trans (le_self_pow₀ h0 (by decide)))
  have h1 : (k:ℝ) * (97/100:ℝ)^n ≤ 1/L^(N+1) := by
    refine pay_poly (m:=2) (n:=N+1) hL' (hk.trans hl) (geom_poly hL' ?_ ?_ ?_) (by positivity)
    · norm_num
    · norm_num
    · rw [pow_one,← hns,Nat.cast_add n s] at hn
      linarith only [hn,show (s:ℝ) ≤ 3 by exact_mod_cast hs]
  have h2 := pay_poly (m:=2) (n:=N+1) hL' hit (hd' d hd (97/100) (by norm_num) le_rfl)
    (by positivity)
  have h3 : (2:ℝ)^s * (1/16) ≤ 97/100 := by
    linarith only [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs]
  have h4 := he' e he _ (by positivity) h3
  have h5 := triple_estimate (by positivity) (by positivity) (by positivity) h1 h2 h4 heps
  have hC' : 0 ≤ (1 + Angle.loss (senders L)) ^ k := by
    have := Angle.loss_nonneg (senders L)
    positivity
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hC (marked_count hs hu).2 (by positivity) (by norm_num)) (by positivity))
  linarith only [absorb_const hL' hL N]
end
end Bounty.Regular82.CBS
end SourceCBSTail
section SourceAngleBox
namespace Bounty.Regular82.Angle
noncomputable section
open Real MeasureTheory
variable {J X : Type*} [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def arcMeasure : Measure ℝ := volume.restrict (Set.Ioc (-(π/2)) (π/2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def boxMeasure (J : Type*) [Fintype J] : Measure (J → ℝ) :=
  Measure.pi (fun _ => arcMeasure)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def box (f : (J → ℝ) → ℂ) : ℂ :=
  (∫ θ, f θ ∂boxMeasure J) / (π:ℂ)^(Fintype.card J)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_prod (f : J → ℝ → ℂ) :
    box (fun θ => ∏ j, f j (θ j)) = ∏ j, half (f j) := by
  letI : SigmaFinite arcMeasure := by unfold arcMeasure; infer_instance
  rw [box, boxMeasure, integral_fintype_prod_eq_prod (E := fun _ => ℝ) f]
  simp only [half, arc, intervalIntegral.integral_of_le (by linarith [pi_pos] :
    -(π/2) ≤ π/2), Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, arcMeasure]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_const_mul (c : ℂ) (f : (J → ℝ) → ℂ) :
    box (fun θ => c * f θ) = c * box f := by
  rw [box, box, integral_const_mul, mul_div_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod_integrable (f : J → ℝ → ℂ) (hf : ∀ j, Continuous (f j)) :
    Integrable (fun θ => ∏ j, f j (θ j)) (boxMeasure J) := by
  letI : SigmaFinite arcMeasure := by unfold arcMeasure; infer_instance
  apply Integrable.fintype_prod (f := f) (μ := fun _ => arcMeasure)
  intro j
  exact ((hf j).intervalIntegrable (μ := volume) (-(π/2)) (π/2)).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_sum (s : Finset X) (f : X → (J → ℝ) → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) (boxMeasure J)) :
    box (fun θ => ∑ i ∈ s, f i θ) = ∑ i ∈ s, box (f i) := by
  unfold box
  rw [integral_finsetSum s hf, Finset.sum_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_lin (s : Finset X) (a : X → ℂ) (f : X → J → ℝ → ℂ)
    (hf : ∀ i ∈ s, ∀ j, Continuous (f i j)) :
    box (fun θ => ∑ i ∈ s, a i * ∏ j, f i j (θ j)) =
      ∑ i ∈ s, a i * ∏ j, half (f i j) := by
  rw [box_sum s (fun i θ => a i * ∏ j, f i j (θ j))
    (fun i hi => (prod_integrable (f i) (hf i hi)).const_mul (a i))]
  exact Finset.sum_congr rfl (fun i _ => by rw [box_const_mul, box_prod (f i)])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_M (p : J → ℝ) (t : ℕ) (h l : J → ℕ) :
    box (fun θ => ∏ j, kernel (h j) (θ j) * b (p j) (θ j) ^ (t-l j) * c (p j) (θ j) ^ l j)
      / (∏ j, (2:ℂ) * ↑(B (p j) t (h j))) = ∏ j, M (p j) t (h j) (l j) := by
  rw [box_prod (fun j x => kernel (h j) x * b (p j) x ^ (t-l j) * c (p j) x ^ l j)]
  simp only [M, Finset.prod_div_distrib]
end
end Bounty.Regular82.Angle
end SourceAngleBox
section SourceArcBox
namespace Bounty.Regular82.Arc
noncomputable section
open Real MeasureTheory Angle Finset
variable {J Z : Type*} [Fintype J] [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_ae (J : Type*) [Fintype J] :
    ∀ᵐ θ ∂boxMeasure J, ∀ j, |θ j| ≤ π/2 := by
  let : SigmaFinite arcMeasure := by unfold arcMeasure; infer_instance
  unfold boxMeasure
  apply Filter.eventually_all.mpr
  intro j
  have h : ∀ᵐ x ∂arcMeasure, |x| ≤ π/2 := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ioc (a := -(π/2)) (b := π/2))] with x hx
    exact abs_le.mpr ⟨hx.1.le,hx.2⟩
  exact (Measure.tendsto_eval_ae_ae (i := j) (μ := fun _ : J => arcMeasure)).eventually h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_box_prod (a : J → ℝ → ℝ) :
    (∫ θ, ∏ j, a j (θ j) ∂boxMeasure J) / π ^ Fintype.card J =
      ∏ j, meanArc (a j) := by
  let : SigmaFinite arcMeasure := by unfold arcMeasure; infer_instance
  rw [boxMeasure, integral_fintype_prod_eq_prod (E := fun _ => ℝ) a]
  simp only [meanArc, intervalIntegral.integral_of_le (by linarith [pi_pos] :
    -(π/2) ≤ π/2), prod_div_distrib, prod_const, card_univ, arcMeasure]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_box_const (J : Type*) [Fintype J] (Y : ℝ) :
    (∫ _θ, Y ∂boxMeasure J) / π ^ Fintype.card J = Y := by
  have h : meanArc (fun _ => (1:ℝ)) = 1 := by
    rw [meanArc, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      show π/2 - -(π/2) = π by ring, div_self pi_pos.ne']
  have e := real_box_prod (fun _ : J => fun _ => (1:ℝ))
  simp only [h, prod_const_one] at e
  calc
    _ = (∫ _θ, Y * (1:ℝ) ∂boxMeasure J) / π ^ Fintype.card J := by simp
    _ = _ := by rw [integral_const_mul, mul_div_assoc, e, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_majorant (F : (J → ℝ) → ℂ) (a : J → ℝ → ℝ)
    (ha : ∀ j, Continuous (a j)) {X Y : ℝ}
    (h : ∀ θ : J → ℝ, (∀ j, |θ j| ≤ π/2) → ‖F θ‖ ≤ X * (∏ j, a j (θ j)) + Y) :
    ‖box F‖ ≤ X * (∏ j, meanArc (a j)) + Y := by
  let : IsFiniteMeasure arcMeasure := by unfold arcMeasure; infer_instance
  let : IsFiniteMeasure (boxMeasure J) := by unfold boxMeasure; infer_instance
  have ha' : Integrable (fun θ => ∏ j, a j (θ j)) (boxMeasure J) := by
    apply Integrable.fintype_prod (f := a) (μ := fun _ => arcMeasure)
    intro j
    exact ((ha j).intervalIntegrable (μ := volume) (-(π/2)) (π/2)).1
  have he := norm_integral_le_of_norm_le ((ha'.const_mul X).add (integrable_const Y))
    ((box_ae J).mono h)
  simp only [Pi.add_apply] at he
  rw [Angle.box, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos]
  apply (div_le_div_of_nonneg_right he (pow_nonneg pi_pos.le _)).trans
  rw [integral_add (ha'.const_mul X) (integrable_const Y), integral_const_mul, add_div,
    mul_div_assoc, real_box_prod a, real_box_const]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_bound (f g : Z → (J → ℝ) → ℂ) (u : Z → ℝ)
    (hu : ∀ z, |u z| ≤ 1) (hf : ∀ z, Integrable (f z) (boxMeasure J))
    (hg : ∀ z, Integrable (g z) (boxMeasure J)) (p : J → ℝ) (n : ℕ)
    {X Y : ℝ} (hfg : ∀ θ : J → ℝ, (∀ j, |θ j| ≤ π/2) →
      ∑ z, ‖f z θ - g z θ‖ ≤ X * (∏ j, ‖b (p j) (θ j)‖)^n + Y) :
    ‖(∑ z, ↑(u z) * box (f z)) - ∑ z, ↑(u z) * box (g z)‖ ≤
      X * (∏ j, meanArc (fun x => ‖b (p j) x‖^n)) + Y := by
  let w (z : Z) (θ : J → ℝ) := (u z : ℂ) * (f z θ - g z θ)
  have hw (z : Z) : Integrable (w z) (boxMeasure J) :=
    ((hf z).sub (hg z)).const_mul _
  have eq : (∑ z, ↑(u z) * box (f z)) - (∑ z, ↑(u z) * box (g z)) =
      box (fun θ => ∑ z, w z θ) := by
    rw [box_sum univ w (fun z _ => hw z), ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro z _
    unfold w
    rw [box_const_mul, ← mul_sub, Angle.box, Angle.box, Angle.box, integral_sub (hf z) (hg z), sub_div]
  rw [eq]
  refine box_majorant _ (fun j x => ‖b (p j) x‖^n)
    (fun j => (b_cont (p j)).norm.pow n) ?_
  intro θ hθ
  rw [prod_pow]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) (hfg θ hθ))
  intro z _
  unfold w
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hu z)
end
end Bounty.Regular82.Arc
end SourceArcBox
section SourceAngleCenter
namespace Bounty.Regular82.Angle
noncomputable section
open Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def center (p θ : ℝ) : ℂ := wave (-p * θ) * b p θ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_norm (p θ : ℝ) : ‖center p θ‖ = ‖b p θ‖ := by
  rw [center, norm_mul, wave_norm, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_pow {p : ℝ} {t h : ℕ} (he : p*t = h) (θ : ℝ) :
    center p θ ^ t = kernel h θ * b p θ ^ t := by
  rw [center, mul_pow, wave_pow, kernel, ← he]
  congr 2
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_eq (p θ : ℝ) :
    center p θ = (1-↑p)*wave (-(p*θ)) + ↑p*wave ((1-p)*θ) := by
  rw [show (1-p)*θ = -(p*θ) + θ by ring, wave_add, center, b, neg_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_re (p θ : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (hθ : |θ| ≤ π/2) :
    1/2 ≤ (center p θ).re := by
  rw [center_eq]
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.sub_im, Complex.one_im, Complex.ofReal_im, wave_re, zero_mul, sub_zero, cos_neg]
  have hr := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := p*θ))
    (sub_nonneg.mpr hq)
  have hl := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := (1-p)*θ)) hp
  have ht : θ^2 ≤ 4 := by nlinarith [sq_abs θ, pi_lt_four, abs_nonneg θ]
  have hu := mul_le_mul_of_nonneg_right (sq_nonneg (2*p-1)) (sq_nonneg θ)
  nlinarith only [ht, hu, hr, hl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_im (p θ : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    |(center p θ).im| ≤ |θ|^3 := by
  rw [center_eq]
  simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.sub_im, Complex.one_im, Complex.ofReal_im, wave_im, zero_mul, sub_zero, add_zero, sin_neg]
  have h (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) : |a * θ - sin (a * θ)| ≤ |θ|^3 := by
    apply (abs_sub_sin_le _).trans
    rw [abs_mul, abs_of_nonneg ha]
    exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 6)).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (abs_nonneg _) ha') _)
  have ha := h p hp hq
  have hb := h (1-p) (by linarith) (by linarith)
  rw [show (1-p) * -sin (p*θ) + p*sin ((1-p)*θ) =
       (1-p) * (p*θ - sin (p*θ)) + -(p*((1-p)*θ - sin ((1-p)*θ))) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_neg, abs_mul, abs_mul p, abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hq)]
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hq), mul_le_mul_of_nonneg_left hb hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_diff_sq (z : ℂ) :
    ‖z - ↑‖z‖‖^2 = 2 * ‖z‖ * (‖z‖ - z.re) := by
  have h : ‖z‖^2 = z.re*z.re + z.im*z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  nlinarith only [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_pow_diff (z : ℂ) (t : ℕ) :
    ‖z^t - (↑‖z‖:ℂ)^t‖ * ‖z‖ ≤ t * ‖z - ↑‖z‖‖ * ‖z‖^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show z^(t+1)-(↑‖z‖:ℂ)^(t+1) =
          (z^t - (↑‖z‖:ℂ)^t)*z + (↑‖z‖:ℂ)^t*(z-↑‖z‖) by ring]
    apply (mul_le_mul_of_nonneg_right (norm_add_le ((z^t - (↑‖z‖:ℂ)^t)*z) ((↑‖z‖:ℂ)^t*(z-↑‖z‖))) (norm_nonneg z)).trans
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), Nat.cast_succ, pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right ih (norm_nonneg z)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem phase_loss (z : ℂ) (hz : 1/2 ≤ z.re) (t : ℕ) :
    ‖z‖^t - (z^t).re ≤ 2 * (t:ℝ)^2 * z.im^2 * ‖z‖^t := by
  have hr := Complex.re_le_norm z
  have hpos : 0 < ‖z‖ := by linarith
  have hs : ‖z‖ - z.re ≤ z.im^2 := by
    have he : ‖z‖^2 = z.re*z.re + z.im*z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ ‖z‖ + z.re - 1 by linarith)]
  have hd := pow_le_pow_left₀ (by positivity) (norm_pow_diff z t) 2
  have he : (↑‖z‖:ℂ)^t = ↑‖z^t‖ := by rw [norm_pow, Complex.ofReal_pow]
  rw [mul_pow, mul_pow, mul_pow, he, norm_diff_sq, norm_diff_sq, norm_pow] at hd
  have haux : (‖z‖^t - (z^t).re) * ‖z‖ ≤ (t:ℝ)^2 * (‖z‖ - z.re) * ‖z‖^t := by
    apply le_of_mul_le_mul_right _ (show 0 < 2 * ‖z‖^t * ‖z‖ by positivity)
    nlinarith only [hd]
  have hnn : 0 ≤ ‖z‖^t - (z^t).re := by
    rw [← norm_pow]
    exact sub_nonneg.mpr (Complex.re_le_norm _)
  nlinarith only [haux, mul_le_mul_of_nonneg_left (show 1/2 ≤ ‖z‖ by linarith) hnn,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (sq_nonneg (t:ℝ)))
      (pow_nonneg (norm_nonneg z) t)]
end
end Bounty.Regular82.Angle
end SourceAngleCenter
section SourceAngleSharp
namespace Bounty.Regular82.Angle
noncomputable section
open Real MeasureTheory
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sixth (t θ : ℝ) (ht : 0 < t) :
    2*t^2*(|θ|^3)^2 * exp (-t/64 * θ^2) ≤
      (2*384^3 / t) * exp (-(t/512) * θ^2) := by
  let a := t * θ^2 / 384
  have ha : 0 ≤ a := by unfold a; positivity
  have hh : a ≤ exp a := by linarith [Real.add_one_le_exp a]
  have he : (exp a)^3 * exp (-t/64 * θ^2) ≤ exp (-(t/512) * θ^2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    unfold a
    push_cast
    nlinarith [mul_nonneg ht.le (sq_nonneg θ)]
  have h0 : (|θ|^3)^2 = θ^6 := by rw [← pow_mul, show 3*2=2*3 by decide, pow_mul, sq_abs, ← pow_mul]
  rw [h0, show 2*t^2*θ^6 = (2*384^3 / t) * a^3 by unfold a; field_simp, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hh 3) (Real.exp_pos _).le).trans he)
    (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_point {p : ℝ} {t h : ℕ} (ht : 0 < t)
    (hp : 1/4 ≤ p) (hq : p ≤ 3/4) (he : p*t = h) (θ : ℝ) (hθ : |θ| ≤ π/2) :
    ‖b p θ‖^t - (kernel h θ * b p θ^t).re ≤
      (2*384^3 / (t:ℝ)) * exp (-((t:ℝ)/512) * θ^2) := by
  have h1 := phase_loss (center p θ) (center_re p θ (by linarith) (by linarith) hθ) t
  rw [center_norm, center_pow he] at h1
  apply h1.trans
  apply le_trans _ (sixth _ _ (by positivity))
  have hi : (center p θ).im ^ 2 ≤ (|θ| ^ 3)^2 := by
    rw [← sq_abs (center p θ).im]
    exact pow_le_pow_left₀ (abs_nonneg _) (center_im p θ (by linarith) (by linarith)) _
  exact mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity))
    (norm_b_pow p θ hp hq (hθ.trans (half_le_self pi_pos.le)) t) (by positivity) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem meanArc_sub (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    meanArc (fun θ => f θ - g θ) = meanArc f - meanArc g := by
  unfold meanArc
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), sub_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem meanArc_re (f : ℝ → ℂ) (hf : Continuous f) :
    meanArc (fun θ => (f θ).re) = (half f).re := by
  rw [meanArc, half, arc, Complex.div_ofReal_re,
    intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_of_le (by linarith [pi_pos])]
  have hi : IntegrableOn f (Set.Ioc (-(π/2)) (π/2)) := (hf.intervalIntegrable _ _).1
  exact congrArg (fun x => x/π) (integral_re hi)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_scale {p : ℝ} {t h : ℕ} (ht : 0 < t) (hp : 1/4 ≤ p) (hq : p ≤ 3/4)
    (he : p*t = h) :
    meanArc (fun θ => ‖b p θ‖^t) ≤
      2 * B p t h * (1 + 432 * 384^3 / (t:ℝ)) + (4/5:ℝ)^t := by
  have hh : h ≤ t := by exact_mod_cast (show (h:ℝ) ≤ t by nlinarith)
  let f := fun θ => kernel h θ * b p θ ^ t
  have hf : Continuous f := (kernel_cont h).mul ((b_cont p).pow t)
  have hc : Continuous (fun θ => (f θ).re) := Complex.continuous_re.comp hf
  have hg : Continuous (fun θ => ‖b p θ‖^t) := (b_cont p).norm.pow _
  have hn := meanArc_scaled ht hp hq he (by positivity) (hg.sub hc)
    (center_point ht hp hq he)
  change meanArc (fun θ => ‖b p θ‖^t - (f θ).re) ≤ _ at hn
  rw [meanArc_sub _ _ hg hc, meanArc_re _ hf] at hn
  have he' : (half f - 2 * ↑(B p t h)).re ≤ (4/5:ℝ)^t :=
    (Complex.re_le_norm _).trans (half_binomial p t h hp hq hh)
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero] at he'
  linear_combination hn + he'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lost_powers {p : ℝ} {t k : ℕ} (ht : 0 < t) (hk : 2*k ≤ t)
    (hp : 1/4 ≤ p) (hq : p ≤ 3/4) (θ : ℝ) (hθ : |θ| ≤ π/2) :
    ‖b p θ‖^(t-k) - ‖b p θ‖^t ≤
      (64 * (k:ℝ) / t) * exp (-((t:ℝ)/512) * θ^2) := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hk' : 2*(k:ℝ) ≤ t := by exact_mod_cast hk
  have h1 : 1 - ‖b p θ‖^k ≤ (k:ℝ)*θ^2/4 := by
    have ha := pow_le_pow_left₀ (Real.exp_pos _).le
      (norm_b_lower p θ (by linarith) (by linarith) hθ) k
    rw [← Real.exp_nat_mul] at ha
    linarith [Real.add_one_le_exp ((k:ℝ)*(-(1/4)*θ^2))]
  have h2 : ‖b p θ‖^(t-k) ≤ exp (-((t:ℝ)/128)*θ^2) := by
    apply (norm_b_pow p θ hp hq (hθ.trans (half_le_self pi_pos.le)) _).trans
    rw [Real.exp_le_exp, Nat.cast_sub (by omega : k ≤ t)]
    nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg θ)]
  rw [show ‖b p θ‖^t = ‖b p θ‖^(t-k) * ‖b p θ‖^k by
        rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ t)]]
  calc
    _ = (1 - ‖b p θ‖^k) * ‖b p θ‖^(t-k) := by ring
    _ ≤ ((k:ℝ)*θ^2/4) * exp (-((t:ℝ)/128)*θ^2) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (64*(k:ℝ)/t) * (((t:ℝ)*θ^2/256)*exp (-((t:ℝ)/128)*θ^2)) := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (mul_le_mul_of_nonneg_right
        (show (t:ℝ)*θ^2/256 ≤ exp ((t:ℝ)*θ^2/256) by
          linarith [Real.add_one_le_exp ((t:ℝ)*θ^2/256)]) (Real.exp_pos _).le).trans
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg ht'.le (sq_nonneg θ)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_scale_fewer {p : ℝ} {t h k : ℕ} (ht : 0 < t) (hk : 2*k ≤ t)
    (hp : 1/4 ≤ p) (hq : p ≤ 3/4) (he : p*t = h) :
    meanArc (fun θ => ‖b p θ‖^(t-k)) ≤ 2 * B p t h *
      (1 + (432 * 384^3 + 216 * 64 * (k:ℝ)) / (t:ℝ)) + (4/5:ℝ)^t := by
  have hf : Continuous (fun θ => ‖b p θ‖^(t-k)) := (b_cont p).norm.pow _
  have hg : Continuous (fun θ => ‖b p θ‖^t) := (b_cont p).norm.pow _
  have hn := meanArc_scaled ht hp hq he (by positivity) (hf.sub hg) (lost_powers ht hk hp hq)
  change meanArc (fun θ => ‖b p θ‖^(t-k) - ‖b p θ‖^t) ≤ _ at hn
  rw [meanArc_sub _ _ hf hg] at hn
  linear_combination hn + abs_scale ht hp hq he
end
end Bounty.Regular82.Angle
end SourceAngleSharp
section SourceArcScale
namespace Bounty.Regular82.Arc
noncomputable section
open Real MeasureTheory Angle Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def loss (t d : ℕ) : ℝ :=
  (432 * 384^3 + 216 * 64 * (d:ℝ)) / (t:ℝ) + 5 * √(t:ℝ) * (4/5:ℝ)^t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atom_lower {t h : ℕ} {p : ℝ} (ht : 0 < t)
    (hp : 1/4 ≤ p) (hq : p ≤ 3/4) (he : p*t = h) :
    1 ≤ (2 * B p t h) * (5 * √(t:ℝ)) := by
  linarith only [(scale ht hp hq he).1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem angle_loss {t h d : ℕ} {p : ℝ} (ht : 0 < t) (hd : 2*d ≤ t)
    (hp : 1/4 ≤ p) (hq : p ≤ 3/4) (he : p*t = h) :
    meanArc (fun θ => ‖b p θ‖^(t-d)) ≤ 2 * B p t h * exp (loss t d) := by
  have hh : h ≤ t := by exact_mod_cast (show (h:ℝ) ≤ t by nlinarith)
  have hB := B_pos (p := p) (by linarith) (by linarith) hh
  apply (abs_scale_fewer ht hd hp hq he).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (loss t d)) (by positivity))
  conv_rhs => rw [add_comm (loss t d), loss, ← add_assoc, mul_add,
    ← mul_assoc (2 * B p t h) (5 * _)]
  exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (atom_lower ht hp hq he))
variable {J Z : Type*} [Fintype J] [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_envelope (p : J → ℝ) (h : J → ℕ) {t d : ℕ} (ht : 0 < t) (hd : 2*d ≤ t)
    (hp : ∀ j, 1/4 ≤ p j) (hq : ∀ j, p j ≤ 3/4) (he : ∀ j, p j*t = h j)
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    X * (∏ j, meanArc (fun x => ‖b (p j) x‖^(t-d))) + Y ≤
      (X * exp ((Fintype.card J:ℝ) * loss t d) + Y * (5 * √(t:ℝ))^Fintype.card J) *
        ∏ j, 2 * B (p j) t (h j) := by
  have hn (j : J) : 0 ≤ meanArc (fun x => ‖b (p j) x‖^(t-d)) := by
    rw [meanArc, intervalIntegral.integral_of_le (by linarith [pi_pos])]
    exact div_nonneg (integral_nonneg fun _ => by positivity) pi_pos.le
  have h1 := prod_le_prod₀ (s := univ) (fun j _ => hn j)
    (fun j _ => angle_loss ht hd (hp j) (hq j) (he j))
  rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_nat_mul, mul_comm _ (exp _)] at h1
  have h2 := prod_le_prod₀ (s := (univ : Finset J)) (fun _ _ => (show (0:ℝ) ≤ 1 from zero_le_one))
    (fun j _ => atom_lower ht (hp j) (hq j) (he j))
  rw [prod_const_one, prod_mul_distrib, prod_const, card_univ, mul_comm _ ((_ * _) ^ _)] at h2
  rw [add_mul, mul_assoc X, mul_assoc Y]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hX) (le_mul_of_one_le_right hY h2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integrated (f g : Z → (J → ℝ) → ℂ) (u : Z → ℝ)
    (hu : ∀ z, |u z| ≤ 1) (hf : ∀ z, Integrable (f z) (boxMeasure J))
    (hg : ∀ z, Integrable (g z) (boxMeasure J))
    (p : J → ℝ) (h : J → ℕ) {t d : ℕ} (ht : 0 < t) (hd : 2*d ≤ t)
    (hp : ∀ j, 1/4 ≤ p j) (hq : ∀ j, p j ≤ 3/4) (he : ∀ j, p j*t = h j)
    {D X Y : ℝ} (hD : 0 < D) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hfg : ∀ θ : J → ℝ, (∀ j, |θ j| ≤ π/2) →
      ∑ z, ‖f z θ - g z θ‖ ≤ X * (∏ j, ‖b (p j) (θ j)‖)^(t-d) + Y) :
    ‖(∑ z, ↑(u z) * box (f z)) / ↑(D * ∏ j, 2 * B (p j) t (h j)) -
      (∑ z, ↑(u z) * box (g z)) / ↑(D * ∏ j, 2 * B (p j) t (h j))‖ ≤
      (X * exp ((Fintype.card J:ℝ) * loss t d) + Y * (5 * √(t:ℝ))^Fintype.card J) / D := by
  have hB : 0 < ∏ j, 2 * B (p j) t (h j) := by
    refine prod_pos ?_
    intro j _
    have hh : h j ≤ t := by exact_mod_cast (show (h j:ℝ) ≤ t by nlinarith [he j, hq j])
    exact mul_pos (by norm_num) (B_pos (by linarith [hp j]) (by linarith [hq j]) hh)
  have hbound := (integral_bound f g u hu hf hg p (t-d) hfg).trans
    (scale_envelope p h ht hd hp hq he hX hY)
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hD hB)]
  apply (div_le_div_of_nonneg_right hbound (mul_pos hD hB).le).trans
  rw [mul_div_mul_right _ _ hB.ne']
end
end Bounty.Regular82.Arc
end SourceArcScale
section SourceConvexRadius
namespace Bounty.Regular82.Fourier
open Real Finset
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def radiusX (i : ℕ) (K δ M ε r₀ : ℝ) : ℝ :=
  (1 + K * i) * δ * M * (1 + ε * exp (r₀ / 4))^i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def radiusY (i z : ℕ) (K ε γ r₀ : ℝ) : ℝ :=
  2 * z * K * (exp (-(1/64) * r₀) + ε + γ)^i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem radius_inner_scalar {i g : ℕ} {K δ M B C : ℝ}
    (hs : g < i) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hB : 0 ≤ B) (hB' : B ≤ 1) (hC : 1 ≤ C) :
    δ * ((C*B)^(i-g) * M) + K * (i * (δ * ((C*B)^(i-1-g) * M))) ≤
      (1 + K*i) * δ * M * C^i * B^(i-1-g) := by
  rw [mul_pow, mul_pow]
  have hc := zero_le_one.trans hC
  have h₁ : C^(i-g) * B^(i-g) ≤ C^i * B^(i-1-g) :=
    mul_le_mul (pow_le_pow_right₀ hC (Nat.sub_le _ _))
      (pow_le_pow_of_le_one hB hB' (by omega)) (by positivity) (by positivity)
  have h₂ : C^(i-1-g) * B^(i-1-g) ≤ C^i * B^(i-1-g) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by omega)) (by positivity)
  have ha := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hM) hδ
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hM) hδ)
    (Nat.cast_nonneg i)) hK
  exact (add_le_add ha hb).trans_eq (by ring)
variable {I Z : Type*} [Fintype I] [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem radius_outer_scalar (x y : Z → ℂ) (a b : I → Z → ℂ)
    {K B : ℝ} (hK : 0 ≤ K) (hx : ∀ z, ‖x z‖ ≤ K) (hy : ∀ z, ‖y z‖ ≤ K)
    (ha : ∀ i z, ‖a i z‖ ≤ B) (hb : ∀ i z, ‖b i z‖ ≤ B) :
    ∑ z, ‖x z * (∏ i, a i z) - y z * ∏ i, b i z‖ ≤
      2 * Fintype.card Z * K * B ^ Fintype.card I := by
  have hp (f : I → Z → ℂ) (hf : ∀ i z, ‖f i z‖ ≤ B) (z : Z) :
      ‖∏ i, f i z‖ ≤ B ^ Fintype.card I := by
    rw [norm_prod]
    simpa only [prod_const, card_univ] using
      prod_le_prod₀ (s := univ) (fun i _ => norm_nonneg (f i z)) (fun i _ => hf i z)
  calc
    _ ≤ ∑ _z : Z, (K * B^Fintype.card I + K * B^Fintype.card I) := by
      apply sum_le_sum
      intro z _
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul (hx z) (hp a ha z) (norm_nonneg _) hK)
        (mul_le_mul (hy z) (hp b hb z) (norm_nonneg _) hK)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
end
end Bounty.Regular82.Fourier
end SourceConvexRadius
section SourceCBSArc
namespace Bounty.Regular82.CBS
open Filter Real Scale Bounty.Regular82.Fourier
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem many_regular (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, senders L ≤ n + 3 →
      C * L * log L ≤ n * log L ^ 27 := by
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually (eventually_gt_atTop (0:ℝ)),
      log_power_large 2 (by decide) (2*C), senders_tendsto.eventually (eventually_ge_atTop 6)]
      with L hL he hc ht n hn
  have hn' : senders L ≤ 2*n := by omega
  have hn'' : raw L 24 ≤ 2*(n:ℝ) :=
    (senders_low L).trans (by exact_mod_cast hn')
  calc
    _ ≤ (log L ^ 2 / 2) * L * log L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hc]) hL.le) he.le
    _ = raw L 24 * (log L ^ 27 / 2) := by unfold raw; field_simp
    _ ≤ 2*(n:ℝ) * (log L ^ 27 / 2) := mul_le_mul_of_nonneg_right hn'' (by positivity)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arc_loss_small {ε : ℝ} (hε : 0 < ε) (g : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ d : ℕ, d ≤ g+4 → Arc.loss (senders L) d ≤ ε := by
  let C := 432 * 384^3 + 216 * 64 * ((g+4:ℕ):ℝ)
  filter_upwards [normalizer 1, eventually_ge_atTop (2/ε),
    (tendsto_natCast_atTop_atTop.comp senders_tendsto).eventually (eventually_ge_atTop (2*C/ε)),
    senders_tendsto.eventually (eventually_gt_atTop 0)]
    with L h1 hL ht ht' d hd
  change 2*C/ε ≤ (senders L : ℝ) at ht
  have h2 : (432 * 384^3 + 216 * 64 * (d:ℝ)) / (senders L:ℝ) ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    have h := (div_le_iff₀ hε).mp ht
    unfold C at h
    linarith only [h, show (d:ℝ) ≤ (↑(g+4:ℕ):ℝ) by exact_mod_cast hd]
  have h3 : 5 * √(senders L:ℝ) * (4/5:ℝ)^(senders L) ≤ 1/L := by
    rw [pow_one] at h1
    apply le_trans _ h1
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le _ _))
      (by positivity) (by positivity)
  have h4 : 1/L ≤ ε/2 := by
    have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
    rw [div_le_iff₀ hL']
    linarith only [(div_le_iff₀ hε).mp hL]
  unfold Arc.loss
  linarith only [h2,h3,h4]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem near_uniform {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ (n : ℕ) (R : ℝ), n ≤ senders L → 64*(log L)^27 ≤ R →
      radiusX n (exp (δ*L/50)) (exp (-(δ*L)/2)) (exp (δ*L/50)) (exp (-R)) R ≤
        exp (-(δ*L)/4) := by
  filter_upwards [senders_upper,log_power 1 (100/δ),eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (tendsto_id.const_mul_atTop hδ).eventually (eventually_ge_atTop (20:ℝ))]
    with L ht h hL he hx n R hn hR
  change 20 ≤ δ * L at hx
  have hn' : (n:ℝ) ≤ exp (log L) := by
    rw [exp_log hL]
    exact (show (n:ℝ) ≤ senders L by exact_mod_cast hn).trans ht
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hδ] at h
  have hi : (n:ℝ) ≤ exp (δ * L / 100) := hn'.trans (exp_le_exp.mpr (by linarith only [h]))
  refine near_bound hx hi (exp_pos _).le le_rfl (exp_pos _).le le_rfl (exp_pos _).le
    le_rfl (exp_pos _).le ?_
  apply (mul_le_mul_of_nonneg_right hn' (by positivity)).trans
  rw [← exp_add,← exp_add,Real.exp_le_one_iff]
  linarith only [hR,he,le_self_pow₀ he (by decide : (27:ℕ) ≠ 0)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mid_uniform {A δ D : ℝ} (_hA : 1 ≤ A) (hδ : 0 < δ) (hD : 0 ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ (k n z : ℕ) (R : ℝ), (k:ℝ) ≤ 2*A*L → senders L ≤ n+3 →
      (z:ℝ) ≤ exp (D*L) → 64*(log L)^27 ≤ R →
      radiusY n z (exp (δ*L/50)) (exp (-R)) (exp (-(log L)^27)) R *
        (5 * √(senders L:ℝ))^k ≤ exp (-(δ*L)/4) := by
  let C := 4 + 4*D + δ
  filter_upwards [many_regular C,many_regular (δ+16*A), senders_upper,
    eventually_ge_atTop (5:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop (4:ℝ))]
    with L h1 h2 ht hL he k n z R hk hn hz hR
  have hL' : 0 < L := by linarith only [hL]
  have he' : 1 ≤ log L := by linarith only [he]
  have hs : 4 ≤ (log L)^27 := he.trans (le_self_pow₀ he' (by decide))
  have hC : 0 ≤ C := by unfold C; positivity
  have hi : 4*(1 + D*L + δ*L/50) ≤ n * log L ^ 27 := by
    apply le_trans _ (h1 n hn)
    apply le_trans _ (le_mul_of_one_le_right (mul_nonneg hC hL'.le) he')
    unfold C
    linarith only [hL,mul_pos hδ hL']
  have h3 := mid_bound hs (Nat.cast_nonneg z) hz (exp_pos _).le (X:=δ*L) le_rfl hR
    (exp_pos _).le le_rfl (exp_pos _).le le_rfl hi
  have h4 : 5 * √(senders L:ℝ) ≤ exp (2*log L) := by
    rw [two_mul,exp_add,exp_log hL']
    apply mul_le_mul hL _ (by positivity) hL'.le
    apply le_of_sq_le_sq _ hL'.le
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [ht,hL]
  apply (mul_le_mul h3 (pow_le_pow_left₀ (by positivity) h4 k) (by positivity) (by positivity)).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [h2 n hn,mul_le_mul_of_nonneg_right hk (zero_le_one.trans he'),
    le_mul_of_one_le_right (mul_pos hδ hL').le he']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integrated_uniform {A δ D : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hD : 0 ≤ D)
    (g N : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (k n z d : ℕ) (R P : ℝ),
      (k:ℝ) ≤ 2*A*L → n ≤ senders L → senders L ≤ n+3 → (z:ℝ) ≤ exp (D*L) →
      d ≤ g+4 → 64*(log L)^27 ≤ R → 0 < P → P⁻¹ ≤ exp (δ*L/100) →
      (radiusX n (exp (δ*L/50)) (exp (-(δ*L)/2)) (exp (δ*L/50)) (exp (-R)) R *
        exp ((k:ℝ) * Arc.loss (senders L) d) +
      radiusY n z (exp (δ*L/50)) (exp (-R)) (exp (-(log L)^27)) R *
        (5 * √(senders L:ℝ))^k) / P ≤ 1 / L ^ N := by
  have hA' := zero_lt_one.trans_le hA
  have hε : 0 < δ/(200*A) := by positivity
  filter_upwards [near_uniform hδ,mid_uniform hA hδ hD,arc_loss_small hε g,
    (tendsto_id.const_mul_atTop hδ).eventually (eventually_ge_atTop (20:ℝ)),
    log_power 1 ((8*N)/δ),eventually_gt_atTop (0:ℝ)] with
    L h1 h2 h3 hx h4 hL k n z d R P hk hn hn' hz hd hR hP hP'
  change 20 ≤ δ * L at hx
  have hZ : (k:ℝ) * Arc.loss (senders L) d ≤ δ*L/100 := by
    apply (mul_le_mul_of_nonneg_left (h3 d hd) (Nat.cast_nonneg k)).trans
    apply (mul_le_mul_of_nonneg_right hk hε.le).trans
    exact le_of_eq (by field_simp; norm_num)
  apply (arc_bound hx (h1 n R hn hR) hZ (h2 k n z R hk hn' hz hR) hP hP').trans
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hδ] at h4
  exact exp_poly hL (by linarith only [h4])
end
end Bounty.Regular82.CBS
end SourceCBSArc
