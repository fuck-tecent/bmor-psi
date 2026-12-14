import Mathlib

open Finset Complex
open scoped ComplexConjugate

namespace PolarCyl
noncomputable section

abbrev Pt := ℤ × ℤ

def c (z : Pt) : ℂ := (z.1:ℂ) + (z.2:ℂ) * I
def q (z : Pt) : ℝ := ((z.1^2+z.2^2:ℤ):ℝ)
def U (z : Pt) : ℂ := c z / (‖c z‖:ℂ)
def V (z : Pt) : ℂ := exp (I * (Real.log (q z) : ℂ))

lemma sq (z : Pt) : ‖c z‖^2 = q z := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [c,q,pow_two]

lemma normU {z : Pt} (hz : 0 < q z) : ‖U z‖ = 1 := by
  have h : ‖c z‖ ≠ 0 := by
    rw [← sq] at hz
    exact ne_of_apply_ne (fun x => x^2) (by simpa using hz.ne')
  simp [U,div_self h]

lemma normV (z : Pt) : ‖V z‖ = 1 := Complex.norm_exp_I_mul_ofReal _

lemma logSide (a b Z : ℝ) (ha : Z ≤ a) (hb : b ≤ 2*Z) (hz : 0 < Z) (hb' : 0 < b) :
    Real.log b - Real.log a ≤ 1 := by
  have ha' := hz.trans_le ha
  rw [← Real.log_div hb'.ne' ha'.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hb' ha')).trans
  have : b/a ≤ 2 := (div_le_iff₀ ha').mpr (by linarith)
  linarith

lemma expGap (x y : ℝ) (h : |x-y| ≤ 1) :
    |x-y| ≤ 2 * ‖exp (I*(x:ℂ)) - exp (I*(y:ℂ))‖ := by
  have he : exp (I*(x:ℂ)) - exp (I*(y:ℂ)) =
      (exp (I*((x-y:ℝ):ℂ)) - 1) * exp (I*(y:ℂ)) := by
    rw [sub_mul,one_mul,← Complex.exp_add,Complex.ofReal_sub]
    ring_nf
  rw [he,norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh := Real.mul_abs_le_abs_sin (x := (x-y)/2) (by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [Real.pi_gt_three])
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  have ht : 1/2 ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ |x-y|/2 by positivity)]

lemma rootSide (a b L : ℝ) (ha : 0 < a) (hb : 0 < b) (hL : a ≤ 2*L) :
    a-b ≤ 2*L * |Real.log (a^2) - Real.log (b^2)| := by
  have e := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at e
  have f : Real.log b - Real.log a + 1 ≤ b / a := by linarith
  have g := (le_div_iff₀ ha).mp f
  rw [Real.log_pow,Real.log_pow]
  push_cast
  have e' : Real.log a - Real.log b ≤ |2 * Real.log a - 2 * Real.log b| := by
    linarith [abs_nonneg (2*Real.log a-2*Real.log b),le_abs_self (2*Real.log a-2*Real.log b)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hL (abs_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left e' ha.le)
  linarith

lemma geom (Z L : ℝ) (hZ : 0 < Z) (hL : Z ≤ L^2) (hl : 0 ≤ L)
    (z w : Pt) (hz : Z ≤ q z ∧ q z ≤ 2*Z) (hw : Z ≤ q w ∧ q w ≤ 2*Z) :
    ‖c z - c w‖ ≤ 2*L * ‖U z - U w‖ + 4*L * ‖V z - V w‖ := by
  have a := hZ.trans_le hz.1
  have b := hZ.trans_le hw.1
  have hab : |Real.log (q z) - Real.log (q w)| ≤ 1 := by
    rw [abs_sub_le_iff]
    exact ⟨logSide _ _ _ hw.1 hz.2 hZ a,logSide _ _ _ hz.1 hw.2 hZ b⟩
  have hnorm (u : Pt) (hu : Z ≤ q u ∧ q u ≤ 2*Z) : 0 < ‖c u‖ ∧ ‖c u‖ ≤ 2*L := by
    constructor <;> nlinarith [sq u,hu.1,hu.2,norm_nonneg (c u)]
  obtain ⟨hzp,hzu⟩ := hnorm z hz
  obtain ⟨hwp,hwu⟩ := hnorm w hw
  have he : |‖c z‖-‖c w‖| ≤ 2*L * |Real.log (q z) - Real.log (q w)| := by
    rw [abs_sub_le_iff,← sq z,← sq w]
    constructor
    · exact rootSide _ _ _ hzp hwp hzu
    rw [abs_sub_comm (Real.log _)]
    exact rootSide _ _ _ hwp hzp hwu
  have h1 : (‖c z‖:ℂ)*U z = c z := by
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hzp.ne')
  have h2 : (‖c w‖:ℂ)*U w = c w := by
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hwp.ne')
  have hid : c z - c w = (‖c z‖:ℂ)*(U z-U w) + ((‖c z‖-‖c w‖:ℝ):ℂ)*U w := by
    rw [Complex.ofReal_sub]
    linear_combination -h1+h2
  rw [hid]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),normU b,mul_one]
  apply add_le_add (mul_le_mul_of_nonneg_right hzu (norm_nonneg _))
  apply he.trans
  have e := mul_le_mul_of_nonneg_left (expGap _ _ hab) (show 0 ≤ 2*L by positivity)
  unfold V
  linarith

end
end PolarCyl

open Finset Complex
open scoped ComplexConjugate

namespace PolarCyl
noncomputable section

def wt (x : ℤ) : ℝ := 1 / (1+|(x:ℝ)|)^2
def Wt (x : ℤ × ℤ) := wt x.1 * wt x.2
def total : ℝ := ∑' z : ℤ × ℤ, Wt z

lemma wt_pos (x : ℤ) : 0 < wt x := by unfold wt; positivity
lemma Wt_pos (x : ℤ × ℤ) : 0 < Wt x := mul_pos (wt_pos x.1) (wt_pos x.2)

lemma total_bound (s : Finset (ℤ × ℤ)) (z : ℤ × ℤ) :
    ∑ w ∈ s, Wt (z - w) ≤ total := by
  have h₀ := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have h : Summable wt := by
    apply Summable.of_nat_of_neg <;> simpa [wt, add_comm] using h₀
  have g : Summable Wt :=
    h.mul_of_nonneg h (fun i => (wt_pos i).le) (fun i => (wt_pos i).le)
  let e := Equiv.subLeft z
  rw [total,← e.tsum_eq Wt]
  exact (g.comp_injective e.injective).sum_le_tsum _ (fun w _ => (Wt_pos (z-w)).le)

lemma total_pos : 0 < total := by
  have h := total_bound {0} 0
  simp only [sum_singleton, sub_zero] at h
  exact (Wt_pos _).trans_le h

lemma Wt_symm (z w : ℤ × ℤ) : Wt (z-w) = Wt (w-z) := by
  simp [Wt,wt,abs_sub_comm]

lemma schur (s : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℝ) :
    (∑ z ∈ s, ∑ w ∈ s, b z * b w * Wt (z-w)) ≤ total * ∑ z ∈ s, (b z)^2 := by
  let D := ∑ z ∈ s, ∑ w ∈ s, (b z)^2 * Wt (z-w)
  have h : D ≤ total * ∑ z ∈ s, (b z)^2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro z _
    rw [← Finset.mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_right (total_bound s z) (sq_nonneg _)
  have g : (∑ z ∈ s, ∑ w ∈ s, (b w)^2 * Wt (z-w)) = D := by
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro w _
    rw [Wt_symm w z]
  apply le_trans _ h
  have f : 2*(∑ z ∈ s, ∑ w ∈ s, b z * b w * Wt (z-w)) ≤
      D + ∑ z ∈ s, ∑ w ∈ s, (b w)^2 * Wt (z-w) := by
    unfold D
    rw [Finset.mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    rw [Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro w _
    nlinarith [mul_nonneg (sq_nonneg (b z-b w)) (Wt_pos (z-w)).le]
  rw [g] at f
  linarith

end
end PolarCyl

open Finset Complex
open scoped ComplexConjugate

namespace PolarCyl
noncomputable section

def K (L : ℕ) (u v : ℂ) := ∑ j : Fin L, (u*conj v)^j.val

lemma Kspec (L : ℕ) (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖K L u v‖ ≤ L ∧ ‖K L u v‖ * ‖u-v‖ ≤ 2 := by
  have hh : ‖u*conj v‖ = 1 := by rw [norm_mul,norm_conj,hu,hv,one_mul]
  constructor
  · have e : ∀ j ∈ (univ : Finset (Fin L)), ‖(u*conj v)^j.val‖ ≤ 1 := by
      intro j _
      rw [norm_pow,hh,one_pow]
    exact (norm_sum_le_of_le _ e).trans (by simp)
  have e : ‖u-v‖ = ‖u*conj v - 1‖ := by
    rw [← mul_one ‖u-v‖,← hv,← norm_conj v,← norm_mul,sub_mul,mul_conj,normSq_eq_norm_sq,
      hv,one_pow,Complex.ofReal_one]
  rw [K,Fin.sum_univ_eq_sum_range (fun j => (u*conj v)^j),e,← norm_mul,geom_sum_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_pow,hh,one_pow,norm_one]
  norm_num

lemma per_bound (L X Y u v D : ℝ)
    (hl : 0 ≤ L) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hxl : X ≤ L) (hyl : Y ≤ L)
    (hu : X*u ≤ 2) (hv : Y*v ≤ 2) (hd : D ≤ 2*L*u + 4*L*v) :
    X*Y*(1 + D) ≤ 13*L^2 := by
  calc
    _ ≤ X*Y*(1 + (2*L*u + 4*L*v)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) (by positivity)
    _ = X*Y + 2*L*Y*(X*u) + 4*L*X*(Y*v) := by ring
    _ ≤ L*L + 2*L*L*2 + 4*L*L*2 := by
      apply add_le_add
      · apply add_le_add (mul_le_mul hxl hyl hy hl)
        apply le_trans (mul_le_mul_of_nonneg_left hu (by positivity))
        gcongr
      apply le_trans (mul_le_mul_of_nonneg_left hv (by positivity))
      gcongr
    _ = _ := by ring

lemma kernel_bound (L : ℕ) (Z : ℝ) (hZ : 0 < Z) (hL : Z ≤ (L:ℝ)^2)
    (z w : Pt) (hz : Z ≤ q z ∧ q z ≤ 2*Z) (hw : Z ≤ q w ∧ q w ≤ 2*Z) :
    ‖(K L (U z) (U w) * K L (V z) (V w))^4‖ ≤
      (13 * (L:ℝ)^2)^4 * Wt (z-w) := by
  let p := ‖K L (U z) (U w)‖ * ‖K L (V z) (V w)‖
  have hp : 0 ≤ p := by unfold p; positivity
  have a := Kspec L (U z) (U w) (normU (hZ.trans_le hz.1)) (normU (hZ.trans_le hw.1))
  have b := Kspec L (V z) (V w) (normV z) (normV w)
  have h : p * (1 + ‖c z-c w‖) ≤ 13*(L:ℝ)^2 :=
    per_bound _ _ _ _ _ _ (Nat.cast_nonneg _) (norm_nonneg _) (norm_nonneg _)
      a.1 b.1 a.2 b.2 (geom Z _ hZ hL (Nat.cast_nonneg L) z w hz hw)
  have h1 : |((z-w).1:ℝ)| ≤ ‖c z-c w‖ := by
    simpa [c] using Complex.abs_re_le_norm (c z - c w)
  have h2 : |((z-w).2:ℝ)| ≤ ‖c z-c w‖ := by
    simpa [c] using Complex.abs_im_le_norm (c z - c w)
  rw [norm_pow,norm_mul]
  let a1 := 1+|((z-w).1:ℝ)|
  let a2 := 1+|((z-w).2:ℝ)|
  change p^4 ≤ (13*(L:ℝ)^2)^4 * (1/a1^2 * (1/a2^2))
  rw [div_mul_div_comm,one_mul,← mul_div_assoc,mul_one,le_div_iff₀ (by unfold a1 a2; positivity)]
  calc
    _ ≤ p^4 * ((1+‖c z-c w‖)^2 * (1+‖c z-c w‖)^2) := by unfold a1 a2; gcongr
    _ = (p*(1+‖c z-c w‖))^4 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h 4

end
end PolarCyl

open Finset Complex
open scoped ComplexConjugate

namespace PolarCyl
noncomputable section

abbrev Moves (L : ℕ) := Fin 4 → Fin L × Fin L

def sh1 {L : ℕ} (σ : Moves L) : ℕ := ∑ i : Fin 4, (σ i).1.val
def sh2 {L : ℕ} (σ : Moves L) : ℕ := ∑ i : Fin 4, (σ i).2.val

def T {L : ℕ} (σ : Moves L) (z : Pt) : ℂ :=
  ∏ i : Fin 4, U z ^ (σ i).1.val * V z ^ (σ i).2.val

lemma Tpow {L : ℕ} (σ : Moves L) (z : Pt) :
    T σ z = U z ^ sh1 σ * V z ^ sh2 σ := by
  rw [T, sh1,sh2,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum]

lemma Tshifts (L : ℕ) (z w : Pt) :
    (∑ σ : Moves L, T σ z * conj (T σ w)) =
      (K L (U z) (U w)*K L (V z) (V w))^4 := by
  let f : Fin 4 → (Fin L × Fin L) → ℂ := fun _ j =>
    (U z * conj (U w))^j.1.val * (V z * conj (V w))^j.2.val
  have h1 (i : Fin 4) : (∑ j : Fin L × Fin L, f i j) =
      K L (U z) (U w)*K L (V z) (V w) := by
    rw [Fintype.sum_prod_type,K,K,Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
  calc
    _ = ∑ σ : Moves L, ∏ i : Fin 4, f i (σ i) := by
      apply sum_congr rfl
      intro σ _
      rw [T,T,map_prod,← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      simp only [f,map_mul,map_pow,mul_pow]
      ring
    _ = ∏ i : Fin 4, ∑ j : Fin L × Fin L, f i j := (Fintype.prod_sum f).symm
    _ = _ := by simp [h1]

lemma Texact (L : ℕ) (s : Finset Pt) (b : Pt → ℂ) :
    ((∑ σ : Moves L, ‖∑ z ∈ s, b z * T σ z‖^2 : ℝ) : ℂ) =
    ∑ z ∈ s, ∑ w ∈ s, (b z * conj (b w)) *
      (K L (U z) (U w)*K L (V z) (V w))^4 := by
  simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,map_sum,map_mul,
    Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [← Tshifts, Finset.mul_sum]
  apply sum_congr rfl
  intro σ _
  ring

lemma Tbound (L : ℕ) (Z : ℝ) (hZ : 0 < Z) (hL : Z ≤ (L:ℝ)^2)
    (s : Finset Pt) (hs : ∀ z ∈ s, Z ≤ q z ∧ q z ≤ 2*Z) (b : Pt → ℂ) :
    (∑ σ : Moves L, ‖∑ z ∈ s, b z * T σ z‖^2) ≤
      (13 * (L:ℝ)^2)^4 * (total * ∑ z ∈ s, ‖b z‖^2) := by
  rw [← Real.norm_of_nonneg (show 0 ≤ ∑ σ : Moves L, ‖∑ z ∈ s, b z * T σ z‖^2 by positivity),
    ← Complex.norm_real,Texact]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (schur s (fun z => ‖b z‖)) (by positivity))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro z hz
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro w hw
  rw [norm_mul,norm_mul,norm_conj]
  apply le_trans (mul_le_mul_of_nonneg_left (kernel_bound L Z hZ hL z w (hs z hz) (hs w hw))
    (by positivity))
  exact le_of_eq (by ring)

end
end PolarCyl

open Finset Complex
open scoped ComplexConjugate

namespace PolarCyl
noncomputable section

lemma cover_one (L M : ℕ) (A : ℝ) (hA : 0 ≤ A) (f : ℤ → ℝ → ℝ)
    (hc : ∀ m, Continuous (f m)) (hn : ∀ m t, 0 ≤ f m t)
    (σ : Moves L) :
    (∑ m ∈ Icc (-(M:ℤ)) (M:ℤ), ∫ t in -A..A, f m t) ≤
    ∑ m ∈ Icc (-(M:ℤ)-4*(L:ℤ)) (M:ℤ),
      ∫ t in (-A-4*(L:ℝ))..A, f (m + sh1 σ) (t + sh2 σ) := by
  have h1 : sh1 σ ≤ 4 * L := by
    simpa [sh1] using sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => (σ i).1.isLt.le)
  have h2 : (sh2 σ : ℝ) ≤ 4 * (L:ℝ) := by
    have e : sh2 σ ≤ 4*L := by
      simpa [sh2] using sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => (σ i).2.isLt.le)
    exact_mod_cast e
  apply sum_le_sum_of_injOn (fun m => m - (sh1 σ:ℤ))
  · intro m _ m' _ he
    exact sub_left_injective he
  · intro m hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    rw [mem_Icc] at hk ⊢
    omega
  · intro m _
    rw [sub_add_cancel,intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by simp) (Filter.Eventually.of_forall (hn m)) ((hc m).intervalIntegrable _ _)
  intro m _ _
  exact intervalIntegral.integral_nonneg_of_forall (by linarith [Nat.cast_nonneg (α:=ℝ) L])
    (fun _ => hn _ _)

lemma cover (L M : ℕ) (A C : ℝ) (hL : 1 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (f : ℤ → ℝ → ℝ) (hc : ∀ m, Continuous (f m)) (hn : ∀ m t, 0 ≤ f m t)
    (h : ∀ m t, (∑ σ : Moves L, f (m + sh1 σ) (t + sh2 σ)) ≤ (L:ℝ)^8*C) :
    (∑ m ∈ Icc (-(M:ℤ)) (M:ℤ), ∫ t in -A..A, f m t) ≤
      20*((M:ℝ)+L)*(A+L)*C := by
  let S := Icc (-(M:ℤ)-4*(L:ℤ)) (M:ℤ)
  let B := -A-4*(L:ℝ)
  have hB : B ≤ A := by unfold B; linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hcard : (S.card:ℝ) ≤ 5*((M:ℝ)+L) := by
    suffices S.card ≤ 5*(M+L) by exact_mod_cast this
    unfold S
    rw [Int.card_Icc]
    omega
  let g (m : ℤ) (σ : Moves L) (t : ℝ) := f (m + sh1 σ) (t + sh2 σ)
  have hg (m : ℤ) (σ : Moves L) : Continuous (g m σ) :=
    (hc _).comp (continuous_id.add continuous_const)
  have e (m : ℤ) :
      (∑ σ : Moves L, ∫ t in B..A, g m σ t) ≤ (A-B) * ((L:ℝ)^8*C) := by
    rw [← intervalIntegral.integral_finsetSum (f := g m) (fun σ _ => (hg m σ).intervalIntegrable _ _)]
    have hh : Continuous (fun t => ∑ σ : Moves L, g m σ t) :=
      continuous_finsetSum _ (fun σ _ => hg m σ)
    have hh' := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (g := fun _ => (L:ℝ)^8*C) hB (hh.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun t _ => h m t)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hh'
  have hL' : 0 < (L:ℝ) := by positivity
  have moves : ((univ : Finset (Moves L)).card : ℝ) = (L:ℝ)^8 := by
    simp [Moves]
    ring
  apply le_of_mul_le_mul_left _ (pow_pos hL' 8)
  calc
    _ = ∑ _σ : Moves L, (∑ m ∈ Icc (-(M:ℤ)) (M:ℤ), ∫ t in -A..A, f m t) := by
      rw [sum_const, nsmul_eq_mul,moves]
    _ ≤ ∑ σ : Moves L, ∑ m ∈ S, ∫ t in B..A, g m σ t :=
      sum_le_sum (fun σ _ => cover_one L M A hA f hc hn σ)
    _ ≤ ∑ _m ∈ S, (A-B)*((L:ℝ)^8*C) := by
      rw [sum_comm]
      exact sum_le_sum (fun m _ => e m)
    _ = (S.card:ℝ)*((A-B)*((L:ℝ)^8*C)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (5*((M:ℝ)+L))*((4*(A+L))*((L:ℝ)^8*C)) := by
      have hAB : A-B ≤ 4*(A+L) := by unfold B; linarith
      gcongr
    _ = _ := by ring

end
end PolarCyl

open Finset Complex
open scoped ComplexConjugate

namespace PolarCyl
noncomputable section

def b (a : Pt → ℂ) (m : ℤ) (t : ℝ) (z : Pt) :=
  a z * U z ^ m * exp (((t*Real.log (q z):ℝ):ℂ)*I)

def F (s : Finset Pt) (a : Pt → ℂ) (m : ℤ) (t : ℝ) :=
  ‖∑ z ∈ s, b a m t z‖^2

lemma bnorm (a : Pt → ℂ) (m : ℤ) (t : ℝ) (z : Pt) (hz : 0 < q z) :
    ‖b a m t z‖ = ‖a z‖ := by
  rw [b,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I, norm_zpow, normU hz,one_zpow,mul_one,mul_one]

lemma bshift {L : ℕ} (a : Pt → ℂ) (m : ℤ) (t : ℝ) (z : Pt) (hz : 0 < q z) (σ : Moves L) :
    b a (m + sh1 σ) (t + sh2 σ) z = b a m t z * T σ z := by
  have hu : U z ≠ 0 := norm_pos_iff.mp (by rw [normU hz];norm_num)
  rw [b,b,Tpow,V,zpow_add₀ hu,zpow_natCast,← Complex.exp_nat_mul]
  have e : ((((t+(sh2 σ:ℝ))*Real.log (q z):ℝ):ℂ)*I) =
      (((t*Real.log (q z):ℝ):ℂ)*I) + (sh2 σ:ℂ)*(I*(Real.log (q z):ℂ)) := by
    push_cast
    ring
  rw [e,Complex.exp_add]
  ring

lemma shifts (L : ℕ) (Z : ℝ) (hZ : 0 < Z) (hL : Z ≤ (L:ℝ)^2)
    (s : Finset Pt) (hs : ∀ z ∈ s, Z ≤ q z ∧ q z ≤ 2*Z) (a : Pt → ℂ) (m : ℤ) (t : ℝ) :
    (∑ σ : Moves L, F s a (m + sh1 σ) (t + sh2 σ)) ≤
      (L:ℝ)^8 * (13^4 * (total * ∑ z ∈ s, ‖a z‖^2)) := by
  have e : ∑ z ∈ s, ‖b a m t z‖^2 = ∑ z ∈ s, ‖a z‖^2 := by
    apply sum_congr rfl
    intro z hz
    rw [bnorm _ _ _ _ (hZ.trans_le (hs z hz).1)]
  calc
    _ = ∑ σ : Moves L, ‖∑ z ∈ s, b a m t z * T σ z‖^2 := by
      apply sum_congr rfl
      intro σ _
      unfold F
      congr 2
      apply sum_congr rfl
      intro z hz
      exact bshift _ _ _ _ (hZ.trans_le (hs z hz).1) _
    _ ≤ _ := (Tbound L Z hZ hL s hs (b a m t)).trans (by rw [e]; exact le_of_eq (by ring))

end
end PolarCyl

open Finset Complex
open scoped ComplexConjugate

namespace PolarCyl
noncomputable section

lemma finish (Z M : ℕ) (A : ℝ) (a : Pt → ℂ) (hZ : 1 ≤ Z) (hA : 0 ≤ A)
    (s : Finset Pt) (hs : ∀ z ∈ s, (Z:ℝ) ≤ q z ∧ q z ≤ 2*Z) :
    (∑ m ∈ Icc (-(M:ℤ)) (M:ℤ), ∫ t in -A..A, F s a m t) ≤
      (80*13^4*total)*((M:ℝ) + Real.sqrt Z) * (A + Real.sqrt Z) * (∑ z ∈ s, ‖a z‖^2) := by
  let L := ⌊Real.sqrt Z⌋₊ + 1
  have hl : 1 ≤ L := Nat.succ_pos _
  have hZ' : (1:ℝ) ≤ Z := by exact_mod_cast hZ
  have hz : (0:ℝ) < Z := by linarith
  have hh : 1 ≤ Real.sqrt Z := Real.one_le_sqrt.mpr hZ'
  have hu : (L:ℝ) ≤ 2*Real.sqrt Z := by
    unfold L
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ Real.sqrt Z by positivity)]
  have hL : (Z:ℝ) ≤ (L:ℝ)^2 := by
    have he : Real.sqrt Z ≤ (L:ℝ) := by
      unfold L
      rw [Nat.cast_add,Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    simpa only [Real.sq_sqrt hz.le] using pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
  have hc (m : ℤ) : Continuous (F s a m) := by
    unfold F b
    fun_prop
  have hn (m : ℤ) (t : ℝ) : 0 ≤ F s a m t := sq_nonneg _
  have ht := total_pos
  apply le_trans (cover L M A (13^4 * (total * ∑ z ∈ s, ‖a z‖^2)) hl hA (by positivity)
    (F s a) hc hn (shifts L Z hz hL s hs a))
  calc
    _ ≤ 20*(2*((M:ℝ)+Real.sqrt Z))*(2*(A+Real.sqrt Z)) *
        (13^4 * (total * ∑ z ∈ s, ‖a z‖^2)) := by
      have h1 : (M:ℝ)+L ≤ 2*((M:ℝ)+Real.sqrt Z) := by linarith [Nat.cast_nonneg (α:=ℝ) M]
      have h2 : A+L ≤ 2*(A+Real.sqrt Z) := by linarith
      gcongr
    _ = _ := by ring

end
end PolarCyl


open PolarCyl

theorem Conjectures.Goldbach.Ms04PolarCylinderArchimedeanHybridLargeSieve : (
letI := Classical.propDecidable;
∃ C_ms : ℝ, 0 < C_ms ∧
  ∀ (Z M : ℕ) (T : ℝ) (a : ℤ × ℤ → ℂ),
    1 ≤ Z → 0 ≤ T →
    let B_rad : ℤ := 2 * (Z : ℤ)
    let S_ann : Finset (ℤ × ℤ) :=
      ((Finset.Icc (-B_rad) B_rad) ×ˢ (Finset.Icc (-B_rad) B_rad)).filter
        (fun z => (Z : ℤ) ≤ z.1 ^ 2 + z.2 ^ 2 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ 2 * (Z : ℤ))
    ((Finset.Icc (-(M : ℤ)) (M : ℤ)).sum (fun m : ℤ =>
      intervalIntegral (fun t : ℝ =>
        ‖S_ann.sum (fun z =>
          let zc : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
          a z * ((zc / (‖zc‖ : ℂ)) ^ m) *
            Complex.exp (((t * Real.log ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I))‖ ^ 2)
        (-T) T MeasureTheory.volume)) ≤
      C_ms * ((M : ℝ) + Real.sqrt (Z : ℝ)) * (T + Real.sqrt (Z : ℝ)) *
        (S_ann.sum (fun z => ‖a z‖ ^ 2))
) := by
  refine ⟨80*13^4*total,by have := total_pos; positivity,?_⟩
  intro Z M T a hZ hT B S
  have hs (z : Pt) (hz : z ∈ S) : (Z:ℝ) ≤ q z ∧ q z ≤ 2*Z := by
    obtain ⟨_,h1,h2⟩ := (@Finset.mem_filter Pt _ (fun _ => Classical.propDecidable _) _ z).mp hz
    unfold q
    constructor
    · exact_mod_cast h1
    exact_mod_cast h2
  exact finish Z M T a hZ hT S hs



