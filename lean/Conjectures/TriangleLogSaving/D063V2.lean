import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Band063
open Finset MeasureTheory
noncomputable section

def length (j : ℕ) := (2:ℝ)^j
def shape (j : ℕ) : ℝ := ((j:ℝ)+1)^2 / length j
def mass (j : ℕ) : ℝ := length j * ((j:ℝ)+1)^2
def decay (j k : ℕ) : ℝ := 16/(length j ^ 2 * length k ^ 2)

theorem ge (j : ℕ) : 1 ≤ length j := one_le_pow₀ (by norm_num)
theorem pos (j : ℕ) : 0 < length j := zero_lt_one.trans_le (ge j)
theorem up {j k : ℕ} (h : j ≤ k) : length j ≤ length k := pow_le_pow_right₀ (by norm_num) h

theorem budget (J : ℕ) : (∑ j : Fin J, shape j.val) ≤ 12 := by
  let f : ℕ → ℝ := fun j => -((2*(j:ℝ)^2+8*(j:ℝ)+12)/length j)
  rw [Fin.sum_univ_eq_sum_range shape]
  calc
    _ = ∑ j ∈ range J, (f (j+1)-f j) := by
      refine sum_congr rfl fun j _ => ?_
      unfold shape f length
      rw [Nat.cast_add,Nat.cast_one,pow_succ]
      field_simp
      ring
    _ = f J-f 0 := sum_range_sub _ _
    _ ≤ _ := by
      have h : f J ≤ 0 := by unfold f length; exact neg_nonpos.mpr (by positivity)
      rw [show f 0 = -12 by norm_num [f,length]]
      linarith

theorem split_one {j k : ℕ} (h : j+2 ≤ k) {x y : ℝ}
    (hx : x < length (j+1)) (hy : length k ≤ y) :
    length j ^ 2 * length k ^ 2 ≤ 16*(1+|x-y|)^4 := by
  have h1 : 2*length (j+1) ≤ length k := by
    simpa only [length,pow_succ'] using up h
  have h2 : length k ≤ 2*(1+|x-y|) := by linarith [neg_le_abs (x-y)]
  have h3 : length j ≤ 2*(1+|x-y|) := (up (by omega : j ≤ k)).trans h2
  have hj := pos j
  have hk := pos k
  calc
    _ ≤ (2*(1+|x-y|))^2 * (2*(1+|x-y|))^2 := by gcongr
    _ = _ := by ring

theorem split_bound {j k : ℕ} (h : j+2 ≤ k ∨ k+2 ≤ j) {x y : ℝ}
    (hx : length j ≤ x ∧ x < length (j+1)) (hy : length k ≤ y ∧ y < length (k+1))
    {B : ℝ} (hb : 0 < B) :
    B/(1+|x-y|)^4 ≤ B*decay j k := by
  have hj := pos j
  have hk := pos k
  rw [decay,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  rcases h with h|h
  · exact split_one h hx.2 hy.1
  · rw [mul_comm (length j ^ 2),abs_sub_comm]
    exact split_one h hy.2 hx.1

theorem exact_cost (A B : ℝ) (j k : ℕ) :
    A * mass j * (A * mass k) * (B * decay j k) = (16*B*A^2)*shape j*shape k := by
  have hj := pos j
  have hk := pos k
  unfold mass decay shape
  field_simp

theorem adjacency {J : ℕ} (j : Fin J) :
    (univ.filter (fun k : Fin J => ¬ (j.val+2 ≤ k.val ∨ k.val+2 ≤ j.val))).card ≤ 3 := by
  refine le_trans (b:=(range 3).card) ?_ (by simp)
  apply card_le_card_of_injOn (fun k => k.val+1-j.val)
  · intro k hk
    have h := (mem_filter.mp hk).2
    exact mem_range.mpr (by dsimp; omega)
  · intro k hk m hm hkm
    have h := (mem_filter.mp hk).2
    have h' := (mem_filter.mp hm).2
    apply Fin.ext
    dsimp at hkm
    omega

theorem near_sum {J : ℕ} (F : Fin J → ℝ) (hf : ∀ j, 0 ≤ F j) :
    (∑ j : Fin J, ∑ k : Fin J,
      if j.val+2 ≤ k.val ∨ k.val+2 ≤ j.val then 0 else (F j+F k)/2) ≤
        3 * ∑ j, F j := by
  let A (j k : Fin J) := if ¬ (j.val+2 ≤ k.val ∨ k.val+2 ≤ j.val) then F j else 0
  have h (j : Fin J) : ∑ k, A j k ≤ 3 * F j := by
    unfold A
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast adjacency j) (hf j)
  have hu : (∑ j, ∑ k, A j k) ≤ 3*∑ j, F j := by
    rw [mul_sum]; exact sum_le_sum fun j _ => h j
  calc
    _ = ∑ j, ∑ k, (A j k + A k j)/2 := by
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      unfold A
      simp only [ite_not,or_comm]
      split <;> simp
    _ = ((∑ j, ∑ k, A j k)+(∑ k, ∑ j, A k j))/2 := by
      simp_rw [← sum_div,sum_add_distrib]
      rw [sum_comm (f:=fun j k => A k j)]
    _ ≤ _ := by linarith
end
end Band063

namespace Band063
open Finset MeasureTheory
noncomputable section

def gram (χ : ℝ → ℝ) (f g : ℝ → ℂ) :=
  ‖∫ t : ℝ, (χ t:ℂ) * f t * star (g t)‖
def energy (χ : ℝ → ℝ) (f : ℝ → ℂ) := ∫ t : ℝ, χ t * ‖f t‖^2

theorem pair_int {χ : ℝ → ℝ} (hc : Continuous χ) (hs : HasCompactSupport χ)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun t => (χ t:ℂ) * f t * star (g t)) := by
  have h : HasCompactSupport (fun t => (χ t:ℂ)) := hs.comp_left (show Complex.ofReal 0 = 0 by simp)
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
    ((h.mul_right (f':=f)).mul_right (f':=fun t => star (g t)))

theorem square_int {χ : ℝ → ℝ} (hc : Continuous χ) (hs : HasCompactSupport χ)
    {f : ℝ → ℂ} (hf : Continuous f) : Integrable (fun t => χ t * ‖f t‖^2) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (hs.mul_right (f':=fun t => ‖f t‖^2))

theorem pair_est {χ : ℝ → ℝ} (hc : Continuous χ) (hs : HasCompactSupport χ)
    (hn : ∀ t, 0 ≤ χ t) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    gram χ f g ≤ (energy χ f + energy χ g)/2 := by
  have h1 := square_int hc hs hf
  have h2 := square_int hc hs hg
  unfold gram energy
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_add h1 h2,←integral_div]
  apply integral_mono (pair_int hc hs hf hg).norm ((h1.add h2).div_const _)
  intro t
  simp only [Pi.add_apply, norm_mul,norm_star,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (hn t)]
  linarith only [mul_nonneg (hn t) (sq_nonneg (‖f t‖-‖g t‖))]

theorem diagonal (χ : ℝ → ℝ) (f : ℝ → ℂ) : energy χ f ≤ gram χ f f := by
  have h (t : ℝ) : (χ t:ℂ)*f t * star (f t) = ((χ t * ‖f t‖^2:ℝ):ℂ) := by
    rw [mul_assoc,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul]
  unfold energy gram
  simp_rw [h]
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs]
  exact le_abs_self _

theorem expand {χ : ℝ → ℝ} (hc : Continuous χ) (hs : HasCompactSupport χ)
    {J : ℕ} {P : Fin J → ℝ → ℂ} (hp : ∀ j, Continuous (P j)) :
    energy χ (fun t => ∑ j, P j t) ≤ ∑ j, ∑ k, gram χ (P j) (P k) := by
  refine (diagonal _ _).trans ?_
  have h (t : ℝ) : (χ t:ℂ)*(∑ j, P j t)*star (∑ k, P k t) =
      ∑ j, ∑ k, (χ t:ℂ)*P j t*star (P k t) := by
    rw [star_sum]
    conv_lhs => lhs;rw [mul_sum]
    rw [sum_mul]
    exact sum_congr rfl fun j _ => mul_sum _ _ _
  unfold gram
  simp_rw [h]
  rw [integral_finsetSum univ (fun j _ =>
    integrable_finsetSum univ fun k _ => pair_int hc hs (hp j) (hp k))]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [integral_finsetSum univ (fun k _ => pair_int hc hs (hp j) (hp k))]
  exact norm_sum_le _ _

theorem cover {χ : ℝ → ℝ} (hc : Continuous χ) (hs : HasCompactSupport χ)
    (hn : ∀ t, 0 ≤ χ t) (hl : ∀ t ∈ Set.Icc (0:ℝ) (Real.log 2), 1 ≤ χ t)
    {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ t in Set.Icc (0:ℝ) (Real.log 2), ‖f t‖^2) ≤ energy χ f := by
  have hi := square_int hc hs hf
  refine le_trans ?_ (setIntegral_le_integral (s:=Set.Icc (0:ℝ) (Real.log 2))
    hi (Filter.Eventually.of_forall fun t => mul_nonneg (hn t) (sq_nonneg _)))
  exact setIntegral_mono_on ((hf.norm.pow 2).integrableOn_Icc) hi.integrableOn measurableSet_Icc
    fun t ht => le_mul_of_one_le_left (sq_nonneg _) (hl t ht)

theorem account {χ : ℝ → ℝ} (hc : Continuous χ) (hs : HasCompactSupport χ)
    (hn : ∀ t, 0 ≤ χ t) (hl : ∀ t ∈ Set.Icc (0:ℝ) (Real.log 2), 1 ≤ χ t)
    {J : ℕ} {P : Fin J → ℝ → ℂ} (hp : ∀ j, Continuous (P j))
    {C : ℝ} (hfar : (∑ j, ∑ k, if j.val+2 ≤ k.val ∨ k.val+2 ≤ j.val then
      gram χ (P j) (P k) else 0) ≤ C) :
    (∫ t in Set.Icc (0:ℝ) (Real.log 2), ‖∑ j, P j t‖^2) ≤
      C+3*(∑ j,energy χ (P j)) := by
  have hf : Continuous (fun t => ∑ j, P j t) := continuous_finsetSum _ (fun j _ => hp j)
  refine (cover hc hs hn hl hf).trans ((expand hc hs hp).trans ?_)
  have hnear := near_sum (fun j => energy χ (P j))
    (fun j => integral_nonneg fun t => mul_nonneg (hn t) (sq_nonneg _))
  refine le_trans ?_ (add_le_add hfar hnear)
  rw [←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [←sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  split
  · simp
  · rw [zero_add]; exact pair_est hc hs hn (hp j) (hp k)
end
end Band063

namespace Band063
open Finset MeasureTheory
noncomputable section

def wave (y : ℝ) := Complex.exp (Complex.I * (y:ℂ))
def poly {N : ℕ} (v : Fin N → ℝ) (c : Fin N → ℂ) (t : ℝ) :=
    ∑ i, c i * wave (v i*t)
def hat (χ : ℝ → ℝ) (y : ℝ) := ∫ t : ℝ, (χ t:ℂ)*wave (y*t)

theorem wave_diff (x y t : ℝ) :
    wave (x*t)*star (wave (y*t)) = wave ((x-y)*t) := by
  unfold wave
  rw [Complex.star_def,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    ←Complex.exp_add,sub_mul,Complex.ofReal_sub]
  congr 1
  ring

theorem decomposition {M N : ℕ} (v : Fin M → ℝ) (w : Fin N → ℝ)
    (c : Fin M → ℂ) (d : Fin N → ℂ) (χ : ℝ → ℝ) (t : ℝ) :
    (χ t:ℂ) * poly v c t * star (poly w d t) =
      ∑ i, ∑ l, (c i*star (d l))*((χ t:ℂ)*wave ((v i-w l)*t)) := by
  unfold poly
  rw [star_sum]
  conv_lhs => lhs;rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [star_mul,←wave_diff]
  ring

theorem pair_major {M N : ℕ} (v : Fin M → ℝ) (w : Fin N → ℝ)
    (c : Fin M → ℂ) (d : Fin N → ℂ) {χ : ℝ → ℝ} (hc : Continuous χ) (hs : HasCompactSupport χ)
    {D : ℝ} (hd : ∀ i l, ‖hat χ (v i-w l)‖ ≤ D) :
    gram χ (poly v c) (poly w d) ≤ (∑ i, ‖c i‖) * (∑ l, ‖d l‖) * D := by
  let H := fun (i : Fin M) (l : Fin N) (t : ℝ) =>
    (c i*star (d l))*((χ t:ℂ)*wave ((v i-w l)*t))
  have hi (i l) : Integrable (H i l) := by
    have h0 : HasCompactSupport (fun t => (χ t:ℂ)) := hs.comp_left (show Complex.ofReal 0 = 0 by simp)
    refine Integrable.const_mul ?_ _
    refine Continuous.integrable_of_hasCompactSupport ?_
      (h0.mul_right (f':=fun t => wave ((v i-w l)*t)))
    unfold wave
    fun_prop
  have he : (∫ t : ℝ, (χ t:ℂ)*poly v c t*star (poly w d t)) =
      ∑ i, ∑ l, (c i*star (d l))*hat χ (v i-w l) := by
    simp_rw [decomposition]
    change (∫ t : ℝ, ∑ i, ∑ l, H i l t) = _
    rw [integral_finsetSum univ (fun i _ => integrable_finsetSum univ fun l _ => hi i l)]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum univ fun l _ => hi i l]
    exact sum_congr rfl fun l _ => integral_const_mul _ _
  rw [gram,he,sum_mul,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [norm_mul,norm_mul,norm_star]
  exact mul_le_mul_of_nonneg_left (hd i l) (by positivity)

theorem one_pair {M N j k : ℕ} {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    {v : Fin M → ℝ} {w : Fin N → ℝ} {c : Fin M → ℂ} {d : Fin N → ℂ}
    {χ : ℝ → ℝ} (hc : Continuous χ) (hs : HasCompactSupport χ)
    (hf : ∀ y, ‖hat χ y‖ ≤ B/(1+|y|)^4)
    (hv : ∀ i, length j ≤ v i ∧ v i < length (j+1))
    (hw : ∀ i, length k ≤ w i ∧ w i < length (k+1))
    (hm : (∑ i, ‖c i‖) ≤ A*Real.sqrt (length j)*((j:ℝ)+1)^2)
    (hn : (∑ i, ‖d i‖) ≤ A*Real.sqrt (length k)*((k:ℝ)+1)^2)
    (hjk : j+2 ≤ k ∨ k+2 ≤ j) :
    gram χ (poly v c) (poly w d) ≤ (16*B*A^2)*shape j*shape k := by
  have hsqrt (i : ℕ) : Real.sqrt (length i) ≤ length i := by
    have h := ge i
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hj := pos j
  have hk := pos k
  refine (pair_major v w c d hc hs (D:=B*decay j k)
    (fun i l => (hf _).trans (split_bound hjk (hv i) (hw l) hb))).trans ?_
  rw [←exact_cost]
  apply mul_le_mul_of_nonneg_right _ (by unfold decay; positivity)
  apply mul_le_mul _ _ (by positivity) (by unfold mass; positivity)
  · refine hm.trans ?_
    rw [mass,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsqrt j) ha.le) (sq_nonneg _)
  · refine hn.trans ?_
    rw [mass,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsqrt k) ha.le) (sq_nonneg _)
end
end Band063

open Band063 Finset in
theorem Conjectures.TriangleLogSaving.D063V2 : (
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
∀ A B : ℝ, 0 < A → 0 < B → ∃ C : ℝ, 0 < C ∧
∀ (χ : ℝ → ℝ) (J : ℕ) (n : Fin J → ℕ)
 (v : ∀ j, Fin (n j) → ℝ) (c : ∀ j, Fin (n j) → ℂ),
 Continuous χ → HasCompactSupport χ → (∀ t, 0 ≤ χ t) →
 (∀ t ∈ Set.Icc (0:ℝ) (Real.log 2), 1 ≤ χ t) →
 (∀ y : ℝ, ‖∫ t : ℝ, (χ t:ℂ)*e (y*t)‖ ≤ B/(1+|y|)^4) →
 (∀ j i, (2:ℝ)^j.val ≤ v j i ∧ v j i < (2:ℝ)^(j.val+1)) →
 (∀ j, (∑ i, ‖c j i‖) ≤ A*Real.sqrt ((2:ℝ)^j.val)*((j.val:ℝ)+1)^2) →
 let P : Fin J → ℝ → ℂ := fun j t => ∑ i, c j i * e (v j i*t)
 (∑ j : Fin J, ∑ k : Fin J, if j.val+2 ≤ k.val ∨ k.val+2 ≤ j.val then
   ‖∫ t : ℝ, (χ t:ℂ)*P j t*star (P k t)‖ else 0) ≤ C ∧
 (∫ t in Set.Icc (0:ℝ) (Real.log 2), ‖∑ j, P j t‖^2) ≤
  C + 3*(∑ j, ∫ t : ℝ, χ t*‖P j t‖^2)) := by
  intro e A B ha hb
  let D := 16*B*A^2
  have hd : 0 < D := by unfold D;positivity
  refine ⟨D*12*12,by positivity,?_⟩
  intro χ J n v c hc hs hn hl hf hv hm P
  have hp (j : Fin J) : Continuous (P j) := by
    unfold P e
    fun_prop
  have hfar : (∑ j : Fin J, ∑ k : Fin J,
      if j.val+2 ≤ k.val ∨ k.val+2 ≤ j.val then gram χ (P j) (P k) else 0) ≤ D*12*12 := by
    have hshape (j : ℕ) : 0 ≤ shape j := by unfold shape Band063.length;positivity
    calc
      _ ≤ ∑ j : Fin J, ∑ k : Fin J, D*shape j.val*shape k.val := by
        refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
        split
        · rename_i h
          exact one_pair (v:=v j) (w:=v k) (c:=c j) (d:=c k)
            ha hb hc hs hf (hv j) (hv k) (hm j) (hm k) h
        · exact mul_nonneg (mul_nonneg hd.le (hshape _)) (hshape _)
      _ = D*(∑ j : Fin J, shape j.val)*(∑ k : Fin J, shape k.val) := by
        conv_rhs => lhs; rw [mul_sum]
        conv_rhs => rw [sum_mul]
        exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
      _ ≤ D*12*12 := by
        have h0 : 0 ≤ ∑ j : Fin J, shape j.val := sum_nonneg fun _ _ => hshape _
        exact mul_le_mul (mul_le_mul_of_nonneg_left (budget J) hd.le)
          (budget J) h0 (by positivity)
  exact ⟨hfar,account hc hs hn hl hp hfar⟩
