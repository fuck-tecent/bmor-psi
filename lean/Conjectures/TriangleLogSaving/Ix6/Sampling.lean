import Conjectures.TriangleLogSaving.Ix6.Separation
import Conjectures.TriangleLogSaving.Ix6.Primes

-- Tangent approximation on multiplicative samples and a commuting square of shifts.

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


open Real

@[simp] lemma norm_charI (x : ℝ) : ‖charI x‖ = 1 := by
  simp [charI, mul_comm Complex.I]

lemma char_add (x y : ℝ) : charI (x+y) = charI x * charI y := by
  simp [charI, mul_add, Complex.exp_add]

lemma shift (x y : ℝ) : charI (x-y) * charI y = charI x := by
  rw [← char_add, sub_add_cancel]

lemma gap (x y : ℝ) : ‖charI (x-y)-1‖ = ‖charI x-charI y‖ := by
  calc
    _ = ‖(charI (x-y)-1)*charI y‖ := by rw [norm_mul,norm_charI,mul_one]
    _ = _ := by rw [sub_mul,shift,one_mul]

lemma lip (x y : ℝ) : ‖charI x-charI y‖ ≤ |x-y| := by
  rw [← gap]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma turn (k : ℤ) : charI (2*π*k) = 1 := by
  unfold charI
  rw [show Complex.I * ((2*π*k:ℝ):ℂ) = (k:ℂ)*(2*π*Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

lemma short (x : ℝ) (h : |x| ≤ π) : |x| ≤ 2*‖charI x-1‖ := by
  have hx : |x/2| ≤ π/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; gcongr
  have hs := Real.mul_abs_le_abs_sin hx
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),show 2/π * (|x|/2) = |x|/π by ring,
    div_le_iff₀ Real.pi_pos] at hs
  unfold charI
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith only [hs,mul_le_mul_of_nonneg_left Real.pi_le_four (abs_nonneg (Real.sin (x/2)))]

lemma steps {H : ℕ} (hh : 1 ≤ H) {x ρ : ℝ} (hr : 0 < ρ) (hut : ρ ≤ 1/2)
    (he : ∀ i ≤ H, ‖charI (i*x)-1‖ ≤ ρ) :
    ∃ k : ℤ, (H:ℝ)*|x-2*π*k| ≤ 2*ρ := by
  let k := ⌊x/(2*π)+1/2⌋
  let y := x-2*π*k
  have h₁ : (k:ℝ) - 1/2 ≤ x/(2*π) := sub_le_iff_le_add.mpr (Int.floor_le _)
  have h₂ : x/(2*π) < (k:ℝ)+1/2 := by
    have h : x/(2*π)+1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
    linarith
  rw [le_div_iff₀ (by positivity)] at h₁
  rw [div_lt_iff₀ (by positivity)] at h₂
  have h₃ : |y| ≤ π := by unfold y; rw [abs_le]; constructor <;> linarith
  have ha : ∀ i ≤ H, ‖charI (i*y)-1‖ ≤ ρ := by
    intro i hi
    rw [show (i:ℝ)*y = (i:ℝ)*x-2*π*((↑i*k:ℤ):ℝ) by unfold y; push_cast; ring,
        gap,turn]
    exact he i hi
  have h₄ := ha 1 hh
  norm_num at h₄
  have hy : |y| ≤ 2*ρ := (short y h₃).trans (by gcongr)
  have hu : ∀ i ≤ H, |(i:ℝ)*y| ≤ 2*ρ := by
    intro i hi
    induction i with
    | zero => simp; positivity
    | succ i ih =>
      have hx : |((i+1:ℕ):ℝ)*y| ≤ π := by
        rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        exact (abs_add_le _ _).trans (by linarith [ih (by omega),Real.pi_gt_three])
      exact (short _ hx).trans (by gcongr; exact ha _ hi)
  refine ⟨k, ?_⟩
  have he' := hu H le_rfl
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at he'
  exact he'

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


open Real

def L := Real.log (5/4:ℝ)

lemma L_le : L ≤ 1/4 := by
  unfold L
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)]

lemma L_ge : 1/5 ≤ L := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(5/4:ℝ)⁻¹)
  rw [Real.log_inv] at h
  unfold L
  linarith

def win (t : ℝ) := t ∈ Set.Icc 0 L

structure Smooth (φ : ℝ → ℝ) (X : ℕ) : Prop where
  diff : Differentiable ℝ φ
  slope : ∀ x, win x → ∀ y, win y →
    |deriv φ x-deriv φ y| ≤ 4*(X:ℝ)*|x-y|

lemma smooth_of {φ : ℝ → ℝ} {X : ℕ} (h : ContDiff ℝ 2 φ)
    (h₂ : ∀ t ∈ Set.Icc 0 L, |iteratedDeriv 2 φ t| ≤ π*X) : Smooth φ X := by
  refine ⟨h.differentiable (by norm_num), fun x hx y hy => ?_⟩
  have hd : Differentiable ℝ (deriv φ) := h.differentiable_deriv_two
  have hb : ∀ t ∈ Set.Icc 0 L, ‖deriv (deriv φ) t‖ ≤ 4*X := by
    intro t ht
    have hh := h₂ t ht
    rw [show (2:ℕ) = 1+1 by rfl, iteratedDeriv_succ,iteratedDeriv_one] at hh
    rw [Real.norm_eq_abs]
    exact hh.trans (mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity))
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0:ℝ) L).norm_image_sub_le_of_norm_deriv_le (fun t _ => hd t) hb hy hx

def wave (φ : ℝ → ℝ) (t : ℝ) := charI (φ t - deriv φ 0*t)

@[simp] lemma wave_one (φ : ℝ → ℝ) (t : ℝ) : ‖wave φ t‖ = 1 := norm_charI _

lemma wave_lip {φ : ℝ → ℝ} {X : ℕ} (hs : Smooth φ X)
    (x : ℝ) (hx : win x) (y : ℝ) (hy : win y) :
    ‖wave φ x-wave φ y‖ ≤ (X:ℝ)*|x-y| := by
  refine (lip _ _).trans ?_
  let g := fun t => φ t - deriv φ 0*t
  have hg : ∀ t, HasDerivAt g (deriv φ t - deriv φ 0) t := by
    intro t
    simpa [g] using! (hs.diff t).hasDerivAt.sub ((hasDerivAt_id' t).const_mul (deriv φ 0))
  have hb : ∀ t ∈ Set.Icc 0 L, ‖deriv g t‖ ≤ (X:ℝ) := by
    intro t ht
    rw [(hg t).deriv,Real.norm_eq_abs]
    refine (hs.slope t ht 0 ⟨le_rfl,by linarith [L_ge]⟩).trans ?_
    rw [sub_zero,abs_of_nonneg ht.1]
    nlinarith [ht.2,L_le, Nat.cast_nonneg (α := ℝ) X]
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0:ℝ) L).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hg t).differentiableAt) hb hy hx

lemma taylor {φ : ℝ → ℝ} {X : ℕ} (hs : Smooth φ X) {x y : ℝ}
    (hx : win x) (hy : win y) (hxy : x ≤ y) :
    |φ y-φ x-deriv φ x*(y-x)| ≤ 4*(X:ℝ)*(y-x)^2 := by
  rcases hxy.eq_or_lt with he|he
  · subst y; simp
  obtain ⟨c,hc,hc'⟩ := exists_deriv_eq_slope φ he hs.diff.continuous.continuousOn
    hs.diff.differentiableOn
  have h₀ : win c := ⟨hx.1.trans hc.1.le,hc.2.le.trans hy.2⟩
  have hd := hs.slope c h₀ x hx
  rw [abs_of_pos (sub_pos.mpr hc.1)] at hd
  rw [← (eq_div_iff (sub_ne_zero.mpr he.ne')).mp hc',← sub_mul,
    abs_mul,abs_of_pos (sub_pos.mpr he),sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (hd.trans (mul_le_mul_of_nonneg_left (by linarith [hc.2]) (by positivity)))
    (sub_nonneg.mpr hxy)

lemma scaled_log {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) :
    0 ≤ Real.log (v/u) ∧ Real.log (v/u) ≤ (v-u)/u ∧
    |Real.log (v/u)-(v-u)/u| ≤ ((v-u)/u)^2 := by
  have hv' : 0 < v := hu.trans_le hv
  have hr := Real.log_le_sub_one_of_pos (div_pos hv' hu)
  have he : (v-u)/u = v/u-1 := by field_simp
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (div_pos hv' hu))
  rw [Real.log_inv] at hl
  have hm : 1 ≤ v/u := (one_le_div hu).mpr hv
  refine ⟨Real.log_nonneg hm, by rw [he]; exact hr,?_⟩
  rw [he,abs_of_nonpos (sub_nonpos.mpr hr)]
  let r := v/u
  have h₁ : r + r⁻¹ - 2 ≤ (r-1)^2 := by
    have ha : 0 < r := div_pos hv' hu
    apply le_of_mul_le_mul_right _ ha
    rw [sub_mul,add_mul,inv_mul_cancel₀ ha.ne']
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (r-1))]
  unfold r at h₁
  linarith

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


open Real

lemma match_steps {H : ℕ} (hH : 1 ≤ H) {x ρ y w : ℝ} {u : ℂ}
    (hr : 0 < ρ) (hu : ρ ≤ 1/100) (hw : |w| ≤ 1)
    (hp : ∀ d ≤ H, ∃ i ≤ H,
       ‖charI (y+x*(w+i)) - u‖ ≤ ρ ∧ ‖charI (y+x*(w+((i+d:ℕ):ℝ))) - u‖ ≤ ρ) :
    ∃ k : ℤ, (H:ℝ)*|x-2*π*k| ≤ 1 ∧ (k = 0 → ‖charI y-u‖ ≤ 10*ρ) := by
  have he : ∀ d ≤ H, ‖charI (d*x) - 1‖ ≤ 2*ρ := by
    intro d hd
    obtain ⟨i,_,h₁,h₂⟩ := hp d hd
    rw [show (d:ℝ)*x = y+x*(w+((i+d:ℕ):ℝ))-(y+x*(w+i)) by push_cast; ring, gap]
    exact (norm_sub_le_norm_sub_add_norm_sub _ u _).trans
      (by rw [norm_sub_rev u]; linarith)
  obtain ⟨k,hk⟩ := steps hH (by positivity) (by linarith : 2*ρ ≤ 1/2) he
  refine ⟨k,by linarith,?_⟩
  intro h0
  subst k
  norm_num at hk
  obtain ⟨i,hi,h',_⟩ := hp 0 (by omega)
  have h₁ : |w+i| ≤ 2*(H:ℝ) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i)]
    linarith only [hw,show (i:ℝ) ≤ H by exact_mod_cast hi,show (1:ℝ) ≤ H by exact_mod_cast hH]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (charI (y+x*(w+i))) _).trans ?_
  have hl := lip y (y+x*(w+i))
  rw [show y-(y+x*(w+i)) = -(x*(w+i)) by ring,abs_neg,abs_mul] at hl
  linarith only [hl,h',hk,hr,mul_le_mul_of_nonneg_left h₁ (abs_nonneg x)]

def ready (H : ℕ) (ρ : ℝ) (Z : ℕ → ℝ) : Prop :=
  4*(∑ i ∈ range (2*H+1), Z i) ≤ (H:ℝ)*ρ^2

lemma ready_pair {H : ℕ} {ρ : ℝ} {Z : ℕ → ℝ} (hρ : 0 < ρ) (hz : ∀ i, 0 ≤ Z i)
    (hr : ready H ρ Z) {d : ℕ} (hd : d ≤ H) :
    ∃ i ≤ H, Z i ≤ ρ^2 ∧ Z (i+d) ≤ ρ^2 := by
  have h₁ : ∑ i ∈ range (H+1), Z i ≤ ∑ i ∈ range (2*H+1), Z i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => hz i)
  have h₂ : ∑ i ∈ range (H+1), Z (i+d) ≤ ∑ i ∈ range (2*H+1), Z i := by
    let f := fun i : ℕ => i+d
    have he : ∑ i ∈ (range (H+1)).image f, Z i = ∑ i ∈ range (H+1), Z (i+d) :=
      Finset.sum_image (by intro a _ b _ h; simpa [f] using h)
    rw [← he]
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hz i)
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    rw [mem_range] at ha ⊢
    unfold f
    omega
  by_contra! hm
  have h₃ : ∑ _ ∈ range (H+1), ρ^2 ≤ ∑ i ∈ range (H+1), (Z i + Z (i+d)) := by
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    rcases le_or_gt (Z i) (ρ^2) with h|h
    · linarith only [hz i,hm i (by omega) h]
    · linarith only [h,hz (i+d)]
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at h₃
  push_cast at h₃
  unfold ready at hr
  nlinarith only [h₁,h₂,h₃,hr,sq_pos_of_pos hρ,
    mul_nonneg (Nat.cast_nonneg H) (sq_nonneg ρ)]

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


def base (X p : ℕ) (t : ℝ) : ℕ := ⌈(X:ℝ)*Real.exp t/p⌉₊

def errs (z : ℕ → ℝ) (X p q : ℕ) (t : ℝ) (i : ℕ) :=
  z (p*(base X p t+i)) + z (q*(base X p t+i))

def good (z : ℕ → ℝ) (X H p q : ℕ) (ρ t : ℝ) :=
  ready H ρ (errs z X p q t)

def grid (N i : ℕ) : ℝ := (i:ℝ)/N

def fail (z : ℕ → ℝ) (N M X H p q : ℕ) (ρ s : ℝ) :=
  (Icc 0 M).filter (fun i => ¬ good z X H p q ρ (grid N i+s))

def SampleCount : Prop :=
  ∀ (z : ℕ → ℝ) (R X M H p q : ℕ) (ρ s δ : ℝ),
    1 ≤ R → 1 ≤ X → 1 ≤ H → 1 ≤ p → p ≤ q → 0 < ρ → 0 ≤ s → 0 < δ →
    (∀ k, 0 ≤ z k) → (∀ k, k ∉ Primes.box X → z k = 0) →
    (p:ℝ) * Primes.cost X p z ≤ δ * ρ^2 * X / 1000 →
    (q:ℝ) * Primes.cost X q z ≤ δ * ρ^2 * X / 1000 →
    ((fail z (R*X) M X H p q ρ s).card:ℝ) ≤ δ * ((R*X:ℕ):ℝ)

end Scan.Wave
end

noncomputable section
namespace Scan.Wave.Samp
open Finset

lemma exp_gap {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    y - x ≤ Real.exp y - Real.exp x := by
  calc
    _ ≤ Real.exp x * (y-x) :=
      le_mul_of_one_le_left (sub_nonneg.mpr h) (Real.one_le_exp_iff.mpr hx)
    _ ≤ Real.exp x * (Real.exp (y-x)-1) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (y-x)]) (Real.exp_pos x).le
    _ = _ := by rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]

set_option maxHeartbeats 500000 in
lemma gap {R X p a b : ℕ} {s : ℝ} (hr : 1 ≤ R) (hx : 1 ≤ X) (hp : 1 ≤ p)
    (hs : 0 ≤ s) (hab : a ≤ b)
    (he : base X p (grid (R*X) a+s) = base X p (grid (R*X) b+s)) :
    b ≤ a+R*p := by
  let x := grid (R*X) a+s
  let y := grid (R*X) b+s
  have hp' : 0 < (p:ℝ) := by positivity
  have hx' : 0 < (X:ℝ) := by positivity
  have hr' : 0 < (R:ℝ) := by positivity
  have h0 : 0 ≤ x := by unfold x grid; positivity
  have hxy : x ≤ y := by unfold x y grid; gcongr
  have h1 : ((base X p x):ℝ) < (X:ℝ)*Real.exp x/p + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h2 : (X:ℝ)*Real.exp y/p ≤ ((base X p y):ℝ) := Nat.le_ceil _
  change base X p x = base X p y at he
  rw [he] at h1
  have h3 : (X:ℝ) * (y-x) ≤ p := by
    apply (mul_le_mul_of_nonneg_left (exp_gap h0 hxy) hx'.le).trans
    have ht := h2.trans h1.le
    rw [div_le_iff₀ hp', add_mul, div_mul_cancel₀ _ hp'.ne'] at ht
    linarith
  unfold x y grid at h3
  rw [Nat.cast_mul] at h3
  field_simp at h3
  exact_mod_cast (show (b:ℝ) ≤ a+R*(p:ℝ) by linarith)

def mark (R X p d i : ℕ) (s : ℝ) (j : ℕ) :=
  d * (base X p (grid (R*X) j+s) + i)

lemma multiplicity {R X p d : ℕ} {s : ℝ} (hr : 1 ≤ R) (hx : 1 ≤ X) (hp : 1 ≤ p)
    (hd : p ≤ d) (hs : 0 ≤ s) (i n : ℕ) (S : Finset ℕ) :
    (S.filter fun j => mark R X p d i s j = n).card ≤ 2*R*d := by
  let J := S.filter fun j => mark R X p d i s j = n
  change J.card ≤ _
  rcases J.eq_empty_or_nonempty with h | h
  · rw [h, card_empty]; omega
  let a := J.min' h
  have ha : a ∈ J := min'_mem _ _
  have hs' : J ⊆ Icc a (a+R*p) := by
    intro b hb
    have hab : a ≤ b := min'_le _ _ hb
    have he := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    unfold mark at he
    refine mem_Icc.mpr ⟨hab, gap hr hx hp hs hab ?_⟩
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) he)
  apply (card_le_card hs').trans
  rw [Nat.card_Icc, mul_assoc]
  have h₁ : 1 ≤ R*p := Nat.mul_pos hr hp
  have h₂ := Nat.mul_le_mul_left R hd
  omega

set_option maxHeartbeats 400000 in
lemma single {R X p d : ℕ} {s : ℝ} {z : ℕ → ℝ} (hr : 1 ≤ R) (hx : 1 ≤ X)
    (hp : 1 ≤ p) (hd : p ≤ d) (hs : 0 ≤ s) (hz : ∀ k, 0 ≤ z k)
    (hz' : ∀ k, k ∉ Primes.box X → z k = 0)
    (i : ℕ) (S : Finset ℕ) :
    (∑ j ∈ S, z (mark R X p d i s j)) ≤ 2*(R:ℝ)*d*Primes.cost X d z := by
  let A := (Primes.box X).filter fun k => d ∣ k
  let f := mark R X p d i s
  have hw (j : ℕ) : z (f j) = ∑ k ∈ A, if f j = k then z k else 0 := by
    rw [sum_ite_eq]
    by_cases h : f j ∈ Primes.box X
    · have hm : f j ∈ A := mem_filter.mpr ⟨h, dvd_mul_right _ _⟩
      rw [ite_eq_left hm]
    · have hm : f j ∉ A := fun ha => h (mem_filter.mp ha).1
      rw [ite_eq_right hm, hz' _ h]
  change (∑ j ∈ S, z (f j)) ≤ 2*(R:ℝ)*d*(∑ k ∈ A, z k)
  simp_rw [hw]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast multiplicity hr hx hp hd hs i k S) (hz k)

end Scan.Wave.Samp
end

noncomputable section
namespace Scan.Wave
open Finset

set_option maxHeartbeats 700000 in
theorem sample_count : SampleCount := by
  classical
  intro z R X M H p q ρ s δ hr hx hH hp hpq hρ hs hδ hz hz' hcost hcost'
  let A := fail z (R*X) M X H p q ρ s
  let S := range (2*H+1)
  let f := fun i j => errs z X p q (grid (R*X) j+s) i
  have hr' : 0 < (R:ℝ) := by positivity
  have hH' : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hH0 : 0 < (H:ℝ) := by positivity
  have hlow : (A.card:ℝ) * (H*ρ^2) ≤ 4*∑ j ∈ A, ∑ i ∈ S, f i j := by
    rw [mul_sum]
    calc
      _ = ∑ _ ∈ A, ((H:ℝ)*ρ^2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum fun j hj => ?_
        exact le_of_not_ge (mem_filter.mp hj).2
  have hup (i : ℕ) : (∑ j ∈ A, f i j) ≤ 4*R*(δ * ρ^2 * X / 1000) := by
    unfold f errs
    rw [sum_add_distrib]
    refine (add_le_add (Samp.single hr hx hp le_rfl hs hz hz' i A)
      (Samp.single hr hx hp hpq hs hz hz' i A)).trans ?_
    have hp₁ := mul_le_mul_of_nonneg_left hcost hr'.le
    have hq₁ := mul_le_mul_of_nonneg_left hcost' hr'.le
    linarith
  have hS : (S.card:ℝ) ≤ 3*H := by
    unfold S
    rw [card_range]
    push_cast
    linarith
  rw [sum_comm] at hlow
  apply le_of_mul_le_mul_right _ (show 0 < (H:ℝ)*ρ^2 by positivity)
  apply hlow.trans
  calc
    _ ≤ 4 * ∑ _ ∈ S, 4*(R:ℝ)*(δ * ρ^2 * X / 1000) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hup i)) (by norm_num)
    _ ≤ 4 * (3*H * (4*(R:ℝ)*(δ * ρ^2 * X / 1000))) := by
      rw [sum_const, nsmul_eq_mul]
      gcongr
    _ ≤ _ := by
      rw [Nat.cast_mul]
      linarith [show 0 ≤ (H:ℝ)*R*δ*ρ^2*X by positivity]

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


open Real

def lag (p q : ℕ) := Real.log ((q:ℝ)/p)
def coord (X k : ℕ) := Real.log ((k:ℝ)/X)
def loc (X p : ℕ) (t : ℝ) := (X:ℝ)*Real.exp t/p
def vel (φ : ℝ → ℝ) (X : ℕ) (t h : ℝ) :=
  (deriv φ (t+h)-deriv φ t)/((X:ℝ)*Real.exp t)
def jumps (φ : ℝ → ℝ) (t h : ℝ) := φ (t+h) - φ t
def rise (J : ℕ) := lag J (J+1)
def width (P : ℕ) := 100*P

structure Params (P X J : ℕ) (ρ : ℝ) : Prop where
  bj : 1000 ≤ J
  jp : J + 1 ≤ P
  xp : P^5 ≤ X
  lo : 3000000 ≤ ρ*P
  hi : ρ ≤ 1/1000

variable {P X J p q : ℕ} {ρ : ℝ}

lemma Params.posP (h : Params P X J ρ) : 0 < P := by have := h.jp; omega
lemma Params.posJ (h : Params P X J ρ) : 0 < J := by have := h.bj; omega
lemma Params.posX (h : Params P X J ρ) : 0 < X :=
  lt_of_lt_of_le (by have := h.posP; positivity) h.xp
lemma Params.posρ (h : Params P X J ρ) : 0 < ρ := by
  by_contra! he
  linarith [mul_nonpos_of_nonpos_of_nonneg he (Nat.cast_nonneg P), h.lo]
lemma Params.wpos (h : Params P X J ρ) : 1 ≤ width P := by
  have := h.posP; unfold width; omega

lemma lag_prop (hp : 1 ≤ p) (hpq : p ≤ q) :
    0 ≤ lag p q ∧ Real.exp (lag p q) = (q:ℝ)/p ∧ lag p q ≤ (q:ℝ)/p-1 := by
  have hp0 : 0 < (p:ℝ) := by positivity
  have h : 1 ≤ (q:ℝ)/p := (one_le_div hp0).mpr (by exact_mod_cast hpq)
  exact ⟨Real.log_nonneg h,Real.exp_log (by linarith),Real.log_le_sub_one_of_pos (by linarith)⟩

lemma rise_prop (hj : 0 < J) : 0 ≤ rise J ∧ Real.exp (rise J) = ((J:ℝ)+1)/J ∧
    rise J ≤ 1/(J:ℝ) := by
  obtain ⟨ha,hb,hc⟩ := lag_prop hj (Nat.le_succ J)
  unfold rise
  push_cast at hb hc
  exact ⟨ha,hb,hc.trans (by field_simp; linarith)⟩

lemma coord_mem (hx : 0 < X) (k : ℕ) (hk : k ∈ Primes.box X) : win (coord X k) := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hk
  have ht : 1 ≤ (k:ℝ)/X := (one_le_div (by positivity)).mpr (by exact_mod_cast ha)
  refine ⟨Real.log_nonneg ht,Real.log_le_log (by linarith) ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have he : 4*(k:ℝ) ≤ 5*X := by exact_mod_cast (show 4*k ≤ 5*X by omega)
  linarith

lemma coord_back (hx : 0 < X) {k : ℕ} (hk : win (coord X k)) (hk' : 0 < k) :
    k ∈ Primes.box X := by
  have he := Real.exp_le_exp.mpr hk.2
  have hd := Real.exp_le_exp.mpr hk.1
  unfold L coord at he
  unfold coord at hd
  rw [Real.exp_log (by positivity),Real.exp_log (by norm_num),div_le_iff₀ (by positivity)] at he
  rw [Real.exp_zero,Real.exp_log (by positivity),one_le_div (by positivity)] at hd
  have : 4*k ≤ 5*X := by exact_mod_cast (show 4*(k:ℝ) ≤ 5*X by linarith)
  exact mem_Icc.mpr ⟨by exact_mod_cast hd,by omega⟩

lemma loc_pos (hx : 0 < X) (hp : 0 < p) (t : ℝ) : 0 < loc X p t := by
  unfold loc; positivity

lemma coord_eq {t : ℝ} {n : ℕ} (hx : 0 < X) (hp : 0 < p) (hn : 0 < n) :
    coord X (p*n) = t + Real.log ((n:ℝ)/loc X p t) := by
  apply Real.exp_injective
  unfold coord
  rw [Real.exp_log (by positivity),Real.exp_add, Real.exp_log
    (div_pos (by positivity) (loc_pos hx hp _))]
  unfold loc
  push_cast
  field_simp

lemma coord_pair {t : ℝ} {n : ℕ} (hx : 0 < X) (hp : 0 < p) (hq : 0 < q) (hn : 0 < n) :
    coord X (q*n) = t + lag p q + Real.log ((n:ℝ)/loc X p t) := by
  rw [show loc X p t = loc X q (t+lag p q) by
    unfold lag loc; rw [Real.exp_add,Real.exp_log (by positivity)]; field_simp]
  exact coord_eq hx hq hn

lemma ege {t : ℝ} (ht : 0 ≤ t) : 1 ≤ Real.exp t := Real.one_le_exp ht
lemma ele {t : ℝ} (ht : t ≤ L) : Real.exp t ≤ 2 := by
  have h := Real.exp_le_exp.mpr ht
  unfold L at h
  rw [Real.exp_log (by norm_num)] at h
  linarith

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


open Real
variable {P X J p q : ℕ} {ρ : ℝ} {t h : ℝ} {φ : ℝ → ℝ}

lemma step_bound (hs : Params P X J ρ) (hp : 0 < p) (hp' : p ≤ 2*P)
    (ht : 0 ≤ t) {i : ℕ} (hi : i ≤ 2*width P) :
    let u := loc X p t
    let n : ℝ := (base X p t + i : ℕ)
    let r := (n-u)/u
    0 < n ∧ u ≤ n ∧ r ≤ 1/(J:ℝ) ∧ 12*X*r^2 ≤ ρ := by
  intro u n r
  have hP := hs.posP
  have hX := hs.posX
  have hJ := hs.posJ
  have hρ := hs.posρ
  have hu : 0 < u := loc_pos hX hp t
  have hn : u ≤ n := by
    change _ ≤ ((⌈u⌉₊ + i : ℕ):ℝ)
    push_cast
    exact (Nat.le_ceil u).trans (le_add_of_nonneg_right (by positivity))
  have he : n-u ≤ 201*P := by
    have hx : (i:ℝ) ≤ 2*(100*P) := by unfold width at hi; exact_mod_cast hi
    change ((⌈u⌉₊ + i : ℕ):ℝ) - u ≤ _
    push_cast
    linarith [Nat.ceil_lt_add_one hu.le,show (1:ℝ) ≤ P by exact_mod_cast hP]
  have hux : (X:ℝ) ≤ u * (2*P) := by
    calc
      _ ≤ (X:ℝ)*exp t := le_mul_of_one_le_right (by positivity) (ege ht)
      _ = u*p := (div_mul_cancel₀ _ (by positivity : (p:ℝ) ≠ 0)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hp') hu.le
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hn) hu.le
  have hr : r ≤ 402*(P:ℝ)^2/X := by
    unfold r
    rw [div_le_div_iff₀ hu (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg X),
      mul_le_mul_of_nonneg_right hux (Nat.cast_nonneg P)]
  have hx : (P:ℝ)^5 ≤ X := by exact_mod_cast hs.xp
  refine ⟨hu.trans_le hn,hn,hr.trans ?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have h₁ : (J:ℝ) ≤ P := by exact_mod_cast (show J ≤ P by have := hs.jp; omega)
    have h₂ : 402 ≤ (P:ℝ)^2 := by
      have hp0 : 1000 ≤ (P:ℝ) := by linarith [show 1000 ≤ (J:ℝ) by exact_mod_cast hs.bj]
      nlinarith
    linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (P:ℝ)^2),
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (P:ℝ)^3),hx]
  · calc
      _ ≤ 12*(X:ℝ)*(402*(P:ℝ)^2/X)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr 2) (by positivity)
      _ = 1939248*(P:ℝ)^4/X := by field_simp; ring
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_left hx hρ.le,
          mul_le_mul_of_nonneg_right hs.lo (by positivity : 0 ≤ (P:ℝ)^4),
          show 0 < (P:ℝ)^4 by positivity]

lemma vel_small (hs : Smooth φ X) (hx : 0 < X) (ht : 0 ≤ t)
    (hh : 0 ≤ h) (hw : t+h ≤ L) : |vel φ X t h| ≤ 4*h := by
  have hg := hs.slope (t+h) ⟨by linarith,hw⟩ t ⟨ht,by linarith⟩
  rw [add_sub_cancel_left,abs_of_nonneg hh] at hg
  unfold vel
  rw [abs_div,abs_of_pos (by positivity : 0 < (X:ℝ)*exp t),div_le_iff₀ (by positivity)]
  linarith only [hg,mul_le_mul_of_nonneg_left (ege ht) (by positivity : 0 ≤ h*X)]

lemma local_fit (hs : Smooth φ X) (hx : 0 < X) (hp : 0 < p)
    (ht : 0 ≤ t) (hh : 0 ≤ h) {n : ℝ} (hn : loc X p t ≤ n)
    (hw : t+h+(n-loc X p t)/loc X p t ≤ L) :
    let u := loc X p t
    let d := Real.log (n/u)
    |jumps φ (t+d) h - (jumps φ t h+p*vel φ X t h*(n-u))|
      ≤ 12*X*((n-u)/u)^2 := by
  intro u d
  have hu : 0 < u := loc_pos hx hp _
  obtain ⟨hd,h₁,h₂⟩ := scaled_log hu hn
  let r := (n-u)/u
  change t+h+r ≤ L at hw
  change 0 ≤ d at hd
  change d ≤ r at h₁
  have ha := taylor hs (x := t) (y := t+d)
    ⟨ht,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
  have hb := taylor hs (x := t+h) (y := t+d+h)
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
  rw [add_sub_cancel_left] at ha
  rw [show t+d+h-(t+h) = d by ring] at hb
  let v := deriv φ (t+h)-deriv φ t
  have hg : |v| ≤ 4*X := by
    have hg' := hs.slope (t+h) ⟨by linarith,by linarith⟩ t ⟨ht,by linarith⟩
    rw [add_sub_cancel_left,abs_of_nonneg hh] at hg'
    exact hg'.trans (mul_le_of_le_one_right (by positivity) (by linarith [L_le]))
  have hc : |v*(d-r)| ≤ 4*X*r^2 := by
    rw [abs_mul]
    exact mul_le_mul hg h₂ (abs_nonneg _) (by positivity)
  have he : p*vel φ X t h*(n-u) = v*r := by
    unfold vel v r
    rw [show u = (X:ℝ)*exp t/p from rfl]
    field_simp
  rw [he]
  unfold jumps
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd h₁ 2) (Nat.cast_nonneg X)
  rw [abs_le] at ha hb hc ⊢
  change _ ≤ _ ∧ _ ≤ 12*(X:ℝ)*r^2
  unfold v at hc ⊢
  change -(12*(X:ℝ)*r^2) ≤ _ ∧ _ ≤ _
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hm]

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


open Real
variable {P X J p q : ℕ} {ρ : ℝ} {t h : ℝ} {φ : ℝ → ℝ} {a : ℕ → ℂ}

structure UnitMult (a : ℕ → ℂ) : Prop where
  unit : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1
  times : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n

def noise (φ : ℝ → ℝ) (a : ℕ → ℂ) (X n : ℕ) :=
  if n ∈ Primes.box X then ‖a n - charI (φ (coord X n))‖^2 else 0

lemma noise_nn (φ : ℝ → ℝ) (a : ℕ → ℂ) (X n : ℕ) : 0 ≤ noise φ a X n := by
  unfold noise; split <;> positivity

def twist (φ : ℝ → ℝ) (a : ℕ → ℂ) (p q : ℕ) :=
  (a q / a p) * charI (-(deriv φ 0 * lag p q))

lemma unit_twist (φ : ℝ → ℝ) (ha : UnitMult a) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ‖twist φ a p q‖ = 1 := by
  simp only [twist,norm_mul,norm_div,ha.unit p hp,ha.unit q hq,norm_charI,one_div,inv_one,mul_one]

lemma transfer (ha : UnitMult a) (hp : 1 ≤ p) (hq : 1 ≤ q) {n : ℕ} (hn : 1 ≤ n)
    {x y : ℝ} (he₁ : ‖a (p*n) - charI x‖ ≤ ρ) (he₂ : ‖a (q*n) - charI y‖ ≤ ρ) :
    ‖charI (y-x) - a q / a p‖ ≤ 2*ρ := by
  have hu : ‖a q/a p‖ = 1 := by rw [norm_div,ha.unit p hp,ha.unit q hq,div_one]
  have hne : a p ≠ 0 := norm_ne_zero_iff.mp (by rw [ha.unit p hp]; norm_num)
  have ht : a (q*n) = a q/a p*a (p*n) := by
    rw [ha.times p n hp hn,ha.times q n hq hn,← mul_assoc,div_mul_cancel₀ _ hne]
  have hu' : ‖a (q*n) - a q/a p*charI x‖ ≤ ρ := by
    rw [ht,← mul_sub,norm_mul,hu,one_mul]
    exact he₁
  rw [← mul_one ‖_ - _‖,← norm_charI x,← norm_mul,sub_mul,shift]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a (q*n)) _).trans ?_
  rw [norm_sub_rev _ (a (q*n))]
  linarith

lemma sample_pair (hs : Params P X J ρ) (hc : Smooth φ X) (ha : UnitMult a)
    (hp : 1 ≤ p) (hp' : p ≤ 2*P) (hpq : p ≤ q)
    (ht : 0 ≤ t) (hw : t+lag p q+1/(J:ℝ) ≤ L)
    {i : ℕ} (hi : i ≤ 2*width P)
    (hnoise : errs (noise φ a X) X p q t i ≤ ρ^2) :
    let x := (p:ℝ)*vel φ X t (lag p q)
    let w := (base X p t:ℝ)-loc X p t
    ‖charI (jumps φ t (lag p q) + x*(w+i)) - a q / a p‖ ≤ 3*ρ := by
  intro x w
  let n := base X p t+i
  let u := loc X p t
  let d := Real.log ((n:ℝ)/u)
  have hx := hs.posX
  have hj := hs.posJ
  have hr := hs.posρ
  have hq : 0 < q := hp.trans hpq
  have hh := (lag_prop hp hpq).1
  obtain ⟨hn,hu,hstep,hrem⟩ := step_bound hs hp hp' ht hi
  have hn' : 0 < n := by exact_mod_cast hn
  obtain ⟨hd,hdu,_⟩ := scaled_log (loc_pos hx hp t) hu
  change 0 ≤ d at hd
  change d ≤ ((n:ℝ)-u)/u at hdu
  have hw' : t+lag p q+((n:ℝ)-u)/u ≤ L := by linarith only [hw,hstep]
  have hd' : t+d+lag p q ≤ L := by linarith
  have hcp : coord X (p*n) = t+d := coord_eq hx hp hn'
  have hcq : coord X (q*n) = t+d+lag p q :=
    (coord_pair (t := t) hx hp hq hn').trans (by unfold d u; ring)
  have hm₁ := coord_back hx (k := p*n) (by rw [hcp]; exact ⟨by linarith, by linarith⟩)
    (by positivity)
  have hm₂ := coord_back hx (k := q*n) (by rw [hcq]; exact ⟨by linarith,hd'⟩)
    (by positivity)
  change noise φ a X (p*n) + noise φ a X (q*n) ≤ _ at hnoise
  rw [noise,ite_eq_left hm₁,noise,ite_eq_left hm₂,hcp,hcq] at hnoise
  have hfit : ‖charI (jumps φ (t+d) (lag p q))-a q / a p‖ ≤ 2*ρ := by
    apply transfer ha hp hq hn'
    · exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hnoise) hr.le
    · exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hnoise) hr.le
  have he : w+i = (n:ℝ)-u := by unfold w n u; push_cast; ring
  have hv := (local_fit hc hx hp ht hh hu hw').trans hrem
  rw [he]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (charI (jumps φ (t+d) (lag p q))) _).trans ?_
  rw [norm_sub_rev]
  exact (add_le_add ((lip _ _).trans hv) hfit).trans (by linarith)

def near (φ : ℝ → ℝ) (X P p q : ℕ) (t : ℝ) (k : ℤ) :=
  (width P:ℝ)*|(p:ℝ)*vel φ X t (lag p q)-2*π*k| ≤ 1

lemma read_code (hs : Params P X J ρ) (hc : Smooth φ X) (ha : UnitMult a)
    (hp : 1 ≤ p) (hp' : p ≤ 2*P) (hpq : p ≤ q)
    (ht : 0 ≤ t) (hw : t+lag p q+1/(J:ℝ) ≤ L)
    (hg : good (noise φ a X) X (width P) p q ρ t) :
    ∃ k : ℤ, near φ X P p q t k ∧
      (k = 0 → ‖charI (jumps φ t (lag p q)) - a q/a p‖ ≤ 30*ρ) := by
  let w := (base X p t:ℝ)-loc X p t
  have hr := hs.posρ
  have hu := (loc_pos hs.posX hp t).le
  have hb : |w| ≤ 1 := by
    unfold w
    change |(⌈loc X p t⌉₊:ℝ)-loc X p t| ≤ 1
    rw [abs_le]
    constructor <;> linarith [Nat.le_ceil (loc X p t), Nat.ceil_lt_add_one hu]
  have hm := match_steps (x := (p:ℝ)*vel φ X t (lag p q)) (y := jumps φ t (lag p q))
    (u := a q/a p) hs.wpos (by positivity : 0 < 3*ρ) (by linarith [hs.hi]) hb
  have hn : ∀ i, 0 ≤ errs (noise φ a X) X p q t i := fun i =>
    (add_nonneg (noise_nn _ _ _ _) (noise_nn _ _ _ _))
  have hrel : 30*ρ = 10*(3*ρ) := by ring
  rw [hrel]
  apply hm
  intro d hd
  obtain ⟨i,hi,hi',hd'⟩ := ready_pair hr hn hg hd
  exact ⟨i,hi,sample_pair hs hc ha hp hp' hpq ht hw (by omega) hi',
    sample_pair hs hc ha hp hp' hpq ht hw (by omega) hd'⟩

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


open Real
variable {P X J p q : ℕ} {ρ : ℝ} {t h : ℝ} {φ : ℝ → ℝ} {a : ℕ → ℂ}

lemma int_ge {k : ℤ} (h : k ≠ 0) : (1:ℝ) ≤ |(k:ℝ)| := by
  have hk : 1 ≤ |k| := by rw [← Int.natCast_natAbs]; omega
  exact_mod_cast hk

lemma bounded {k : ℤ} (hs : Params P X J ρ) (hk : near φ X P p q t k) :
    |(p:ℝ)*vel φ X t (lag p q)-2*π*k| ≤ 1 := by
  unfold near at hk
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _)
    (by exact_mod_cast hs.wpos)) hk

lemma amplitude {k : ℤ} (hs : Params P X J ρ) (hc : Smooth φ X)
    (hp : 1 ≤ p) (hpq : p ≤ q) (ht : 0 ≤ t) (hw : t+lag p q ≤ L)
    (hk : near φ X P p q t k) : |k| < p := by
  have h₁ := vel_small hc hs.posX ht (lag_prop hp hpq).1 hw
  have h₂ := bounded hs hk
  have h₃ : 2*π*|(k:ℝ)| ≤ (p:ℝ)+1 := by
    rw [← abs_of_pos (by positivity : (0:ℝ)<2*π), ← abs_mul]
    have hb : |(p:ℝ)*vel φ X t (lag p q)| ≤ p := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
      exact mul_le_of_le_one_right (by positivity) (by linarith [L_le])
    have hg := abs_sub ((p:ℝ)*vel φ X t (lag p q)) (p*vel φ X t (lag p q)-2*π*k)
    rw [sub_sub_cancel] at hg
    exact hg.trans (add_le_add hb h₂)
  have hr : |(k:ℝ)| < (p:ℝ) := by
    linarith only [h₃,show (1:ℝ) ≤ p by exact_mod_cast hp,
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg (k:ℝ))]
  exact_mod_cast hr

lemma no_turn (hs : Params P X J ρ) (hc : Smooth φ X) (ha : UnitMult a)
    (ht : 0 ≤ t) (hw : t+rise J+1/(J:ℝ) ≤ L)
    (hg : good (noise φ a X) X (width P) J (J+1) ρ t) :
    (width P:ℝ)*|(J:ℝ)*vel φ X t (rise J)| ≤ 1 := by
  have hj := hs.posJ
  have hjp := hs.jp
  obtain ⟨k,hk,_⟩ := read_code hs hc ha hj (by omega) (Nat.le_succ _) ht hw hg
  obtain ⟨hh,_,hl⟩ := rise_prop hj
  have hv := vel_small hc hs.posX ht hh (by linarith [show 0 < 1/(J:ℝ) by positivity] :
    t+rise J ≤ L)
  have ha₀ : |(J:ℝ)*vel φ X t (rise J)| ≤ 4 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) J)]
    exact (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hl
      (by norm_num))) (Nat.cast_nonneg _)).trans (by field_simp; linarith)
  have he := bounded hs hk
  change |(J:ℝ)*vel φ X t (rise J)-2*π*k| ≤ 1 at he
  have hc₀ : k = 0 := by
    by_contra hn
    have hg' := abs_sub ((J:ℝ)*vel φ X t (rise J)) (J*vel φ X t (rise J)-2*π*k)
    rw [sub_sub_cancel, abs_mul (2*π),abs_of_pos (by positivity : (0:ℝ)<2*π)] at hg'
    linarith only [hg',he,ha₀,Real.pi_gt_three,
      mul_le_mul_of_nonneg_left (int_ge hn) (by positivity : 0 ≤ 2*π)]
  rw [hc₀] at hk
  simpa [near,rise] using hk

lemma square_eq (φ : ℝ → ℝ) (hx : 0 < X) (hJ : 0 < J) (t h : ℝ) :
    ((J:ℝ)+1)*vel φ X (t+rise J) h - J*vel φ X t h =
    exp h * (J * vel φ X (t+h) (rise J)) - J * vel φ X t (rise J) := by
  unfold vel
  rw [show t+rise J+h = t+h+rise J by ring,exp_add t (rise J),(rise_prop hJ).2.1,
    exp_add t h]
  field_simp
  ring

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


open Real
variable {P X J p q : ℕ} {ρ : ℝ} {t h : ℝ} {φ : ℝ → ℝ} {a : ℕ → ℂ}

set_option maxHeartbeats 600000 in
lemma commutes {u v w y e : ℝ} {k k' : ℤ} (hP : 0 < P) (hJ : J+1 ≤ P) (hp : p ≤ 2*P)
    (he : 0 ≤ e) (he' : e ≤ 2)
    (hu : (width P:ℝ)*|(p:ℝ)*u-2*π*k| ≤ 1)
    (hv : (width P:ℝ)*|(p:ℝ)*v-2*π*k'| ≤ 1)
    (hw : (width P:ℝ)*|w| ≤ 1) (hy : (width P:ℝ)*|y| ≤ 1)
    (heq : ((J:ℝ)+1)*v-J*u=e*y-w) : ((J+1:ℕ):ℤ) ∣ k := by
  let z := ((J:ℤ)+1)*k'-(J:ℤ)*k
  let H := (width P:ℝ)
  have hh : H = 100*(P:ℝ) := by simp [H,width]
  have hh0 : 0 < H := by rw [hh]; positivity
  have hy' : H*|e*y-w| ≤ 3 := by
    have hu' := mul_le_mul_of_nonneg_left (abs_sub (e*y) w) hh0.le
    rw [abs_mul,abs_of_nonneg he] at hu'
    have hc := mul_le_mul_of_nonneg_right he' (mul_nonneg hh0.le (abs_nonneg y))
    change H*|y| ≤ _ at hy
    change H*|w| ≤ _ at hw
    linarith only [hc,hu',hy,hw]
  have hz : 2*π*(z:ℝ) = p*(e*y-w) - ((J:ℝ)+1)*(p*v-2*π*k')+J*(p*u-2*π*k) := by
    unfold z
    push_cast
    rw [← heq]
    ring
  have ht : H*|2*π*(z:ℝ)| ≤ (p:ℝ)*3+(J+1)+J := by
    rw [hz]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hh0.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add_left (abs_sub _ _) _) hh0.le).trans ?_
    rw [abs_mul (p:ℝ),abs_mul ((J:ℝ)+1),abs_mul (J:ℝ),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p),
      abs_of_nonneg (show 0 ≤ (J:ℝ)+1 by positivity),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) J)]
    change H * |(p:ℝ)*u - _| ≤ _ at hu
    change H * |(p:ℝ)*v - _| ≤ _ at hv
    linarith only [mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg p),
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg J),
      mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (J:ℝ)+1)]
  have hz0 : z = 0 := by
    by_contra hn
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*π)] at ht
    have hx := mul_le_mul_of_nonneg_left (int_ge hn) (by positivity : 0 ≤ 2*π)
    have hx' := mul_le_mul_of_nonneg_left
      (show 6 ≤ 2*π*|(z:ℝ)| by linarith [Real.pi_gt_three]) hh0.le
    linarith only [hx',ht,hh,show (p:ℝ) ≤ 2*P by exact_mod_cast hp,
      show (J:ℝ)+1 ≤ P by exact_mod_cast hJ,Nat.cast_nonneg (α := ℝ) P]
  refine ⟨k-k', ?_⟩
  unfold z at hz0
  push_cast
  linarith

def clean (z : ℕ → ℝ) (X P J p q : ℕ) (ρ t : ℝ) :=
  good z X (width P) p q ρ t ∧
  good z X (width P) p q ρ (t + rise J) ∧
  good z X (width P) J (J+1) ρ t ∧
  good z X (width P) J (J+1) ρ (t+lag p q)

lemma four_edges (hs : Params P X J ρ) (hc : Smooth φ X) (ha : UnitMult a)
    (hp : 1 ≤ p) (hp' : p ≤ 2*P) (hpq : p ≤ q)
    (ht : 0 ≤ t) (hw : t+lag p q+2/(J:ℝ) ≤ L)
    (hg : clean (noise φ a X) X P J p q ρ t) :
    ∃ k : ℤ, near φ X P p q t k ∧ ((J+1:ℕ):ℤ) ∣ k ∧
      (k = 0 → ‖wave φ (t+lag p q)-twist φ a p q*wave φ t‖ ≤ 30*ρ) := by
  have hh := (lag_prop hp hpq).1
  have hj := hs.posJ
  obtain ⟨h₀,_,h₁⟩ := rise_prop hj
  have hx : 0 < 1/(J:ℝ) := by positivity
  obtain ⟨hu,hv,hw',hy⟩ := hg
  simp only [div_eq_mul_inv] at hw h₁ hx
  obtain ⟨k,hm,hk⟩ := read_code hs hc ha hp hp' hpq ht (by rw [div_eq_mul_inv]; linarith) hu
  obtain ⟨k',hn,_⟩ := read_code hs hc ha hp hp' hpq (add_nonneg ht h₀)
    (by rw [div_eq_mul_inv]; linarith) hv
  have hl := no_turn hs hc ha ht (by rw [div_eq_mul_inv]; linarith) hw'
  have hr := no_turn hs hc ha (add_nonneg ht hh) (by rw [div_eq_mul_inv]; linarith) hy
  have hprod := commutes hs.posP hs.jp hp' (exp_pos _).le (ele (by linarith :
    lag p q ≤ L)) hm hn hl hr (square_eq φ hs.posX hj t (lag p q))
  refine ⟨k,hm,hprod,?_⟩
  intro he
  have heq : wave φ (t+lag p q) =
      charI (jumps φ t (lag p q)) * charI (-(deriv φ 0*lag p q)) * wave φ t := by
    unfold wave
    rw [← char_add,← char_add]
    unfold jumps
    congr 1; ring
  rw [heq,twist,← sub_mul,← sub_mul, norm_mul, norm_mul,norm_charI,wave_one,mul_one,mul_one]
  exact hk he

end Scan.Wave
end

noncomputable section
namespace Scan.Back
open Finset

def idx (R X k : ℕ) := ⌊(R:ℝ)*X * Real.log ((k:ℝ)/X)⌋₊

lemma log_mem {X k : ℕ} (hX : 16 ≤ X) (hk : k ∈ Icc X (5*X/4)) :
    Real.log ((k:ℝ)/X) ∈ Set.Icc 0 (Real.log (5/4:ℝ)) := by
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
  have hx : 0 < (X:ℝ) := by positivity
  have hk' : 1 ≤ (k:ℝ)/X := (one_le_div hx).mpr (by exact_mod_cast hk₁)
  refine ⟨Real.log_nonneg hk', Real.log_le_log (by linarith : 0 < (k:ℝ)/X) ?_⟩
  rw [div_le_iff₀ hx]
  have h : 4*(k:ℝ) ≤ 5*X := by exact_mod_cast (show 4*k ≤ 5*X by omega)
  linarith

lemma idx_mem {X R k : ℕ} (hX : 16 ≤ X) (hk : k ∈ Icc X (5*X/4)) :
    idx R X k ∈ Icc 0 ⌊(R:ℝ)*X * Real.log (5/4:ℝ)⌋₊ :=
  mem_Icc.mpr ⟨Nat.zero_le _, Nat.floor_mono
    (mul_le_mul_of_nonneg_left (log_mem hX hk).2 (by positivity))⟩

set_option maxHeartbeats 450000 in
lemma idx_mono {X R : ℕ} (hX : 16 ≤ X) (hR : 2 ≤ R) :
    StrictMonoOn (idx R X) (↑(Icc X (5*X/4)) : Set ℕ) := by
  intro a ha b hb hab
  have hx : 0 < (X:ℝ) := by positivity
  have ha' : 0 < (a:ℝ) := hx.trans_le (Nat.cast_le.mpr (mem_Icc.mp ha).1)
  have hb' : 0 < (b:ℝ) := ha'.trans (Nat.cast_lt.mpr hab)
  have hab' : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
  have hr : 2 ≤ (R:ℝ) := by exact_mod_cast hR
  have hb2 : (b:ℝ) ≤ 2*X := by
    have hb₂ := (mem_Icc.mp hb).2
    exact_mod_cast (show b ≤ 2*X by omega)
  have hb3 : (b:ℝ) ≤ R*X := hb2.trans (mul_le_mul_of_nonneg_right hr hx.le)
  have hh := Real.log_le_sub_one_of_pos (div_pos ha' hb')
  rw [Real.log_div ha'.ne' hb'.ne'] at hh
  have hg := mul_le_mul_of_nonneg_right hh hb'.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hb'.ne'] at hg
  have hp : 0 ≤ Real.log b - Real.log a :=
    sub_nonneg.mpr (Real.log_le_log ha' (by linarith))
  have hs : 1 ≤ R*(X:ℝ) * (Real.log b - Real.log a) :=
    le_trans (b := b*(Real.log b - Real.log a)) (by linarith)
      (mul_le_mul_of_nonneg_right hb3 hp)
  have h₁ : (idx R X a : ℝ) ≤ R*(X:ℝ)*Real.log ((a:ℝ)/X) :=
    Nat.floor_le (mul_nonneg (by positivity) (log_mem hX ha).1)
  have h₂ : R*(X:ℝ)*Real.log ((b:ℝ)/X) < (idx R X b : ℝ)+1 :=
    Nat.lt_floor_add_one _
  rw [Real.log_div ha'.ne' hx.ne'] at h₁
  rw [Real.log_div hb'.ne' hx.ne'] at h₂
  exact Nat.cast_lt (α:=ℝ) |>.mp (by linarith)

end Scan.Back
end

noncomputable section
namespace Scan
open Finset

namespace Back

set_option maxHeartbeats 550000 in
lemma one_error {X R : ℕ} (hX : 16 ≤ X) (hR : 2 ≤ R)
    (F : ℝ → ℂ)
    (hl : ∀ x ∈ Set.Icc 0 (Real.log (5/4:ℝ)), ∀ y ∈ Set.Icc 0 (Real.log (5/4:ℝ)),
      ‖F x - F y‖ ≤ (X:ℝ)*|x-y|) (θ b : ℝ) (ht : |θ| ≤ 4/(R:ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc 0 (Real.log (5/4:ℝ))) :
    let j := ⌊(R:ℝ)*X*x⌋₊
    ‖F x - charI (b+(θ*((R:ℝ)*X))*x)‖^2 ≤
      2*‖F ((j:ℝ)/(R*X)) - charI (b+θ*j)‖^2 + 50/(R:ℝ)^2 := by
  intro j
  have hx' : 0 < (X:ℝ) := by positivity
  have hr : 0 < (R:ℝ) := by positivity
  have hrx := mul_pos hr hx'
  have hf : (j:ℝ) ≤ R*(X:ℝ)*x := Nat.floor_le (mul_nonneg hrx.le hx.1)
  have hf' : R*(X:ℝ)*x ≤ (j:ℝ)+1 := (Nat.lt_floor_add_one _).le
  let y := (j:ℝ)/(R*X)
  have hy : y ≤ x := (div_le_iff₀ hrx).mpr (by linarith)
  have hy' : y ∈ Set.Icc 0 (Real.log (5/4:ℝ)) :=
    ⟨div_nonneg (Nat.cast_nonneg _) hrx.le, hy.trans hx.2⟩
  have he₁ : ‖F x - F y‖ ≤ 1/(R:ℝ) := by
    refine (hl x hx y hy').trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    unfold y
    field_simp
    linarith
  have he₂ : ‖charI (b+θ*j) - charI (b+(θ*((R:ℝ)*X))*x)‖ ≤ 4/(R:ℝ) := by
    refine (Wave.lip _ _).trans ?_
    rw [show b+θ*j - (b+(θ*((R:ℝ)*X))*x) = θ*((j:ℝ)-R*(X:ℝ)*x) by ring, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg θ) (by rw [abs_le]; constructor <;> linarith)).trans ht
  let A := b+(θ*((R:ℝ)*X))*x
  let B := b+θ*j
  have hh := dist_triangle (F x) (F y) (charI A)
  have hh' := dist_triangle (F y) (charI B) (charI A)
  simp only [dist_eq_norm] at hh hh'
  have he : ‖F x - charI A‖ ≤ ‖F y - charI B‖ + 5/(R:ℝ) := by
    unfold A B at *
    rw [show (5:ℝ)/(R:ℝ) = 1/(R:ℝ) + 4/(R:ℝ) by ring]
    linarith
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  change (‖F y - charI B‖ + 5/(R:ℝ))^2 ≤ 2*‖F y - charI B‖^2 + 50/(R:ℝ)^2
  have hs := sq_nonneg (‖F y - charI B‖ - 5/(R:ℝ))
  rw [show (50:ℝ)/(R:ℝ)^2 = 2*(5/(R:ℝ))^2 by ring]
  linarith

end Back

open Back

set_option maxHeartbeats 600000 in
theorem ix_back {X R : ℕ} (hX : 16 ≤ X) (hR : 2 ≤ R) (F : ℝ → ℂ)
    (hl : ∀ x ∈ Set.Icc 0 (Real.log (5/4:ℝ)), ∀ y ∈ Set.Icc 0 (Real.log (5/4:ℝ)),
      ‖F x - F y‖ ≤ (X:ℝ)*|x-y|)
    (θ b C : ℝ) (hC : 1 ≤ C) (ht : |θ| ≤ 4/(R:ℝ))
    (he : (∑ j ∈ Icc 0 ⌊((R*X:ℕ):ℝ)*Real.log (5/4:ℝ)⌋₊,
      ‖F ((j:ℝ)/(R*X)) - charI (b+θ*j)‖^2) ≤ C*((R*X:ℕ):ℝ)/(R:ℝ)^2) :
    (∑ k ∈ Icc X (5*X/4),
      ‖F (Real.log ((k:ℝ)/X)) - charI (b+(θ*((R*X:ℕ):ℝ))*Real.log ((k:ℝ)/X))‖^2) ≤
        100*C*X/R := by
  rw [Nat.cast_mul] at he
  simp only [Nat.cast_mul]
  let S := Icc X (5*X/4)
  let J := Icc 0 ⌊(R:ℝ)*X*Real.log (5/4:ℝ)⌋₊
  let f := fun j : ℕ => ‖F ((j:ℝ)/(R*X)) - charI (b+θ*j)‖^2
  have hS : (S.card:ℝ) ≤ X := by
    apply Nat.cast_le.mpr
    unfold S
    rw [Nat.card_Icc]
    omega
  have hi : S.image (idx R X) ⊆ J := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact idx_mem hX hk
  have hj : (∑ k ∈ S, f (idx R X k)) ≤ C*((R:ℝ)*X)/(R:ℝ)^2 := by
    rw [← sum_image (idx_mono hX hR).injOn]
    exact (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => sq_nonneg _)).trans he
  have hr : 2 ≤ (R:ℝ) := by exact_mod_cast hR
  have hr' : 0 < (R:ℝ) := by linarith
  calc
    _ ≤ ∑ k ∈ S, (2 * f (idx R X k) + 50/(R:ℝ)^2) :=
      sum_le_sum fun k hk => one_error hX hR F hl θ b ht (log_mem hX hk)
    _ = 2 * (∑ k ∈ S, f (idx R X k)) + S.card*(50/(R:ℝ)^2) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ 2 * (C*((R:ℝ)*X)/(R:ℝ)^2) + X*(50/(R:ℝ)^2) := by gcongr
    _ ≤ _ := by
      field_simp
      have hp : 1 ≤ C*R := one_le_mul_of_one_le_of_one_le hC (by linarith)
      linarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg X)]

end Scan
end
