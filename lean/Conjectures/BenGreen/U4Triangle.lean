import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped ComplexConjugate BigOperators NNRat
namespace Midpoints
noncomputable section
variable {p n : ℕ} [Fact p.Prime]

abbrev V (p n : ℕ) := Fin n → ZMod p

def chi (z x : V p n) : ℂ := ZMod.stdAddChar (∑ i, z i * x i)
lemma chi_norm (z x : V p n) : ‖chi z x‖ = 1 := by
  simp [chi,ZMod.stdAddChar_apply]
lemma chi_plus (z x y : V p n) : chi z (x+y) = chi z x * chi z y := by
  simp only [chi,Pi.add_apply,mul_add,sum_add_distrib,AddChar.map_add_eq_mul]
lemma chi_sub (z x y : V p n) : chi z (x-y) = chi z x * conj (chi z y) := by
  rw [← Complex.inv_eq_conj (chi_norm z y)]
  simp only [chi,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv]
lemma orth (x : V p n) :
    (∑ z, chi z x) = if x = 0 then (p:ℂ)^n else 0 := by
  split
  · subst x
    simp [chi,AddChar.map_zero_eq_one,ZMod.card]
  · rename_i hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    let u : V p n := Pi.single i 1
    have hu : chi u x ≠ 1 := by
      unfold chi
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
      apply ZMod.injective_stdAddChar.ne
      simpa [u,Pi.single_apply,ite_mul] using hi
    have he : (∑ z, chi z x) * chi u x = ∑ z, chi z x := by
      rw [sum_mul,← Equiv.sum_comp (Equiv.addRight u) (fun z => chi z x)]
      exact sum_congr rfl fun z _ => by
        change chi z x * chi u x = chi (z+u) x
        simp only [chi,Pi.add_apply,add_mul,sum_add_distrib,AddChar.map_add_eq_mul]
    exact (mul_eq_zero.mp (by rw [mul_sub,mul_one,he,sub_self] :
      (∑ z, chi z x) * (chi u x-1) = 0)).resolve_right (sub_ne_zero.mpr hu)


lemma two_ne (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  rw [ne_eq,← Nat.cast_ofNat,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

lemma dbl_inj (hp : 5 ≤ p) : Function.Injective (fun x : V p n => x+x) := by
  intro a b he
  funext i
  have h := congrFun he i
  simp only [Pi.add_apply,← two_mul] at h
  exact mul_left_cancel₀ (two_ne hp) h


section averages
variable {I : Type} [Fintype I]

lemma en (f : I → ℂ) : ‖𝔼 x, f x‖ ≤ 𝔼 x, ‖f x‖ := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

lemma ec (f : I → ℂ) : conj (𝔼 x, f x) = 𝔼 x, conj (f x) := by
  simp only [Fintype.expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]

lemma cs (f g : I → ℂ) :
    ‖𝔼 x, f x * g x‖^2 ≤ (𝔼 x, ‖f x‖^2) * 𝔼 x, ‖g x‖^2 := by
  have h := en (fun x => f x * g x)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (expect_mul_sq_le_sq_mul_sq univ (fun x => ‖f x‖) (fun x => ‖g x‖))

lemma cs_one [Nonempty I] (f : I → ℂ) :
    ‖𝔼 x, f x‖^2 ≤ 𝔼 x, ‖f x‖^2 := by
  simpa [Fintype.expect_const] using cs f (fun _ => 1)

lemma norm_square (z : ℂ) : (↑(‖z‖^2) : ℂ) = z * conj z := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma norm_expect_sq (f : I → ℂ) :
    (↑(‖𝔼 i, f i‖^2) : ℂ) = 𝔼 i, 𝔼 j, f i * conj (f j) := by
  rw [norm_square,ec,Fintype.expect_mul_expect]

lemma norm_cast (a : ℝ) (ha : 0 ≤ a) : ‖(a:ℂ)‖ = a := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
end averages

def ft (f : V p n → ℂ) (z : V p n) := 𝔼 x, f x * chi z x

lemma expansion (f : V p n → ℂ) (x : V p n) :
    ∑ z, ft f z * conj (chi z x) = f x := by
  simp only [ft,expect_mul,mul_assoc,← chi_sub]
  rw [← expect_sum_comm]
  simp only [← mul_sum,orth,sub_eq_zero,mul_ite,mul_zero]
  rw [Fintype.expect_eq_sum_div_card]
  simp [ZMod.card]

lemma parseval (f : V p n → ℂ) :
    ∑ z, ‖ft f z‖^2 = 𝔼 x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_expect]
  simp only [norm_square]
  have he (z) : conj (ft f z) = 𝔼 x, conj (f x) * conj (chi z x) := by
    simp only [ft,ec,map_mul]
  simp only [he,mul_expect]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  simp_rw [mul_left_comm (ft f _) (conj (f x))]
  rw [← mul_sum,expansion,mul_comm]

def W (f : V p n → ℂ) (a z : V p n) :=
  𝔼 x, f (a+a-x) * conj (f x) * ZMod.stdAddChar (2 * ∑ i, z i * (x - a) i)

def g (f : V p n → ℂ) (a : V p n) := 𝔼 x, f (a+a-x) * conj (f x)

lemma g_zero (f : V p n → ℂ) (a : V p n) : W f a 0 = g f a := by
  simp [W,g,AddChar.map_zero_eq_one]

def amp (f : V p n → ℂ) (z : V p n) :=
  ft f z * conj (ft f (-z))

lemma chi_neg (z x : V p n) : chi (-z) x = conj (chi z x) := by
  rw [← Complex.inv_eq_conj (chi_norm z x)]
  simp only [chi,Pi.neg_apply,neg_mul,sum_neg_distrib,AddChar.map_neg_eq_inv]

lemma g_expand (f : V p n → ℂ) (a : V p n) :
    g f a = ∑ z, amp f z * conj (chi z (a+a)) := by
  have he (z) : amp f z * conj (chi z (a+a)) =
      𝔼 x, (ft f z * conj (chi z (a+a-x))) * conj (f x) := by
    have hh : conj (ft f (-z)) = 𝔼 x, conj (f x) * chi z x := by
      simp only [ft,ec,map_mul,chi_neg,starRingEnd_self_apply]
    rw [amp,hh,mul_expect,expect_mul]
    refine expect_congr rfl fun x _ => ?_
    rw [chi_sub,map_mul,starRingEnd_self_apply]
    ring
  simp only [he]
  rw [← expect_sum_comm]
  simp only [← sum_mul,expansion,g]

lemma amp_norm (f : V p n → ℂ) (hf : (𝔼 x, ‖f x‖^2) ≤ 1) :
    (∑ z, ‖amp f z‖) ≤ 1 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun z => ‖ft f z‖) (fun z => ‖ft f (-z)‖)
  have hn : (∑ z, ‖ft f (-z)‖^2) = ∑ z, ‖ft f z‖^2 :=
    Equiv.sum_comp (Equiv.neg _) (fun z => ‖ft f z‖^2)
  rw [hn,parseval] at h
  simp only [amp,norm_mul,RCLike.norm_conj]
  have h0 : 0 ≤ 𝔼 x, ‖f x‖^2 := expect_nonneg fun _ _ => sq_nonneg _
  nlinarith

lemma dbl (hp : 5 ≤ p) : Function.Bijective (fun x : V p n => x+x) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨dbl_inj hp,rfl⟩

def pt (x a : V p n) := a+a-x

lemma bij (hp : 5 ≤ p) (x : V p n) : Function.Bijective (pt x) :=
  (Equiv.subRight x).bijective.comp (dbl hp)

lemma bound_g (f : V p n → ℂ) (hf : (𝔼 x, ‖f x‖^2) ≤ 1) (x : V p n) :
    ‖g f x‖ ≤ 1 := by
  rw [g_expand]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,RCLike.norm_conj,chi_norm,mul_one]
  exact amp_norm f hf

def block (f : V p n → ℂ) (x a : V p n) := conj (g f a) * f (pt x a)

def mode (f : V p n → ℂ) (x c u v a : V p n) :=
  chi u (a+a) * conj (chi v ((x+c-a)+(x+c-a))) *
    (f (pt x a) * conj (f (pt x (x+c-a))))

lemma mode_bound (hp : 5 ≤ p) (f : V p n → ℂ) (x c u v : V p n)
    {b : ℝ} (hb : ∀ z, ‖W f c z‖ ≤ b) :
    ‖𝔼 a, mode f x c u v a‖ ≤ b := by
  obtain ⟨z,hz⟩ := (dbl hp (n := n)).surjective (-(u+v))
  change z+z = -(u+v) at hz
  let D := chi u (x+c) * conj (chi v (x+c))
  have hD : ‖D‖ = 1 := by simp only [D,norm_mul,RCLike.norm_conj,chi_norm,mul_one]
  have hc (w : V p n) : ZMod.stdAddChar (2 * ∑ i, z i * w i) =
      conj (chi u w) * conj (chi v w) := by
    have hh : ZMod.stdAddChar (2 * ∑ i, z i * w i) = chi (z+z) w := by
      simp only [chi,Pi.add_apply,add_mul,sum_add_distrib,two_mul]
    rw [hh,hz,chi_neg]
    simp only [chi,Pi.add_apply,add_mul,sum_add_distrib,AddChar.map_add_eq_mul,map_mul]
  have he : (𝔼 a, mode f x c u v a) = D * W f c z := by
    rw [W,mul_expect]
    refine Fintype.expect_bijective (fun a => pt x (x+c-a))
      ((bij hp x).comp (Equiv.subLeft (x+c)).bijective) _ _ fun a => ?_
    let y := pt x (x+c-a)
    have h1 : a+a = (x+c) - (y-c) := by unfold y pt; abel
    have h2 : (x+c-a)+(x+c-a) = (x+c) + (y-c) := by unfold y pt; abel
    have h3 : c+c-y = pt x a := by unfold y pt; abel
    rw [mode,h1,h2,h3,hc,chi_sub,chi_plus v (x+c) (y-c),map_mul]
    unfold D y
    ring
  rw [he,norm_mul,hD,one_mul]
  exact hb z

lemma small_peak (hp : 5 ≤ p) (f : V p n → ℂ) (hf : (𝔼 x, ‖f x‖^2) ≤ 1)
    (x c : V p n) {b : ℝ} (hb : 0 ≤ b) (hc : ∀ z, ‖W f c z‖ ≤ b) :
    ‖𝔼 a, block f x a * conj (block f x (x+c-a))‖ ≤ b := by
  have he (a : V p n) : block f x a * conj (block f x (x+c-a)) =
      ∑ u, ∑ v, (conj (amp f u) * amp f v) * mode f x c u v a := by
    rw [block,block,map_mul,starRingEnd_self_apply,g_expand,g_expand]
    simp only [map_sum,map_mul,starRingEnd_self_apply,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    unfold mode
    ring
  simp only [he,expect_sum_comm,← mul_expect]
  have hh := amp_norm f hf
  calc
    _ ≤ ∑ u, ∑ v, ‖amp f u‖ * ‖amp f v‖ * b := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun u _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_))
      rw [norm_mul,norm_mul,RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (mode_bound hp f x c u v hc) (by positivity)
    _ = (∑ u, ‖amp f u‖) * (∑ v, ‖amp f v‖) * b := by
      simp only [← sum_mul,← mul_sum]
    _ ≤ 1 * 1 * b := mul_le_mul_of_nonneg_right
      (mul_le_mul hh hh (by positivity) zero_le_one) hb
    _ = _ := by ring

def L (f : V p n → ℂ) (x : V p n) := 𝔼 a, block f x a
def cut (f : V p n → ℂ) (b : ℝ) (x : V p n) := if b ≤ ‖f x‖ then L f x else 0

lemma mean_g (hp : 5 ≤ p) (f : V p n → ℂ) :
    (𝔼 a, g f a) = (↑(‖𝔼 x, f x‖^2) : ℂ) := by
  rw [norm_expect_sq]
  unfold g
  rw [expect_comm,expect_comm univ univ (fun i j => f i * conj (f j))]
  refine expect_congr rfl fun x _ => ?_
  exact Fintype.expect_bijective (pt x) (bij hp x) _ _ (fun _ => rfl)

lemma mean_L (f : V p n → ℂ) :
    (𝔼 x, L f x * conj (f x)) = (↑(𝔼 a, ‖g f a‖^2) : ℂ) := by
  simp only [L,block,expect_mul,mul_assoc]
  rw [expect_comm,Complex.ofReal_expect]
  refine expect_congr rfl fun a _ => ?_
  rw [← mul_expect,norm_square,mul_comm]
  rfl

lemma bound_L (hp : 5 ≤ p) (f : V p n → ℂ) (hf : (𝔼 x, ‖f x‖^2) ≤ 1) (x : V p n) :
    ‖L f x‖ ≤ 1 := by
  have h : (𝔼 a, ‖f (pt x a)‖^2) ≤ 1 := by
    refine le_trans (le_of_eq ?_) hf
    exact Fintype.expect_bijective (pt x) (bij hp x) _ _ (fun _ => rfl)
  have hg : (𝔼 a, ‖conj (g f a)‖^2) ≤ 1 := by
    refine expect_le univ_nonempty fun a _ => ?_
    rw [RCLike.norm_conj]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (bound_g f hf a) 2
  have hh : ‖L f x‖^2 ≤ 1*1 := (cs _ _).trans
    (mul_le_mul hg h (expect_nonneg fun _ _ => sq_nonneg _) zero_le_one)
  nlinarith

lemma lower (hp : 5 ≤ p) (f : V p n → ℂ) (hf : (𝔼 x, ‖f x‖^2) ≤ 1)
    {t b : ℝ} (ht : 0 < t) (hft : t ≤ ‖𝔼 x, f x‖) (hb : 0 ≤ b) :
    t^8 ≤ (𝔼 x, ‖cut f b x‖^2) + 2*b := by
  let D := 𝔼 x, cut f b x * conj (f x)
  let E := 𝔼 x, L f x * conj (f x)
  have h1 : t^4 ≤ ‖E‖ := by
    have h := cs_one (g f)
    rw [mean_g hp,norm_cast _ (sq_nonneg _),← pow_mul] at h
    unfold E
    rw [mean_L,norm_cast _ (expect_nonneg fun _ _ => sq_nonneg _)]
    exact (pow_le_pow_left₀ ht.le hft 4).trans h
  have h2 : ‖E-D‖ ≤ b := by
    unfold E D
    rw [← expect_sub_distrib]
    refine (en _).trans (expect_le univ_nonempty fun x _ => ?_)
    unfold cut
    split
    · simpa using hb
    · rename_i h
      rw [zero_mul,sub_zero,norm_mul,RCLike.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (bound_L hp f hf x)).trans (le_of_not_ge h)
  have h3 : ‖D‖^2 ≤ (𝔼 x, ‖cut f b x‖^2) := by
    have h := cs (cut f b) (fun x => conj (f x))
    simp only [RCLike.norm_conj] at h
    exact h.trans (mul_le_of_le_one_right (expect_nonneg fun _ _ => sq_nonneg _) hf)
  have h4 : t^4 - ‖D‖ ≤ b := by linarith [norm_sub_norm_le E D]
  have h5 : t^4 ≤ 1 := by
    have h : t^2 ≤ 1 := (pow_le_pow_left₀ ht.le hft 2).trans ((cs_one f).trans hf)
    simpa [← pow_mul] using pow_le_pow_left₀ (sq_nonneg t) h 2
  have h6 := mul_le_mul h4 h5 (by positivity : 0 ≤ t^4) hb
  nlinarith [sq_nonneg (t^4-‖D‖)]

abbrev T (p n : ℕ) := V p n × V p n × V p n

section
variable {I K : Type} [Fintype I] [AddCommMonoid K] [Module ℚ≥0 K]
lemma avg3 (f : I × I × I → K) :
    (𝔼 z, f z) = 𝔼 x, 𝔼 a, 𝔼 d, f (x,a,d) := by
  rw [← univ_product_univ,expect_product]
  refine expect_congr rfl fun x _ => ?_
  rw [← univ_product_univ,expect_product]
end

open scoped Classical
def peak (f : V p n → ℂ) (b : ℝ) (c : V p n) := ∃ z, b ≤ ‖W f c z‖

def pair (f : V p n → ℂ) (b : ℝ) (q : T p n) :=
  if b ≤ ‖f q.1‖ then block f q.1 q.2.1 * conj (block f q.1 q.2.2) else 0

def kept (f : V p n → ℂ) (b : ℝ) (q : T p n) :=
  if peak f b (q.2.1 + q.2.2 - q.1) then pair f b q else 0

lemma pair_eq (f : V p n → ℂ) (b : ℝ) :
    ‖𝔼 q, pair f b q‖ = 𝔼 x, ‖cut f b x‖^2 := by
  have he : (𝔼 q, pair f b q) = (↑(𝔼 x, ‖cut f b x‖^2) : ℂ) := by
    rw [avg3,Complex.ofReal_expect]
    refine expect_congr rfl fun x _ => ?_
    by_cases h : b ≤ ‖f x‖
    · simp only [pair,h,ite_true,cut,L,norm_expect_sq]
    · simp [pair,cut,h]
  rw [he,norm_cast _ (expect_nonneg fun _ _ => sq_nonneg _)]

lemma discard (hp : 5 ≤ p) (f : V p n → ℂ) (hf : (𝔼 x, ‖f x‖^2) ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) :
    ‖(𝔼 q, pair f b q) - (𝔼 q, kept f b q)‖ ≤ b := by
  rw [← expect_sub_distrib,avg3]
  refine (en _).trans (expect_le univ_nonempty fun x _ => ?_)
  let r := fun (a d : V p n) => pair f b (x,a,d) - kept f b (x,a,d)
  have he (a : V p n) : (𝔼 d, r a d) = 𝔼 c, r a (x+c-a) := by
    symm
    exact Fintype.expect_bijective _ ((Equiv.subRight a).bijective.comp
      (Equiv.addLeft x).bijective) _ _ (fun _ => rfl)
  change ‖𝔼 a, 𝔼 d, r a d‖ ≤ b
  simp_rw [he]
  rw [expect_comm]
  refine (en _).trans (expect_le univ_nonempty fun c _ => ?_)
  have ht (a : V p n) : a+(x+c-a)-x = c := by abel
  by_cases hc : peak f b c
  · simpa [r,kept,ht,hc] using hb
  by_cases hx : b ≤ ‖f x‖
  · have hw (z) : ‖W f c z‖ ≤ b := le_of_not_ge fun h => hc ⟨z,h⟩
    simp only [r,kept,ht,hc,ite_false,sub_zero,pair,hx,ite_true]
    exact small_peak hp f hf x c hb hw
  · simpa [r,kept,pair,hx] using hb

def event (f : V p n → ℂ) (b : ℝ) (q : T p n) : Prop :=
  b ≤ ‖g f q.2.1‖ ∧ b ≤ ‖g f q.2.2‖ ∧ peak f b (q.2.1+q.2.2-q.1) ∧ b ≤ ‖f q.1‖

def weight (f : V p n → ℂ) (q : T p n) :=
  ‖f (pt q.1 q.2.1)‖ * ‖f (pt q.1 q.2.2)‖

lemma weight_sq (hp : 5 ≤ p) (f : V p n → ℂ) (hf : (𝔼 x, ‖f x‖^2) ≤ 1) :
    (𝔼 q, weight f q ^ 2) ≤ 1 := by
  rw [avg3]
  refine expect_le univ_nonempty fun x _ => ?_
  have h : (𝔼 a, ‖f (pt x a)‖^2) ≤ 1 :=
    le_trans (le_of_eq (Fintype.expect_bijective _ (bij hp x) _ _ (fun _ => rfl))) hf
  simp only [weight,mul_pow,← Fintype.expect_mul_expect]
  exact (mul_le_mul h h (expect_nonneg fun _ _ => sq_nonneg _) zero_le_one).trans (by norm_num)

lemma dominate (f : V p n → ℂ) (hf : (𝔼 x, ‖f x‖^2) ≤ 1) {b : ℝ} (hb : 0 ≤ b)
    (q : T p n) :
    ‖kept f b q‖ ≤ b * weight f q + (if event f b q then 1 else 0) * weight f q := by
  have hw : 0 ≤ weight f q := by unfold weight; positivity
  have h0 : 0 ≤ b * weight f q + (if event f b q then 1 else 0) * weight f q := by
    exact add_nonneg (mul_nonneg hb hw) (mul_nonneg (by split <;> norm_num) hw)
  rw [kept]
  split
  · rename_i hc
    rw [pair]
    split
    · rename_i hx
      rw [block,block,norm_mul,RCLike.norm_conj,norm_mul,norm_mul,
        RCLike.norm_conj,RCLike.norm_conj,mul_mul_mul_comm,← add_mul]
      apply mul_le_mul_of_nonneg_right _ hw
      have ha := bound_g f hf q.2.1
      have hd := bound_g f hf q.2.2
      split
      · exact (mul_le_mul ha hd (norm_nonneg _) zero_le_one).trans (by linarith)
      · rename_i h
        rw [add_zero]
        by_cases h1 : b ≤ ‖g f q.2.1‖
        · have h2 : ‖g f q.2.2‖ ≤ b := le_of_not_ge fun h2 => h ⟨h1,h2,hc,hx⟩
          exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans h2
        · exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans (le_of_not_ge h1)
    · rwa [norm_zero]
  · rwa [norm_zero]

lemma stat (hp : 5 ≤ p) (f : V p n → ℂ) (hf : (𝔼 x, ‖f x‖^2) ≤ 1)
    {t : ℝ} (ht : 0 < t) (hft : t ≤ ‖𝔼 x, f x‖) :
    t^16 / 4 ≤ 𝔼 q, if event f (t^8/8) q then (1:ℝ) else 0 := by
  let b := t^8/8
  let I := fun q => if event f b q then (1:ℝ) else 0
  have hb : 0 ≤ b := by unfold b; positivity
  have hw := weight_sq hp f hf
  have hu : (𝔼 q, weight f q) ≤ 1 := by
    have h := expect_mul_sq_le_sq_mul_sq univ (weight f) (fun _ => 1)
    simp only [mul_one,one_pow,Fintype.expect_const] at h
    nlinarith
  have hcs : (𝔼 q, I q * weight f q)^2 ≤ 𝔼 q, I q := by
    have h := expect_mul_sq_le_sq_mul_sq univ I (weight f)
    have he (q) : I q ^ 2 = I q := by unfold I; split <;> norm_num
    simp only [he] at h
    exact h.trans (mul_le_of_le_one_right (expect_nonneg fun q _ => by unfold I; split <;> simp) hw)
  have hkeep : ‖𝔼 q, kept f b q‖ ≤ b + 𝔼 q, I q * weight f q := by
    refine (en _).trans ((expect_le_expect fun q _ => dominate f hf hb q).trans ?_)
    rw [expect_add_distrib,← mul_expect]
    exact add_le_add_left (mul_le_of_le_one_right hb hu) _
  have h1 := lower hp f hf ht hft hb
  rw [← pair_eq] at h1
  have h2 := (norm_sub_norm_le _ _).trans (discard hp f hf hb)
  have h3 : t^8/2 ≤ 𝔼 q, I q * weight f q := by
    dsimp [b] at h1 h2 hkeep
    linarith
  refine le_trans (le_of_eq ?_) ((pow_le_pow_left₀ (by positivity) h3 2).trans hcs)
  ring

def coords (q : T p n) (i : Fin 3) :=
  if i = 0 then q.2.1 else if i = 1 then q.2.2 else q.2.1 + q.2.2 - q.1

lemma coord_bij (p n : ℕ) [Fact p.Prime] :
    Function.Bijective (coords (p:=p) (n:=n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨x,a,d⟩ ⟨y,c,e⟩ he
    have h1 : a = c := congrFun he 0
    have h2 : d = e := congrFun he 1
    have h3 : a+d-x = c+e-y := congrFun he 2
    subst c e
    rw [sub_right_inj.mp h3]
  · simp [T,pow_succ,mul_assoc]

end
end Midpoints
open Midpoints

theorem Conjectures.BenGreen.U4Triangle : (
by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    ∀ f : V → ℂ, (∑ x : V, ‖f x‖^2) ≤ N →
    ∀ t : ℝ, 0 < t →
    t ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x‖ →
    let dot := fun (a x : V) => ∑ i, a i * x i
    let e := fun z : ZMod p => (ZMod.stdAddChar z : ℂ)
    let W := fun m ξ : V => ((p : ℂ)^n)⁻¹ * ∑ x : V, f (2 • m - x) * star (f x) * e (2 * dot ξ (x - m))
    let _F := fun ξ : V => ((p : ℂ)^n)⁻¹ * ∑ x : V, f x * e (-dot ξ x)
    let b := t^8 / 8
    let ρ := t^16 / 4
    let good := fun z : Fin 3 → V => b ≤ ‖W (z 0) 0‖ ∧ b ≤ ‖W (z 1) 0‖ ∧
      (∃ η, b ≤ ‖W (z 2) η‖) ∧ b ≤ ‖f (z 0 + z 1 - z 2)‖
    ρ * N^3 ≤ ((Finset.univ.filter good).card : ℝ)) := by
  intro p _ hp n V N f hf t ht hft dot e W F b ρ good
  have hp0 : 0 < p := by omega
  have hn : 0 < N := by unfold N; positivity
  have he : (𝔼 x, ‖f x‖^2) ≤ 1 := by
    rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity),one_mul]
    simpa only [V,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using hf
  have ha : t ≤ ‖𝔼 x, f x‖ := by
    rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
    simpa only [V,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using hft
  have hW (m z : V) : W m z = Midpoints.W f m z := by
    unfold W Midpoints.W
    rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
    simp only [V,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,two_nsmul]
    rfl
  have hstat : ρ ≤ 𝔼 z, if good z then (1:ℝ) else 0 := by
    refine (stat hp f he ht ha).trans (le_of_eq ?_)
    refine Fintype.expect_bijective _ (coord_bij p n) _ _ fun q => ?_
    have h0 : coords q 0 = q.2.1 := rfl
    have h1 : coords q 1 = q.2.2 := rfl
    have h2 : coords q 2 = q.2.1 + q.2.2 - q.1 := rfl
    simp only [good,h0,h1,h2,hW,g_zero,sub_sub_cancel,event,peak,b]
    congr 1
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one] at hstat
  have hc : (Fintype.card (Fin 3 → V):ℝ) = N^3 := by simp [N,V,ZMod.card]
  rw [hc,le_div_iff₀ (by positivity)] at hstat
  exact hstat
