import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Module
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace GramRecip
open Finset Filter
open scoped Topology ComplexConjugate

def pulse (x : ℝ) := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
def curve (z : ℝ) (n : ℕ) := pulse (z / n)

lemma pulse_norm (x : ℝ) : ‖pulse x‖ = 1 := by
  rw [pulse, show 2 * Real.pi * Complex.I * (x : ℂ) =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma curve_norm (z : ℝ) (n : ℕ) : ‖curve z n‖ = 1 := pulse_norm _

lemma pulse_sub (x y : ℝ) : pulse x * conj (pulse y) = pulse (x-y) := by
  rw [pulse,pulse,pulse,← Complex.exp_conj,← Complex.exp_add,map_mul,map_mul,map_mul,map_ofNat,
    Complex.conj_ofReal,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_sub]
  congr 1
  ring

def Vdc (C : ℝ) : Prop :=
  ∀ a b : ℤ, a < b →
    ∀ lam α : ℝ, 0 < lam → 1 ≤ α →
      ∀ f : ℝ → ℝ,
        ContDiffOn ℝ 2 f (Set.Icc (a : ℝ) (b : ℝ)) →
        (∀ x ∈ Set.Icc (a : ℝ) (b : ℝ),
          lam ≤ |deriv (deriv f) x| ∧ |deriv (deriv f) x| ≤ α * lam) →
        ‖Finset.sum (Finset.Ioc a b) (fun n : ℤ =>
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ)))‖ ≤
          C * (α * ((b - a : ℤ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam)

lemma curve_deriv (z : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun t : ℝ => z/t)) x = 2*z/x^3 := by
  have hh : deriv (fun t : ℝ => z/t) =ᶠ[𝓝 x] (fun t => -z / t^2) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    simpa only [zero_mul, mul_one, zero_sub] using!
      ((hasDerivAt_const y z).div (hasDerivAt_id' y) hy.ne').deriv
  rw [hh.deriv_eq]
  have h := ((hasDerivAt_const x (-z)).div ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 hx.ne')).deriv
  convert h using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma curve_range {a b : ℕ} (z : ℝ) :
    (∑ n ∈ Ioc a b, curve z n) =
      ∑ n ∈ Ioc (a:ℤ) (b:ℤ), pulse (z / n) := by
  apply sum_bij' (fun (n : ℕ) _ => (n:ℤ)) (fun (n : ℤ) _ => n.toNat)
  · intro i hi; simp only [mem_Ioc] at *; omega
  · intro i hi; simp only [mem_Ioc] at *; omega
  · intro i _;simp
  · intro i hi;simp only [mem_Ioc] at *; omega
  · intro i _; simp [curve]

variable {C N z D : ℝ}

lemma curve_interval (hc : 0 < C) (h : Vdc C) (hN : 0 < N) (hD : 0 < D)
    (hlo : D^2*N ≤ 2*|z|) (hhi : 2*|z| *D^2 ≤ N^3)
    {a b : ℕ} (ha : N/2 ≤ a) (hb : (b:ℝ) ≤ N) (hab : a < b) :
    ‖∑ n ∈ Ioc a b, curve z n‖ ≤ 9*C*(N/D) := by
  let lam := 2*|z|/N^3
  have hl : 0 < lam := div_pos (lt_of_lt_of_le (by positivity) hlo) (by positivity)
  have hl₁ : (D/N)^2 ≤ lam := by
    unfold lam
    rw [div_pow]
    field_simp
    exact hlo
  have hl₂ : lam ≤ (1/D)^2 := by
    unfold lam
    rw [div_pow, one_pow]
    field_simp
    exact hhi
  have hs : D/N ≤ Real.sqrt lam := (Real.le_sqrt (by positivity) hl.le).mpr hl₁
  have ht : Real.sqrt lam ≤ 1/D := (Real.sqrt_le_iff.mpr ⟨by positivity,hl₂⟩)
  have hu : 1/Real.sqrt lam ≤ N/D := by
    rw [div_le_div_iff₀ (by positivity) hD]
    linarith [(div_le_iff₀ hN).mp hs]
  have hr {x : ℝ} (hx : x ∈ Set.Icc ((a:ℤ):ℝ) ((b:ℤ):ℝ)) : N/2 ≤ x ∧ x ≤ N := by
    simp only [Set.mem_Icc, Int.cast_natCast] at hx
    exact ⟨ha.trans hx.1,hx.2.trans hb⟩
  have hf : ContDiffOn ℝ 2 (fun x : ℝ => z/x) (Set.Icc ((a:ℤ):ℝ) ((b:ℤ):ℝ)) :=
    contDiffOn_const.div contDiffOn_id (fun x hx => ne_of_gt (by linarith [(hr hx).1] : 0 < x))
  have h2 (x : ℝ) (hx : x ∈ Set.Icc ((a:ℤ):ℝ) ((b:ℤ):ℝ)) :
      lam ≤ |deriv (deriv (fun x : ℝ => z/x)) x| ∧
      |deriv (deriv (fun x : ℝ => z/x)) x| ≤ 8*lam := by
    obtain ⟨hl',hr'⟩ := hr hx
    have hp : 0 < x := by linarith
    rw [curve_deriv z hp,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by positivity : (0:ℝ)<x^3)]
    refine ⟨div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hp.le hr' 3),?_⟩
    calc
      _ ≤ 2*|z|/(N/2)^3 := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hl' 3)
      _ = _ := by unfold lam;ring
  rw [curve_range]
  have hx := h (a:ℤ) b (by exact_mod_cast hab) lam 8 hl (by norm_num) _ hf h2
  apply hx.trans
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have hr₁ : 8*((b:ℝ)-a)*Real.sqrt lam ≤ 8*N*(1/D) :=
    mul_le_mul (by linarith) ht (by positivity) (by positivity)
  rw [show 9*C*(N/D)=C*(8*N*(1/D)+N/D) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add hr₁ hu) hc.le

end GramRecip
end

noncomputable section
namespace GramRecip
open Finset

def Segment (s : Finset ℕ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ n : ℕ, a ≤ n → n ≤ b → n ∈ s

variable {C N z D : ℝ}

lemma curve_segment (hc : 0 < C) (h : Vdc C) (hN : 0 < N) (hD : 0 < D) (hDN : D ≤ N)
    (hlo : D^2*N ≤ 2*|z|) (hhi : 2*|z| *D^2 ≤ N^3)
    (s : Finset ℕ) (hs : Segment s) (ht : ∀ n ∈ s, N/2 ≤ n ∧ (n:ℝ) ≤ N) :
    ‖∑ n ∈ s, curve z n‖ ≤ (1+9*C)*(N/D) := by
  rcases s.eq_empty_or_nonempty with he|he
  · rw [he,sum_empty,norm_zero]
    positivity
  let a := s.min' he
  let b := s.max' he
  have ha : a ∈ s := min'_mem s he
  have hb : b ∈ s := max'_mem s he
  have heq : s=insert a (Ioc a b) := by
    ext n
    rw [mem_insert,mem_Ioc]
    constructor
    · intro hn
      rcases (show a ≤ n from min'_le s n hn).eq_or_lt with hh|hh
      · exact .inl hh.symm
      exact .inr ⟨hh,le_max' s n hn⟩
    · rintro (rfl|⟨hn,hn'⟩)
      · exact ha
      exact hs a ha b hb n hn.le hn'
  have h₁ : (1:ℝ) ≤ N/D := (one_le_div hD).mpr hDN
  have h₂ : ‖∑ n ∈ Ioc a b, curve z n‖ ≤ 9*C*(N/D) := by
    rcases lt_or_ge a b with hab|hab
    · exact curve_interval hc h hN hD hlo hhi (ht a ha).1 (ht b hb).2 hab
    rw [Ioc_eq_empty_of_le hab, sum_empty,norm_zero]
    positivity
  rw [heq,sum_insert (by simp)]
  apply (norm_add_le _ _).trans
  rw [curve_norm,add_mul,one_mul]
  exact add_le_add h₁ h₂

structure Reg (X Y : ℝ) (H : ℕ) : Prop where
  xpos : 0 < X
  hpos : 1 ≤ H
  big : (H:ℝ)^8 ≤ Real.sqrt X
  low : (H:ℝ)^8*Real.sqrt X*X ≤ 2*Y
  high : 2*Y*(H:ℝ)^9 ≤ Real.sqrt X*X^2

variable {X Y : ℝ} {H : ℕ}

namespace Reg

lemma h1 (r : Reg X Y H) : (1:ℝ) ≤ H := by exact_mod_cast r.hpos
lemma hp (r : Reg X Y H) : (0:ℝ) < H := one_pos.trans_le r.h1
lemma s1 (r : Reg X Y H) : 1 ≤ Real.sqrt X :=
  (one_le_pow₀ r.h1).trans r.big
lemma sp (r : Reg X Y H) : 0 < Real.sqrt X := one_pos.trans_le r.s1
lemma x1 (r : Reg X Y H) : 1 ≤ X := by
  nlinarith [Real.sq_sqrt r.xpos.le, r.s1]
lemma yp (r : Reg X Y H) : 0 < Y := by
  have h : 0 < (H:ℝ)^8*Real.sqrt X*X := by positivity [r.hp,r.xpos]
  linarith [r.low]
lemma h2 (r : Reg X Y H) : (H:ℝ)^2 ≤ Real.sqrt X :=
  (pow_le_pow_right₀ r.h1 (by norm_num : 2 ≤ 8)).trans r.big
lemma h4 (r : Reg X Y H) : (H:ℝ)^4 ≤ Real.sqrt X :=
  (pow_le_pow_right₀ r.h1 (by norm_num : 4 ≤ 8)).trans r.big

lemma phase_bounds (r : Reg X Y H) {p q j : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqs : q ≤ Real.sqrt X)
    (hpq : p^2 ≤ Real.sqrt X*q) (hj : 1 ≤ j) (hh : j ≤ H) :
    (X/p ≥ Real.sqrt X) ∧
    ((H:ℝ)^4)^2*(X/p) ≤ 2*|-(Y*j)/(p*q)| ∧
    2*|-(Y*j)/(p*q)| *((H:ℝ)^4)^2 ≤ (X/p)^3 := by
  have hjp := one_pos.trans_le hj
  have hps : p ≤ Real.sqrt X := by
    nlinarith [r.sp,mul_le_mul_of_nonneg_left hqs r.sp.le]
  rw [abs_div,abs_neg,abs_of_pos (by positivity [r.yp] : 0 < Y*j),abs_of_pos (mul_pos hp hq),
    ← pow_mul,show 4*2=8 by norm_num]
  refine ⟨(le_div_iff₀ hp).mpr (by nlinarith [mul_le_mul_of_nonneg_left hps r.sp.le, Real.sq_sqrt r.xpos.le]),?_,?_⟩
  · have hl : (H:ℝ)^8*X*q ≤ 2*(Y*j) := by
      calc
        _ ≤ (H:ℝ)^8*X*Real.sqrt X := mul_le_mul_of_nonneg_left hqs (by positivity [r.xpos])
        _ = (H:ℝ)^8*Real.sqrt X*X := by ring
        _ ≤ 2*Y := r.low
        _ ≤ _ := by nlinarith [r.yp]
    field_simp
    linarith only [hl]
  · have hu : 2*(Y*j)*(H:ℝ)^8*p^2 ≤ X^3*q := by
      calc
        _ ≤ 2*(Y*H)*(H:ℝ)^8*(Real.sqrt X*q) := by gcongr <;> positivity [r.yp]
        _ = (2*Y*(H:ℝ)^9)*Real.sqrt X*q := by ring
        _ ≤ (Real.sqrt X*X^2)*Real.sqrt X*q := by gcongr ?_ * _ * _;exact r.high
        _ = (Real.sqrt X)^2*X^2*q := by ring
        _ = _ := by rw [Real.sq_sqrt r.xpos.le];ring
    field_simp
    linarith only [hu]

end Reg

lemma recip_bound (hc : 0 < C) (h : Vdc C) (r : Reg X Y H) {p q j : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqs : q ≤ Real.sqrt X)
    (hpq : p^2 ≤ Real.sqrt X*q) (hj : 1 ≤ j) (hh : j ≤ H)
    (s : Finset ℕ) (hs : Segment s) (ht : ∀ n ∈ s, X/2 ≤ p*n ∧ p*n ≤ X) :
    ‖∑ n ∈ s, curve (-(Y*j)/(p*q)) n‖ ≤ (1+9*C)*((X/p)/(H:ℝ)^4) := by
  obtain ⟨h₁,h₂,h₃⟩ := r.phase_bounds hp hq hqs hpq hj hh
  refine curve_segment hc h (by positivity [r.xpos]) (by positivity [r.hp]) (r.h4.trans h₁)
    h₂ h₃ s hs ?_
  intro n hn
  rw [div_right_comm X p 2,div_le_iff₀ hp,le_div_iff₀ hp,mul_comm (n:ℝ)]
  exact ht n hn

end GramRecip
end

noncomputable section
namespace GramRecip
open Finset
open scoped ComplexConjugate

def idx (X : ℝ) := Icc 1 ⌊X⌋₊
def ell (X : ℝ) := 1 + Real.log X
structure Band (X : ℝ) (s : Finset ℕ) : Prop where
  seg : Segment s
  lim : ∀ n ∈ s, X/2 ≤ n ∧ (n:ℝ) ≤ X

variable {X Y C : ℝ} {H n m p q : ℕ} {s : Finset ℕ}

lemma idx_mem (hX : 0 ≤ X) : n ∈ idx X ↔ 1 ≤ n ∧ (n:ℝ) ≤ X := by
  simp only [idx,mem_Icc,Nat.le_floor_iff hX]
lemma idx_mono (hX : 0 ≤ X) (hm : 1 ≤ m) (hn : m ≤ n) (h : n ∈ idx X) : m ∈ idx X :=
  (idx_mem hX).mpr ⟨hm,(Nat.cast_le.mpr hn).trans ((idx_mem hX).mp h).2⟩
lemma idx_seg (X : ℝ) : Segment (idx X) := by
  intro a ha b hb n ha' hb'
  exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1.trans ha',hb'.trans (mem_Icc.mp hb).2⟩
lemma Band.sub (hX : 0 < X) (b : Band X s) : s ⊆ idx X := by
  intro n hn
  obtain ⟨hl,hu⟩ := b.lim n hn
  exact (idx_mem hX.le).mpr ⟨Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hl;linarith),hu⟩

lemma ell_one (hx : 1 ≤ X) : 1 ≤ ell X := le_add_of_nonneg_right (Real.log_nonneg hx)
lemma idx_harmonic (hx : 1 ≤ X) : (∑ n ∈ idx X, X/n) ≤ X*ell X := by
  have h := harmonic_floor_le_one_add_log X hx
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  simpa only [idx, ell, mul_sum,div_eq_mul_inv] using mul_le_mul_of_nonneg_left h (zero_le_one.trans hx)
lemma idx_size (hx : 0 ≤ X) : ((idx X).card:ℝ) ≤ X := by
  simpa [idx] using Nat.floor_le hx

def pick (s : Finset ℕ) (Y : ℝ) (i : ℕ) : ℂ := if i ∈ s then curve (-Y) i else 0
def row (X : ℝ) (s : Finset ℕ) (p : ℕ) := (idx X).filter (fun n => p*n ∈ s)
def both (X : ℝ) (s : Finset ℕ) (p q : ℕ) := (row X s p).filter (fun n => q*n ∈ s)
def corr (X Y : ℝ) (s : Finset ℕ) (p q : ℕ) :=
  ∑ n ∈ idx X, pick s Y (p*n) * conj (pick s Y (q*n))

lemma row_seg (b : Band X s) (p : ℕ) : Segment (row X s p) := by
  intro i hi j hj n h₁ h₂
  obtain ⟨hi',hi''⟩ := mem_filter.mp hi
  obtain ⟨hj',hj''⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨idx_seg X _ hi' _ hj' _ h₁ h₂,
    b.seg _ hi'' _ hj'' _ (Nat.mul_le_mul_left p h₁) (Nat.mul_le_mul_left p h₂)⟩
lemma both_seg (b : Band X s) (p q : ℕ) : Segment (both X s p q) := by
  intro i hi j hj n h₁ h₂
  obtain ⟨hi',hi''⟩ := mem_filter.mp hi
  obtain ⟨hj',hj''⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨row_seg b p _ hi' _ hj' _ h₁ h₂,
    b.seg _ hi'' _ hj'' _ (Nat.mul_le_mul_left q h₁) (Nat.mul_le_mul_left q h₂)⟩
lemma row_band (b : Band X s) (hn : n ∈ row X s p) : X/2 ≤ (p:ℝ)*n ∧ (p:ℝ)*n ≤ X := by
  simpa only [Nat.cast_mul] using b.lim _ (mem_filter.mp hn).2
lemma row_size (b : Band X s) (hx : 0 < X) (hp : 0 < p) :
    ((row X s p).card:ℝ) ≤ X/p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hsub : row X s p ⊆ idx (X/p) := by
    intro n hn
    apply (idx_mem (by positivity)).mpr
    exact ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,(le_div_iff₀ hp').mpr (by
      rw [mul_comm]; exact (row_band b hn).2)⟩
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (idx_size (by positivity))
lemma pick_sum (f : ℕ → ℂ) :
    (∑ n ∈ idx X, f n * pick s Y (p*n)) =
      ∑ n ∈ row X s p, f n * curve (-(Y*1)/((p:ℝ)*1)) n := by
  rw [row,sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hn : p*n ∈ s
  · simp only [pick,hn,ite_true,curve,Nat.cast_mul,mul_one,div_mul_eq_div_div]
  · simp [pick,hn]

lemma corr_eq (hp : 0 < p) (hq : 0 < q) :
    corr X Y s p q =
      ∑ n ∈ both X s p q, curve (-(Y*((q:ℝ)-p))/((p:ℝ)*q)) n := by
  rw [corr,both,row,sum_filter,sum_filter]
  apply sum_congr rfl
  intro n hn
  by_cases hp' : p*n ∈ s
  · by_cases hq' : q*n ∈ s
    · simp only [pick,hp',hq',ite_true,curve,Nat.cast_mul,pulse_sub]
      have hn' := (mem_Icc.mp hn).1
      have hn0 : 0 < n := hn'
      congr 1
      field_simp
      ring
    simp [pick,hp',hq']
  simp [pick,hp']

lemma corr_flip : ‖corr X Y s p q‖ = ‖corr X Y s q p‖ := by
  rw [← Complex.norm_conj (corr X Y s p q)]
  simp only [corr,map_sum,map_mul,starRingEnd_self_apply]
  simp_rw [mul_comm (conj _)]

lemma corr_diag (b : Band X s) (hx : 0 < X) (hp : 0 < p) :
    ‖corr X Y s p p‖ ≤ X/p := by
  rw [corr_eq hp hp]
  apply (norm_sum_le _ _).trans
  simp only [curve_norm,sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (row_size b hx hp)

lemma corr_off (hc : 0 < C) (h : Vdc C) (r : Reg X Y H) (b : Band X s)
    (hp : 0 < p) (hpq : p < q) (hh : q ≤ p+H) (hqs : (q:ℝ) ≤ Real.sqrt X) :
    ‖corr X Y s p q‖ ≤ (1+9*C)*((X/p)/(H:ℝ)^4) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (p:ℝ)+1 ≤ q := by exact_mod_cast hpq
  have hh' : (q:ℝ) ≤ p+H := by exact_mod_cast hh
  rw [corr_eq hp (hp.trans hpq)]
  exact recip_bound hc h r hp' (by linarith) hqs
    (by nlinarith [r.sp]) (by linarith) (by linarith)
    _ (both_seg b p q) fun _ hn => row_band b (mem_filter.mp hn).1

end GramRecip
end

noncomputable section
namespace GramRecip
open Finset
open scoped ComplexConjugate

def small (X : ℝ) (H : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, a p ≠ 0 → H < p ∧ (p:ℝ) ≤ Real.sqrt X ∧ |a p| ≤ ell X

def shifted (s : Finset ℕ) (Y : ℝ) (a : ℕ → ℝ) (H n m : ℕ) :=
  ∑ h ∈ range H, (a (m+h):ℂ)*pick s Y ((m+h)*n)

variable {X Y C : ℝ} {H n m p q : ℕ} {s : Finset ℕ} {a : ℕ → ℝ}

lemma complex_sq (x : ℂ) : ((‖x‖^2:ℝ):ℂ) = x * conj x := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
lemma expand_shift (X Y : ℝ) (s : Finset ℕ) (a : ℕ → ℝ) (H m : ℕ) :
    ((∑ n ∈ idx X, ‖shifted s Y a H n m‖^2 : ℝ):ℂ) =
      ∑ h ∈ range H, ∑ k ∈ range H,
        (a (m+h):ℂ)*a (m+k)*corr X Y s (m+h) (m+k) := by
  conv_rhs => rw [sum_comm]
  simp only [Complex.ofReal_sum,complex_sq,shifted,map_sum,map_mul,Complex.conj_ofReal,
    mul_sum,sum_mul,corr]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro n _
  ring

lemma off_any (hc : 0 < C) (h : Vdc C) (r : Reg X Y H) (b : Band X s)
    (hm : 1 ≤ m) (hp : m ≤ p) (hq : m ≤ q)
    (hp' : p ≤ m+H) (hq' : q ≤ m+H)
    (hps : (p:ℝ) ≤ Real.sqrt X) (hqs : (q:ℝ) ≤ Real.sqrt X)
    (hne : p ≠ q) :
    ‖corr X Y s p q‖ ≤ (1+9*C)*((X/m)/(H:ℝ)^4) := by
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · apply (corr_off hc h r b (hm.trans hp) hlt (by omega) hqs).trans
    gcongr; positivity [r.xpos]
  rw [corr_flip]
  apply (corr_off hc h r b (hm.trans hq) hlt (by omega) hps).trans
  gcongr; positivity [r.xpos]

lemma pair_bound (hc : 0 < C) (h : Vdc C) (r : Reg X Y H) (b : Band X s)
    (ha : small X H a) (hm : 1 ≤ m) {j k : ℕ} (hj : j ∈ range H) (hk : k ∈ range H) :
    ‖(a (m+j):ℂ)*a (m+k)*corr X Y s (m+j) (m+k)‖ ≤
      ell X ^ 2*(1+9*C)*(X/m)*((if j=k then 1 else 0) + 1/(H:ℝ)^4) := by
  have hX := r.xpos
  have hH := r.hp
  by_cases hj0 : a (m+j) = 0
  · rw [hj0,Complex.ofReal_zero,zero_mul,zero_mul,norm_zero]
    split <;> positivity
  by_cases hk0 : a (m+k) = 0
  · rw [hk0,Complex.ofReal_zero,mul_zero,zero_mul,norm_zero]
    split <;> positivity
  obtain ⟨_,hp,hp'⟩ := ha _ hj0
  obtain ⟨_,hq,hq'⟩ := ha _ hk0
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have hw : |a (m+j)| * |a (m+k)| ≤ ell X^2 := by
    rw [sq]; exact mul_le_mul hp' hq' (abs_nonneg _) ((abs_nonneg _).trans hp')
  apply (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
  by_cases he : j=k
  · subst k
    rw [ite_eq_left rfl]
    have hh : ‖corr X Y s (m+j) (m+j)‖ ≤ X/m :=
      (corr_diag b hX (by omega)).trans (by gcongr; omega)
    calc
      _ ≤ ell X^2 * (X/m) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = ell X^2 * 1 * (X/m) * 1 := by ring
      _ ≤ _ := by gcongr <;> linarith [show (0:ℝ) ≤ 1/(H:ℝ)^4 by positivity]
  rw [ite_eq_right he,zero_add]
  have hh := off_any (p:=m+j) (q:=m+k) hc h r b hm (by omega) (by omega)
    (by have := mem_range.mp hj;omega) (by have := mem_range.mp hk;omega) hp hq (by omega)
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg (ell X))).trans_eq (by ring)

lemma moment (hc : 0 < C) (h : Vdc C) (r : Reg X Y H) (b : Band X s)
    (ha : small X H a) (hm : 1 ≤ m) :
    (∑ n ∈ idx X, ‖shifted s Y a H n m‖^2) ≤
      (2*H)*ell X^2*(1+9*C)*(X/m) := by
  let B := ell X ^ 2*(1+9*C)*(X/m)
  have hB : 0 ≤ B := by unfold B; positivity [r.xpos]
  have ht : (∑ n ∈ idx X, ‖shifted s Y a H n m‖^2) =
      ‖((∑ n ∈ idx X, ‖shifted s Y a H n m‖^2:ℝ):ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [ht,expand_shift]
  apply (norm_sum_le _ _).trans
  suffices hsum : (∑ j ∈ range H, ∑ k ∈ range H,
      B*((if j=k then 1 else 0) + 1/(H:ℝ)^4)) ≤ (2*H)*ell X^2*(1+9*C)*(X/m) by
    apply le_trans _ hsum
    apply sum_le_sum
    intro j hj
    exact (norm_sum_le _ _).trans (sum_le_sum (fun _ hk => pair_bound hc h r b ha hm hj hk))
  have hu : (H:ℝ)*(1/(H:ℝ)^4) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity [r.hp]),one_mul]
    exact le_self_pow₀ r.h1 (by norm_num)
  have hs (j : ℕ) (hj : j ∈ range H) :
      (∑ k ∈ range H, B*((if j=k then 1 else 0) + 1/(H:ℝ)^4)) ≤ B*2 := by
    rw [← mul_sum,sum_add_distrib]
    simp only [sum_ite_eq,ite_eq_left hj,sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) hB
  apply (sum_le_sum hs).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by unfold B; ring)

end GramRecip
end

noncomputable section
namespace GramRecip
open Finset

def pairSet (X : ℝ) := ((idx X) ×ˢ (idx X)).filter (fun u => u.1*u.2 ≤ ⌊X⌋₊)
def bil (X Y : ℝ) (s : Finset ℕ) (a b : ℕ → ℝ) :=
  ∑ n ∈ idx X, (b n:ℂ) * ∑ p ∈ idx X, (a p:ℂ) * pick s Y (p*n)

variable {X Y C : ℝ} {H n m p q j : ℕ} {s : Finset ℕ} {a b : ℕ → ℝ}

lemma pairSet_size (hx : 1 ≤ X) : ((pairSet X).card:ℝ) ≤ X*ell X := by
  have hx' : 0 ≤ X := zero_le_one.trans hx
  calc
    _ = ∑ _ ∈ pairSet X, (1:ℝ) := by simp
    _ = ∑ m ∈ idx X, ∑ _ ∈ (idx X).filter (fun n => m*n ≤ ⌊X⌋₊), (1:ℝ) := by
      rw [pairSet,sum_filter,sum_product]
      simp only [sum_filter]
    _ ≤ ∑ m ∈ idx X, X/m := by
      apply sum_le_sum
      intro m hm
      have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m from (mem_Icc.mp hm).1)
      have hs : (idx X).filter (fun n => m*n ≤ ⌊X⌋₊) ⊆ idx (X/m) := by
        intro n hn
        obtain ⟨hn₁,hn₂⟩ := mem_filter.mp hn
        apply (idx_mem (by positivity)).mpr
        rw [le_div_iff₀ hp,mul_comm,← Nat.cast_mul]
        exact ⟨(mem_Icc.mp hn₁).1,(Nat.le_floor_iff hx').mp hn₂⟩
      simpa only [sum_const,nsmul_eq_mul,mul_one] using
        ((Nat.cast_le.mpr (card_le_card hs)).trans (idx_size (by positivity)))
    _ ≤ _ := idx_harmonic hx

lemma pick_large (hX : 0 < X) (hs : Band X s) (hn : ⌊X⌋₊ < n) : pick s Y n = 0 := by
  have he : n ∉ s := fun he => not_lt_of_ge (mem_Icc.mp (hs.sub hX he)).2 hn
  simp [pick,he]

lemma map_shift (hs : Band X s) (r : Reg X Y H) (ha : small X H a)
    (hn : n ∈ idx X) (hj : j ∈ range H) :
    (∑ m ∈ idx X, (a (m+j):ℂ)*pick s Y ((m+j)*n)) =
      ∑ p ∈ idx X, (a p:ℂ)*pick s Y (p*n) := by
  let f (p : ℕ) := (a p:ℂ)*pick s Y (p*n)
  calc
    _ = ∑ m ∈ (idx X).filter (fun m => m+j ≤ ⌊X⌋₊), f (m+j) := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro m hm hh
      have h : ⌊X⌋₊ < m+j := lt_of_not_ge fun h => hh (mem_filter.mpr ⟨hm,h⟩)
      have h' := h.trans_le (Nat.le_mul_of_pos_right (m+j) (show 0 < n from (mem_Icc.mp hn).1))
      unfold f
      rw [pick_large r.xpos hs h',mul_zero]
    _ = ∑ p ∈ (idx X).filter (fun p => j < p), f p := by
      apply sum_bij' (fun (i : ℕ) _ => i+j) (fun (i : ℕ) _ => i-j)
      · intro i hi; simp only [mem_filter,idx,mem_Icc] at *; omega
      · intro i hi; simp only [mem_filter,idx,mem_Icc] at *; omega
      · intro i _; omega
      · intro i hi; simp only [mem_filter] at hi; omega
      · intro i _; rfl
    _ = _ := by
      refine sum_subset (filter_subset _ _) ?_
      intro p hp hh
      have h : a p = 0 := by
        by_contra h
        exact hh (mem_filter.mpr ⟨hp,(mem_range.mp hj).trans (ha p h).1⟩)
      simp [f,h]

lemma shift_bil (hs : Band X s) (r : Reg X Y H) (ha : small X H a) (b : ℕ → ℝ) :
    (∑ u ∈ pairSet X, (b u.2:ℂ)*shifted s Y a H u.2 u.1) = (H:ℂ)*bil X Y s a b := by
  have hsup (u : ℕ × ℕ) (_hu : u ∈ idx X ×ˢ idx X) (hh : u ∉ pairSet X) :
      (b u.2:ℂ)*shifted s Y a H u.2 u.1 = 0 := by
    have h : ⌊X⌋₊ < u.1*u.2 := lt_of_not_ge fun h => hh (mem_filter.mpr ⟨_hu,h⟩)
    unfold shifted
    rw [sum_eq_zero, mul_zero]
    intro i _
    have h' := h.trans_le (Nat.mul_le_mul_right u.2 (Nat.le_add_right u.1 i))
    rw [pick_large r.xpos hs h',mul_zero]
  rw [sum_subset (show pairSet X ⊆ idx X ×ˢ idx X from filter_subset _ _) hsup,
    sum_product,sum_comm,bil,mul_sum]
  apply sum_congr rfl
  intro n hn
  dsimp only
  rw [← mul_sum, mul_left_comm]
  congr 1
  unfold shifted
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ range H, ∑ p ∈ idx X, (a p:ℂ)*pick s Y (p*n) :=
      sum_congr rfl (fun _ hj => map_shift hs r ha hn hj)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

lemma shift_energy (hc : 0 < C) (h : Vdc C) (r : Reg X Y H) (hs : Band X s)
    (ha : small X H a) :
    (∑ u ∈ pairSet X, ‖shifted s Y a H u.2 u.1‖^2) ≤
      (2*H)*ell X^2*(1+9*C)*(X*ell X) := by
  apply (sum_le_sum_of_subset_of_nonneg
    (show pairSet X ⊆ idx X ×ˢ idx X from filter_subset _ _)
    (fun _ _ _ => sq_nonneg _)).trans
  rw [sum_product]
  apply (sum_le_sum (fun m hm => moment hc h r hs ha (show 1 ≤ m from (mem_Icc.mp hm).1))).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (idx_harmonic r.x1) (by positivity)

lemma bil_sq (hc : 0 < C) (h : Vdc C) (r : Reg X Y H) (hs : Band X s)
    (ha : small X H a) (hb : ∀ n ∈ idx X, |b n| ≤ ell X) :
    ((H:ℝ)*‖bil X Y s a b‖)^2 ≤ (2*H)*(1+9*C)*X^2*ell X^6 := by
  have hX := r.xpos
  have hl : 0 < ell X := one_pos.trans_le (ell_one r.x1)
  have he : (H:ℝ)*‖bil X Y s a b‖ =
      ‖∑ u ∈ pairSet X, (b u.2:ℂ)*shifted s Y a H u.2 u.1‖ := by
    rw [shift_bil hs r ha,norm_mul,Complex.norm_natCast]
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  have hu : (∑ u ∈ pairSet X, |b u.2|^2) ≤ X*ell X*ell X^2 := by
    calc
      _ ≤ ∑ _ ∈ pairSet X, ell X^2 :=
        sum_le_sum (fun u hu => pow_le_pow_left₀ (abs_nonneg _)
          (hb u.2 (mem_product.mp (mem_filter.mp hu).1).2) 2)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (pairSet_size r.x1) (sq_nonneg _)
  exact (mul_le_mul hu (shift_energy hc h r hs ha) (by positivity) (by positivity)).trans_eq (by ring)

end GramRecip
end

noncomputable section
namespace GramRecip
open Finset

variable {X Y C : ℝ} {H n m p q j : ℕ} {s : Finset ℕ} {a b : ℕ → ℝ}

lemma idx_range {A : Type*} [AddCommMonoid A] (X : ℝ) (f : ℕ → A) (hf : f 0 = 0) :
    (∑ n ∈ idx X, f n) = ∑ n ∈ range (⌊X⌋₊+1), f n := by
  apply sum_subset
  · intro n hn; simp only [idx,mem_Icc,mem_range] at *; omega
  intro i hi hh
  have h : i=0 := by simp only [idx,mem_Icc,mem_range] at *; omega
  rw [h,hf]

def variation (w : ℕ → ℝ) (N : ℕ) :=
  |w N| + ∑ i ∈ range N, |w (i+1)-w i|

lemma partial_bound (w : ℕ → ℝ) (u : ℕ → ℂ) (N : ℕ) {B : ℝ}
    (h : ∀ k : ℕ, ‖∑ n ∈ range k, u n‖ ≤ B) :
    ‖∑ n ∈ range (N+1), (w n:ℂ)*u n‖ ≤ variation w N * B := by
  have h₁ := sum_range_by_parts w u (N+1)
  simp only [Nat.add_sub_cancel,Complex.real_smul,Complex.ofReal_sub] at h₁
  rw [h₁,variation,add_mul,sum_mul]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

lemma log_variation (hX : 1 ≤ X) :
    variation (fun n : ℕ => Real.log n) ⌊X⌋₊ ≤ 2*ell X := by
  have hm : Monotone (fun n : ℕ => Real.log n) := by
    intro i j hij
    dsimp only
    rcases i.eq_zero_or_pos with he|hp
    · rw [he,Nat.cast_zero,Real.log_zero]
      rcases j.eq_zero_or_pos with he|hp
      · simp [he]
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ j from hp))
    exact Real.log_le_log (by positivity) (by exact_mod_cast hij)
  have hp := Nat.floor_pos.mpr hX
  have h₁ : 0 ≤ Real.log (⌊X⌋₊:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ ⌊X⌋₊ from hp))
  have h₂ : Real.log (⌊X⌋₊:ℝ) ≤ Real.log X :=
    Real.log_le_log (by positivity) (Nat.floor_le (zero_le_one.trans hX))
  have ht (i : ℕ) : |Real.log (↑(i+1):ℝ) - Real.log i| =
      Real.log (↑(i+1):ℝ) - Real.log i :=
    abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ i)))
  rw [variation,abs_of_nonneg h₁]
  simp_rw [ht]
  rw [sum_range_sub (fun n : ℕ => Real.log n),Nat.cast_zero,Real.log_zero]
  unfold ell
  linarith

def baseCost (C X : ℝ) (H : ℕ) := (1+9*C)*(X/(H:ℝ)^4)

lemma typeI_partial (hc : 0 < C) (h : Vdc C) (r : Reg X Y H) (hs : Band X s)
    (hp : 1 ≤ p) (hps : p ≤ H^2) (L : Finset ℕ) (hL : Segment L) :
    ‖∑ n ∈ L, pick s Y (p*n)‖ ≤ baseCost C X H := by
  let t := L.filter (fun n => p*n ∈ s)
  have hh : Segment t := by
    intro i hi j hj n h₁ h₂
    obtain ⟨hi',hi''⟩ := mem_filter.mp hi
    obtain ⟨hj',hj''⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hL _ hi' _ hj' _ h₁ h₂,
      hs.seg _ hi'' _ hj'' _ (Nat.mul_le_mul_left p h₁) (Nat.mul_le_mul_left p h₂)⟩
  have he : (∑ n ∈ L, pick s Y (p*n)) =
      ∑ n ∈ t, curve (-(Y*1)/((p:ℝ)*1)) n := by
    rw [show t=L.filter (fun n => p*n ∈ s) by rfl,sum_filter]
    apply sum_congr rfl
    intro n _
    simp only [pick,curve,Nat.cast_mul,mul_one,div_mul_eq_div_div]
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hp'' : (p:ℝ)^2 ≤ Real.sqrt X*1 := by
    rw [mul_one]
    calc
      _ ≤ ((H:ℝ)^2)^2 := by gcongr; exact_mod_cast hps
      _ = (H:ℝ)^4 := by ring
      _ ≤ _ := r.h4
  rw [he]
  apply (recip_bound hc h r (one_pos.trans_le hp') one_pos r.s1 hp'' le_rfl r.h1 t hh
    (fun _ hn => by simpa only [Nat.cast_mul] using hs.lim _ (mem_filter.mp hn).2)).trans
  unfold baseCost
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (div_le_self r.xpos.le hp')
    (by positivity)) (by positivity)

lemma typeI_log (hc : 0 < C) (h : Vdc C) (r : Reg X Y H) (hs : Band X s)
    (hp : 1 ≤ p) (hps : p ≤ H^2) :
    ‖∑ n ∈ idx X, (Real.log n:ℂ)*pick s Y (p*n)‖ ≤ 2*ell X*baseCost C X H := by
  have ht (k : ℕ) : Segment (range k) :=
    fun _ _ _ hj _ _ h₂ => mem_range.mpr (lt_of_le_of_lt h₂ (mem_range.mp hj))
  rw [idx_range X _ (by simp)]
  exact (partial_bound (fun n : ℕ => Real.log n) (fun n => pick s Y (p*n)) _
    (fun k => typeI_partial hc h r hs hp hps _ (ht k))).trans
      (mul_le_mul_of_nonneg_right (log_variation r.x1) (by unfold baseCost;positivity [r.xpos]))

end GramRecip
end

noncomputable section
namespace GramRecip
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

variable {X Y : ℝ} {H n m : ℕ} {s : Finset ℕ}

def mu : ArithmeticFunction ℝ := μ
def oneD : ArithmeticFunction ℝ := ζ

def cut (f : ArithmeticFunction ℝ) (H : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun i => if i ≤ H then f i else 0, by simp⟩
def tail (f : ArithmeticFunction ℝ) (H : ℕ) : ArithmeticFunction ℝ := f-cut f H

lemma cut_val (f : ArithmeticFunction ℝ) (H n : ℕ) :
    cut f H n = if n ≤ H then f n else 0 := rfl
lemma tail_val (f : ArithmeticFunction ℝ) (H n : ℕ) :
    tail f H n = if H < n then f n else 0 := by
  change f n-cut f H n = _
  rw [cut_val]
  split <;> split <;> simp_all; omega

def mulCut (H : ℕ) := cut mu H * cut vonMangoldt H
def carry (H : ℕ) := tail vonMangoldt H * oneD

lemma vaughan (H : ℕ) :
    vonMangoldt = cut mu H * ArithmeticFunction.log + cut vonMangoldt H -
      mulCut H * oneD + tail mu H * carry H := by
  have h₁ : mu * oneD = 1 := by
    unfold mu oneD
    rw [mul_comm,coe_zeta_mul_coe_moebius]
  have h₂ : mu * ArithmeticFunction.log = vonMangoldt := moebius_mul_log_eq_vonMangoldt
  have h₃ : vonMangoldt * oneD = ArithmeticFunction.log := vonMangoldt_mul_zeta
  calc
    _ = mu * ArithmeticFunction.log - (mu * oneD - 1)*cut vonMangoldt H +
        (mu-cut mu H)*(vonMangoldt*oneD-ArithmeticFunction.log) := by rw [h₁,h₃,h₂];ring
    _ = _ := by unfold mulCut carry tail;ring

lemma mu_bd (n : ℕ) : |mu n| ≤ 1 := by
  unfold mu
  rw [intCoe_apply]
  exact_mod_cast (abs_moebius_le_one (n:=n))

lemma cut_bd (f : ArithmeticFunction ℝ) (n H : ℕ) : |cut f H n| ≤ |f n| := by
  rw [cut_val]
  split
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _
lemma tail_bd (f : ArithmeticFunction ℝ) (n H : ℕ) : |tail f H n| ≤ |f n| := by
  rw [tail_val]
  split
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

lemma mulCut_zero (hlt : H^2 < n) : mulCut H n = 0 := by
  rw [mulCut,ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro u hu
  have he := (Nat.mem_divisorsAntidiagonal.mp hu).1
  rw [cut_val,cut_val]
  split
  · rename_i h₁
    split
    · rename_i h₂
      exact False.elim (hlt.not_ge (by rw [← he,sq];exact Nat.mul_le_mul h₁ h₂))
    · exact mul_zero _
  · exact zero_mul _

lemma mulCut_bd (H n : ℕ) : |mulCut H n| ≤ Real.log n := by
  rw [mulCut,mul_comm,ArithmeticFunction.mul_apply,← vonMangoldt_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  have h : (∑ u ∈ n.divisorsAntidiagonal, vonMangoldt u.1) = ∑ i ∈ n.divisors, vonMangoldt i :=
    Nat.sum_divisorsAntidiagonal (fun x _ => vonMangoldt x)
  rw [← h]
  apply sum_le_sum
  intro u _
  rw [abs_mul]
  have hm := (cut_bd mu u.2 H).trans (mu_bd u.2)
  have hv := cut_bd vonMangoldt u.1 H
  rw [abs_of_nonneg vonMangoldt_nonneg] at hv
  exact (mul_le_of_le_one_right (abs_nonneg _) hm).trans hv

lemma carry_eq (H n : ℕ) : carry H n = ∑ i ∈ n.divisors, tail vonMangoldt H i :=
  coe_mul_zeta_apply
lemma carry_zero (hn : n ≤ H) : carry H n = 0 := by
  rw [carry_eq]
  apply sum_eq_zero
  intro i hi
  simp only [tail_val,ite_eq_right (not_lt.mpr ((Nat.divisor_le hi).trans hn))]
lemma carry_bd (H n : ℕ) : |carry H n| ≤ Real.log n := by
  rw [carry_eq,← vonMangoldt_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  simpa only [abs_of_nonneg vonMangoldt_nonneg] using tail_bd vonMangoldt i H

def total (X Y : ℝ) (s : Finset ℕ) (f : ArithmeticFunction ℝ) :=
  ∑ n ∈ idx X, (f n:ℂ)*pick s Y n

lemma pair_fiber (hx : 0 < X) (hn : n ∈ idx X) :
    (pairSet X).filter (fun u => u.1*u.2=n) = n.divisorsAntidiagonal := by
  ext u
  rw [mem_filter,Nat.mem_divisorsAntidiagonal]
  have hpos : n ≠ 0 := Nat.ne_of_gt (show 0 < n from (mem_Icc.mp hn).1)
  constructor
  · rintro ⟨_,he⟩; exact ⟨he,hpos⟩
  rintro ⟨he,hn0⟩
  have hu := Nat.mem_divisorsAntidiagonal.mpr (show u.1*u.2=n ∧ n ≠ 0 from ⟨he,hn0⟩)
  have h₁ := Nat.fst_mem_divisors_of_mem_antidiagonal hu
  have h₂ := Nat.snd_mem_divisors_of_mem_antidiagonal hu
  exact ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨idx_mono hx.le (Nat.pos_of_mem_divisors h₁) (Nat.divisor_le h₁) hn,
     idx_mono hx.le (Nat.pos_of_mem_divisors h₂) (Nat.divisor_le h₂) hn⟩,
    he.le.trans (mem_Icc.mp hn).2⟩,he⟩

lemma total_conv (hx : 0 < X) (hs : Band X s) (f g : ArithmeticFunction ℝ) :
    total X Y s (f*g) = bil X Y s f g := by
  let F (u : ℕ × ℕ) := (f u.1:ℂ)*g u.2*pick s Y (u.1*u.2)
  have hm : ∀ u ∈ pairSet X, (fun u : ℕ × ℕ => u.1*u.2) u ∈ idx X := by
    intro u hu
    obtain ⟨hu',hu''⟩ := mem_filter.mp hu
    obtain ⟨hp,hq⟩ := mem_product.mp hu'
    exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero
      (Nat.ne_of_gt (show 0 < u.1 from (mem_Icc.mp hp).1))
      (Nat.ne_of_gt (show 0 < u.2 from (mem_Icc.mp hq).1))),hu''⟩
  calc
    _ = ∑ n ∈ idx X, ∑ u ∈ (pairSet X).filter (fun u => u.1*u.2 = n), F u := by
      apply sum_congr rfl
      intro n hn
      rw [pair_fiber hx hn,ArithmeticFunction.mul_apply,Complex.ofReal_sum,sum_mul]
      apply sum_congr rfl
      intro u hu
      unfold F
      rw [(Nat.mem_divisorsAntidiagonal.mp hu).1,Complex.ofReal_mul]
    _ = ∑ u ∈ pairSet X, F u := sum_fiberwise_of_maps_to hm F
    _ = ∑ u ∈ idx X ×ˢ idx X, F u := by
      refine sum_subset (filter_subset _ _) ?_
      intro u hu hnot
      have hlarge : ⌊X⌋₊ < u.1*u.2 := lt_of_not_ge (fun h => hnot (mem_filter.mpr ⟨hu,h⟩))
      unfold F
      rw [pick_large hx hs hlarge,mul_zero]
    _ = _ := by
      rw [sum_product,sum_comm,bil]
      apply sum_congr rfl
      intro n _
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      dsimp [F]
      ring

end GramRecip
end

noncomputable section
namespace GramRecip
open Finset ArithmeticFunction

structure Ready (X Y : ℝ) (H : ℕ) : Prop extends Reg X Y H where
  band : (H:ℝ) < X/2
  exp : ell X ^ 8 ≤ H

variable {X Y C : ℝ} {H n m : ℕ} {s : Finset ℕ} {a b : ℕ → ℝ}

def price (C X : ℝ) := 2*(1+9*C)*X/ell X

lemma bil_bd (hc : 0 < C) (h : Vdc C) (r : Ready X Y H) (hs : Band X s)
    (ha : small X H a) (hb : ∀ n ∈ idx X, |b n| ≤ ell X) :
    ‖bil X Y s a b‖ ≤ price C X := by
  have hX := r.xpos
  have hH := r.toReg.hp
  have hl : 0 < ell X := one_pos.trans_le (ell_one r.toReg.x1)
  have he := bil_sq hc h r.toReg hs ha hb
  apply (le_div_iff₀ hl).mpr
  apply le_of_mul_le_mul_left _ hH
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = ((H:ℝ)*‖bil X Y s a b‖)^2 * ell X^2 := by ring
    _ ≤ ((2*H)*(1+9*C)*X^2*ell X^6)*ell X^2 := by gcongr
    _ = (H:ℝ)*(2*(1+9*C))*X^2*ell X^8 := by ring
    _ ≤ (H:ℝ)*(2*(1+9*C))^2*X^2*H := by
      have ht : 2*(1+9*C) ≤ (2*(1+9*C))^2 := by nlinarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hH.le)
        (sq_nonneg _)) r.exp (by positivity) (by positivity)
    _ = _ := by ring

lemma short_cost (hc : 0 < C) (r : Ready X Y H) (f : ℕ → ℂ)
    (hf : ∀ p ∈ idx X, H^2 < p → f p = 0)
    (hg : ∀ p ∈ idx X, p ≤ H^2 → ‖f p‖ ≤ 2*ell X*baseCost C X H) :
    ‖∑ p ∈ idx X, f p‖ ≤ price C X := by
  let t := (idx X).filter (fun p => p ≤ H^2)
  have hX := r.xpos
  have hH := r.toReg.hp
  have hl : 0 < ell X := one_pos.trans_le (ell_one r.toReg.x1)
  have he : ell X ≤ (H:ℝ) :=
    (le_self_pow₀ (ell_one r.toReg.x1) (by norm_num : (8:ℕ) ≠ 0)).trans r.exp
  have ht : t ⊆ Icc 1 (H^2) := fun p hp =>
    mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have hu : (t.card:ℝ) ≤ (H:ℝ)^2 := by
    have hv : t.card ≤ H^2 := by simpa using card_le_card ht
    exact_mod_cast hv
  have hsup : (∑ p ∈ t, f p) = ∑ p ∈ idx X, f p :=
    sum_subset (filter_subset _ _) (fun p hp hh => hf p hp (lt_of_not_ge
      (fun h => hh (mem_filter.mpr ⟨hp,h⟩))))
  rw [← hsup]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun p hp => hg p (mem_filter.mp hp).1 (mem_filter.mp hp).2)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hu (by unfold baseCost;positivity : 0 ≤ 2*ell X*baseCost C X H)).trans
  unfold baseCost price
  field_simp
  nlinarith

lemma bil_flip (a b : ℕ → ℝ) : bil X Y s a b = bil X Y s b a := by
  unfold bil
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro p _
  rw [Nat.mul_comm,mul_left_comm]

lemma idx_log (hx : 0 < X) (hn : n ∈ idx X) : Real.log n ≤ ell X := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1)
  exact (Real.log_le_log hp ((idx_mem hx.le).mp hn).2).trans (le_add_of_nonneg_left one_pos.le)

lemma short_log (hc : 0 < C) (h : Vdc C) (r : Ready X Y H) (hs : Band X s) :
    ‖total X Y s (cut mu H * ArithmeticFunction.log)‖ ≤ price C X := by
  rw [total_conv r.xpos hs,bil_flip,bil]
  apply short_cost hc r
  · intro p _ hh
    have hp := (le_self_pow₀ r.hpos (by norm_num : (2:ℕ) ≠ 0)).trans_lt hh
    simp [cut_val,not_le.mpr hp]
  intro p hp hps
  simp_rw [Nat.mul_comm _ p]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (norm_nonneg _) ((cut_bd mu p H).trans (mu_bd p))).trans
  simp only [ArithmeticFunction.log_apply]
  exact typeI_log hc h r.toReg hs (mem_Icc.mp hp).1 hps

lemma short_one (hc : 0 < C) (h : Vdc C) (r : Ready X Y H) (hs : Band X s) :
    ‖total X Y s (mulCut H * oneD)‖ ≤ price C X := by
  rw [total_conv r.xpos hs,bil_flip,bil]
  apply short_cost hc r
  · intro p _ hh; simp [mulCut_zero hh]
  intro p hp hps
  simp_rw [Nat.mul_comm _ p]
  have he : (∑ n ∈ idx X, (oneD n:ℂ)*pick s Y (p*n)) = ∑ n ∈ idx X, pick s Y (p*n) := by
    apply sum_congr rfl
    intro n hn
    have hn' := Nat.ne_of_gt (show 0 < n from (mem_Icc.mp hn).1)
    simp only [oneD,natCoe_apply,zeta_apply_ne hn',Nat.cast_one,Complex.ofReal_one,one_mul]
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hh := (mulCut_bd H p).trans (idx_log r.xpos hp)
  exact mul_le_mul (hh.trans (by linarith [ell_one r.toReg.x1]))
    (typeI_partial hc h r.toReg hs (mem_Icc.mp hp).1 hps _ (idx_seg X))
    (norm_nonneg _) (by linarith [ell_one r.toReg.x1])

lemma vanish (r : Ready X Y H) (hs : Band X s) :
    total X Y s (cut vonMangoldt H) = 0 := by
  apply sum_eq_zero
  intro n _
  by_cases hn : n ∈ s
  · have hn' := r.band.trans_le (hs.lim n hn).1
    have hp : H < n := by exact_mod_cast hn'
    simp [cut_val,not_le.mpr hp]
  simp [pick,hn]

end GramRecip
end

noncomputable section
namespace GramRecip
open Finset ArithmeticFunction
variable {X Y C : ℝ} {H n m : ℕ} {s : Finset ℕ} {a b : ℕ → ℝ}

def shorter (X : ℝ) (a : ℕ → ℝ) (m : ℕ) := if (m:ℝ) ≤ Real.sqrt X then a m else 0
def longer (X : ℝ) (a : ℕ → ℝ) (m : ℕ) := if (m:ℝ) ≤ Real.sqrt X then 0 else a m

lemma short_idx (hx : 1 ≤ X) (hn : (n:ℝ) ≤ Real.sqrt X) (hp : 1 ≤ n) : n ∈ idx X := by
  have hX := zero_le_one.trans hx
  have he : Real.sqrt X ≤ X := by nlinarith [Real.sq_sqrt hX]
  exact (idx_mem hX).mpr ⟨hp,hn.trans he⟩

lemma short_aux (r : Ready X Y H) (ha : ∀ p, p ≤ H → a p = 0)
    (hb : ∀ p ∈ idx X, |a p| ≤ ell X) : small X H (shorter X a) := by
  intro p hp
  have h₁ : H < p := lt_of_not_ge (fun h => hp (by simp [shorter,ha p h]))
  have h₂ : (p:ℝ) ≤ Real.sqrt X := le_of_not_gt
    (fun h => hp (by simp [shorter,not_le.mpr h]))
  refine ⟨h₁,h₂,?_⟩
  rw [shorter,ite_eq_left h₂]
  exact hb _ (short_idx r.toReg.x1 h₂ (by omega))

lemma bil_split (hx : 0 < X) (hs : Band X s) (a b : ℕ → ℝ) :
    bil X Y s a b = bil X Y s (shorter X a) b +
      bil X Y s (shorter X b) (longer X a) := by
  rw [bil_flip (shorter X b),bil,bil,bil,← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hp : (p:ℝ) ≤ Real.sqrt X
  · simp [shorter,longer,hp]
  by_cases hn : (n:ℝ) ≤ Real.sqrt X
  · simp [shorter,longer,hp,hn]
  have h₀ : X < (p:ℝ)*n := by
    have hp' := not_le.mp hp
    have hn' := not_le.mp hn
    have h := (mul_lt_mul_of_pos_left hn' (Real.sqrt_pos.mpr hx)).trans
      (mul_lt_mul_of_pos_right hp' ((Real.sqrt_pos.mpr hx).trans hn'))
    nlinarith [Real.sq_sqrt hx.le]
  have hlarge : p*n ∉ s := fun h => h₀.not_ge (by simpa using (hs.lim _ h).2)
  simp [pick,hlarge]

lemma large_bil (hc : 0 < C) (h : Vdc C) (r : Ready X Y H) (hs : Band X s) :
    ‖total X Y s (tail mu H * carry H)‖ ≤ 2*price C X := by
  have ha : ∀ p ∈ idx X, |tail mu H p| ≤ ell X :=
    fun p _ => (tail_bd mu p H).trans ((mu_bd p).trans (ell_one r.toReg.x1))
  have hb : ∀ p ∈ idx X, |carry H p| ≤ ell X :=
    fun p hp => (carry_bd H p).trans (idx_log r.xpos hp)
  have ht : ∀ p, p ≤ H → tail mu H p = 0 :=
    fun p hp => by simp [tail_val,not_lt.mpr hp]
  have hu : ∀ p ∈ idx X, |longer X (tail mu H) p| ≤ ell X := by
    intro p hp
    unfold longer
    split
    · rw [abs_zero];exact zero_le_one.trans (ell_one r.toReg.x1)
    exact ha p hp
  rw [total_conv r.xpos hs,bil_split r.xpos hs,two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (bil_bd hc h r hs (short_aux r ht ha) hb)
    (bil_bd hc h r hs (short_aux r (fun _ => carry_zero) hb) hu))

lemma split_total (r : Ready X Y H) (hs : Band X s) :
    total X Y s vonMangoldt = total X Y s (cut mu H * ArithmeticFunction.log) -
      total X Y s (mulCut H * oneD) + total X Y s (tail mu H * carry H) := by
  have e : total X Y s vonMangoldt =
      total X Y s (cut mu H * ArithmeticFunction.log) + total X Y s (cut vonMangoldt H) -
      total X Y s (mulCut H * oneD) + total X Y s (tail mu H * carry H) := by
    unfold total
    rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    have ht : vonMangoldt n = (cut mu H * ArithmeticFunction.log) n + cut vonMangoldt H n -
        (mulCut H * oneD) n + (tail mu H * carry H) n :=
      congrArg (fun f : ArithmeticFunction ℝ => f n) (vaughan H)
    rw [ht]
    push_cast
    ring
  rw [e,vanish r hs,add_zero]

lemma prime_plain (hc : 0 < C) (h : Vdc C) (r : Ready X Y H) (hs : Band X s) :
    ‖total X Y s vonMangoldt‖ ≤ 4*price C X := by
  rw [split_total r hs]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add
    (short_log hc h r hs) (short_one hc h r hs))) (large_bil hc h r hs)).trans
  exact le_of_eq (by ring)

end GramRecip
end

noncomputable section
namespace GramRecip
open Finset Filter ArithmeticFunction
open scoped Topology

variable {X Y C K : ℝ} {H : ℕ} {s : Finset ℕ}

def cap (X : ℝ) := ⌈ell X^8⌉₊
def near (K X Y : ℝ) := X^2 ≤ K*(2*Y) ∧ 2*Y ≤ K*X^2

lemma cap_bound (hK : 1 ≤ K) :
    ∀ᶠ X : ℝ in atTop, K*(cap X:ℝ)^9 ≤ Real.sqrt X := by
  generalize hD : K*((2:ℝ)*2^8)^9 = D
  have hk : 0 < K := one_pos.trans_le hK
  have hd : 0 < D := by rw [← hD]; positivity
  have hu := (isLittleO_log_rpow_rpow_atTop ((72:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have hd' : (0:ℝ) < 1/D := div_pos one_pos hd
  have hu' := hu.eventually (gt_mem_nhds hd')
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,hu']
    with x hx h₁ h₂
  have hp : 0 < x := by linarith
  have hl : 0 < Real.log x := by linarith
  have h₃ : 1 ≤ ell x := ell_one hx
  have h₄ : ell x ≤ 2*Real.log x := by unfold ell;linarith
  have he : (cap x:ℝ) ≤ 2*(2*Real.log x)^8 := by
    calc
      _ ≤ ell x^8 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 2*ell x^8 := by linarith [one_le_pow₀ h₃ (n:=8)]
      _ ≤ _ := by gcongr
  change Real.log x ^ ((72:ℕ):ℝ) / x^(1/2:ℝ) < 1/D at h₂
  rw [Real.rpow_natCast,← Real.sqrt_eq_rpow,div_lt_iff₀ (Real.sqrt_pos.mpr hp)] at h₂
  calc
    _ ≤ K*(2*(2*Real.log x)^8)^9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) he 9) hk.le
    _ = D*(Real.log x)^72 := by
      rw [mul_pow (2:ℝ) (Real.log x),← mul_assoc 2, mul_pow, ← pow_mul, ← mul_assoc,hD]
    _ ≤ D*(1/D*Real.sqrt x) := mul_le_mul_of_nonneg_left h₂.le hd.le
    _ = _ := by field_simp

lemma ready_of_near (hK : 1 ≤ K) (hX : 16 ≤ X)
    (hc : K*(cap X:ℝ)^9 ≤ Real.sqrt X) (h : near K X Y) :
    Ready X Y (cap X) := by
  have hp : 0 < X := by linarith
  have hk : 0 < K := by linarith
  have he : ell X ^ 8 ≤ (cap X:ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ (cap X:ℝ) := (one_le_pow₀ (ell_one (by linarith : 1 ≤ X))).trans he
  have hl : (cap X:ℝ)^9 ≤ Real.sqrt X :=
    (le_mul_of_one_le_left (by positivity) hK).trans hc
  have hl' : (cap X:ℝ)^8 ≤ (cap X:ℝ)^9 := pow_le_pow_right₀ h1 (by norm_num)
  have hsq := Real.sq_sqrt hp.le
  refine { xpos := hp, hpos := by exact_mod_cast h1, big := hl'.trans hl, exp := he,
           band := ?_, low := ?_, high := ?_ }
  · apply le_of_mul_le_mul_left _ hk
    calc
      _ = (K*(cap X:ℝ)^8)*Real.sqrt X*X := by ring
      _ ≤ Real.sqrt X*Real.sqrt X*X := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hl' hk.le).trans hc) (Real.sqrt_nonneg _)) hp.le
      _ = X^2 := by rw [Real.mul_self_sqrt hp.le,sq]
      _ ≤ _ := h.1
  · calc
      _ ≤ K*X^2*(cap X:ℝ)^9 := mul_le_mul_of_nonneg_right h.2 (by positivity)
      _ = K*(cap X:ℝ)^9*X^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  · have hh := (le_self_pow₀ h1 (by norm_num : (9:ℕ) ≠ 0)).trans hl
    nlinarith [Real.sqrt_nonneg X]

lemma prime_small (hc : 0 < C) (h : Vdc C) (hK : 1 ≤ K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, near K X Y → ∀ s : Finset ℕ, Band X s →
      ‖total X Y s vonMangoldt‖ ≤ ε * X := by
  filter_upwards [eventually_ge_atTop (16:ℝ),cap_bound hK,
      Real.tendsto_log_atTop.eventually_ge_atTop (8*(1+9*C)/ε)] with x hx hs ht
  intro y hy s hb
  have hX : 0 < x := by linarith
  have hl : 0 < ell x := one_pos.trans_le (ell_one (by linarith))
  apply (prime_plain hc h (ready_of_near hK hx hs hy) hb).trans
  unfold price
  rw [← mul_div_assoc,div_le_iff₀ hl]
  have hle : 8*(1+9*C) ≤ ε*ell x := by
    unfold ell
    linarith [(div_le_iff₀ he).mp ht]
  linarith only [mul_le_mul_of_nonneg_right hle hX.le]

end GramRecip
end

noncomputable section
namespace GramRecip
open Finset Filter ArithmeticFunction

def box (X : ℝ) := (idx X).filter (fun (n:ℕ) => X/2 ≤ (n:ℝ))
def ramp (X : ℝ) (i : ℕ) := min 2 (max 1 (X / max 1 (i:ℝ)))
def kernel (u : ℝ) := u * Real.sin (Real.pi*(u-1))^4
def wei (X : ℝ) (n : ℕ) := kernel (ramp X n)
def Fsum (X Y : ℝ) := ∑ n ∈ box X, ((vonMangoldt n * kernel (X/n):ℝ):ℂ)*curve (-Y) n

variable {X Y C K u v : ℝ} {n : ℕ}

lemma mem_box (hX : 0 < X) : n ∈ box X ↔ X/2 ≤ n ∧ (n:ℝ) ≤ X := by
  rw [box,mem_filter,idx_mem hX.le]
  constructor
  · exact fun h => ⟨h.2,h.1.2⟩
  rintro ⟨hl,hu⟩
  exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (by rintro rfl;simp at hl;linarith),hu⟩,hl⟩

lemma box_band (hX : 0 < X) : Band X (box X) := by
  refine ⟨?_,fun _ h => (mem_box hX).mp h⟩
  intro i hi j hj k h₁ h₂
  exact (mem_box hX).mpr ⟨((mem_box hX).mp hi).1.trans (Nat.cast_le.mpr h₁),
    (Nat.cast_le.mpr h₂).trans ((mem_box hX).mp hj).2⟩

lemma ramp_range (X : ℝ) (n : ℕ) : ramp X n ∈ Set.Icc (1:ℝ) 2 :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
lemma ramp_anti (hX : 0 < X) : Antitone (ramp X) := by
  intro i j h
  unfold ramp
  exact min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_left hX.le
    (by positivity) (max_le_max le_rfl (Nat.cast_le.mpr h))))
lemma ramp_eq (hX : 0 < X) (hn : n ∈ box X) : ramp X n = X/n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from (mem_Icc.mp (mem_filter.mp hn).1).1)
  have h₀ := one_pos.trans_le hn'
  obtain ⟨hl,hu⟩ := (mem_box hX).mp hn
  rw [ramp,max_eq_right hn',max_eq_right ((one_le_div h₀).mpr hu),
    min_eq_right ((div_le_iff₀ h₀).mpr (by linarith))]

lemma kernel_bd (hu : u ∈ Set.Icc (1:ℝ) 2) : |kernel u| ≤ 2 := by
  rw [kernel,abs_mul,abs_of_nonneg (zero_le_one.trans hu.1),abs_pow]
  exact (mul_le_of_le_one_right (zero_le_one.trans hu.1) (pow_le_one₀
    (abs_nonneg _) (Real.abs_sin_le_one _))).trans hu.2

lemma kernel_diff (_hu : u ∈ Set.Icc (1:ℝ) 2) (hv : v ∈ Set.Icc (1:ℝ) 2) :
    |kernel u-kernel v| ≤ 33*|u-v| := by
  let f (t : ℝ) := Real.sin (Real.pi*(t-1))
  have hf (t : ℝ) : |f t| ≤ 1 := Real.abs_sin_le_one _
  have hl : |f u-f v| ≤ 4*|u-v| := by
    apply (Real.abs_sin_sub_sin_le _ _).trans
    rw [show Real.pi*(u-1)-Real.pi*(v-1)=Real.pi*(u-v) by ring,
      abs_mul,abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg _)
  have hh : |f u^4-f v^4| ≤ 16*|u-v| := by
    apply (abs_pow_sub_pow_le (f u) (f v) 4).trans
    have hh := pow_le_one₀ ((abs_nonneg _).trans (le_max_left (a:=|f u|) (b:=|f v|)))
      (max_le (hf u) (hf v)) (n:=4-1)
    apply (mul_le_of_le_one_right (by positivity) hh).trans
    norm_num; linarith
  rw [show kernel u-kernel v=(u-v)*f u^4+v*(f u^4-f v^4) by unfold kernel f;ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_pow,abs_mul,abs_of_nonneg (zero_le_one.trans hv.1)]
  have hb := mul_le_of_le_one_right (abs_nonneg (u-v))
    (pow_le_one₀ (abs_nonneg _) (hf u) (n:=4))
  linarith only [hb,mul_le_mul hv.2 hh (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

lemma wei_variation (hX : 0 < X) (N : ℕ) : variation (wei X) N ≤ 35 := by
  have h₁ (i : ℕ) : |wei X (i+1)-wei X i| ≤ 33*(ramp X i - ramp X (i+1)) := by
    apply (kernel_diff (ramp_range _ _) (ramp_range _ _)).trans
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (ramp_anti hX (Nat.le_succ _)))]
  have h₂ := sum_le_sum (s:=range N) (fun i _ => h₁ i)
  rw [← mul_sum,show (∑ i ∈ range N, (ramp X i - ramp X (i+1))) =
      -(∑ i ∈ range N, (ramp X (i+1)-ramp X i)) by simp only [← sum_neg_distrib,neg_sub],
    sum_range_sub] at h₂
  have h₃ : |wei X N| ≤ 2 := kernel_bd (ramp_range _ _)
  unfold variation
  linarith [h₂,(ramp_range X 0).2,(ramp_range X N).1]

lemma weight_id (hX : 0 < X) (Y : ℝ) :
    Fsum X Y = ∑ n ∈ range (⌊X⌋₊+1),
      (wei X n:ℂ)*((vonMangoldt n:ℂ)*pick (box X) Y n) := by
  rw [← idx_range X _ (by simp)]
  unfold Fsum
  calc
    _ = ∑ n ∈ box X, (wei X n:ℂ)*((vonMangoldt n:ℂ)*pick (box X) Y n) := by
      apply sum_congr rfl
      intro n hn
      simp only [wei,ramp_eq hX hn,pick,ite_eq_left hn,Complex.ofReal_mul]
      ring
    _ = _ := by
      refine sum_subset ((box_band hX).sub hX) ?_
      intro n _ hn
      simp [pick,hn]

end GramRecip
end

noncomputable section
namespace GramRecip
open Finset Filter ArithmeticFunction

variable {X Y C K T ε : ℝ}

lemma prefix_box (hX : 0 < X) (Y : ℝ) (k : ℕ) :
    ∃ s : Finset ℕ, Band X s ∧
      (∑ n ∈ range k, (vonMangoldt n:ℂ)*pick (box X) Y n) = total X Y s vonMangoldt := by
  let s := (box X).filter (fun n => n < k)
  have hs : Band X s := by
    refine ⟨?_,fun n hn => (mem_box hX).mp (mem_filter.mp hn).1⟩
    intro i hi j hj m h₁ h₂
    exact mem_filter.mpr ⟨(box_band hX).seg i (mem_filter.mp hi).1 j
      (mem_filter.mp hj).1 m h₁ h₂,h₂.trans_lt (mem_filter.mp hj).2⟩
  refine ⟨s,hs,?_⟩
  have hsub : s ⊆ range k := fun n hn => mem_range.mpr (mem_filter.mp hn).2
  have h₁ : (∑ n ∈ s, (vonMangoldt n:ℂ)*pick (box X) Y n) =
      ∑ n ∈ range k, (vonMangoldt n:ℂ)*pick (box X) Y n := by
    refine sum_subset hsub ?_
    intro n hn hn'
    have he : n ∉ box X := fun h => hn' (mem_filter.mpr ⟨h,mem_range.mp hn⟩)
    simp [pick,he]
  have h₂ : (∑ n ∈ s, (vonMangoldt n:ℂ)*pick s Y n) = total X Y s vonMangoldt := by
    refine sum_subset (hs.sub hX) ?_
    intro n _ hn
    simp [pick,hn]
  rw [← h₁,← h₂]
  apply sum_congr rfl
  intro n hn
  simp only [pick,ite_eq_left hn,ite_eq_left (mem_filter.mp hn).1]

lemma weighted_small (hc : 0 < C) (h : Vdc C) (hK : 1 ≤ K) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, near K X Y → ‖Fsum X Y‖ ≤ ε * X := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    prime_small hc h hK (show 0 < ε/35 by positivity)] with x hx hp
  intro y hy
  have hu (k : ℕ) : ‖∑ n ∈ range k, (vonMangoldt n:ℂ)*pick (box x) y n‖ ≤ ε/35*x := by
    obtain ⟨s,hs,hh⟩ := prefix_box hx y k
    rw [hh]
    exact hp y hy s hs
  rw [weight_id hx y]
  apply (partial_bound _ _ _ hu).trans
  exact (mul_le_mul_of_nonneg_right (wei_variation hx _) (by positivity : 0 ≤ ε/35*x)).trans_eq
    (by ring)

lemma weighted_triv (hX : 0 < X) (Y : ℝ) : ‖Fsum X Y‖ ≤ 16*X := by
  have hsub : box X ⊆ Ioc 0 ⌊X⌋₊ := by
    intro n hn
    exact mem_Ioc.mpr (mem_Icc.mp ((box_band hX).sub hX hn))
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ box X, vonMangoldt n * 2 := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul,curve_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg vonMangoldt_nonneg,← ramp_eq hX hn]
      exact mul_le_mul_of_nonneg_left (kernel_bd (ramp_range _ _)) vonMangoldt_nonneg
    _ ≤ (Real.log 4+4)*X*2 := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => vonMangoldt_nonneg)).trans
          (Chebyshev.psi_le_const_mul_self hX.le)) (by norm_num)
    _ ≤ _ := by nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

lemma weight_scale (hc : 0 < C) (h : Vdc C) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ Y : ℝ, T ≤ Y → Y ≤ T^2 →
      ∀ X : ℝ, X*T = 2*Real.pi*Y → ‖Fsum X Y‖ ≤ ε*Real.sqrt X*Real.sqrt T := by
  let K := 64+(16/ε)^2
  have hk : 64 ≤ K := le_add_of_nonneg_right (sq_nonneg _)
  have hK : 0 < K := by linarith
  obtain ⟨U,hU⟩ := eventually_atTop.1 (weighted_small hc h (by linarith : 1 ≤ K)
    (show 0 < ε/3 by positivity))
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (K*U)] with t ht htu
  intro y hyt hy x hxy
  have hyp : 0 < y := ht.trans_le hyt
  have hx : 0 < x := pos_of_mul_pos_left (hxy.symm ▸ (by positivity : 0 < 2*Real.pi*y) :
    0 < x*t) ht.le
  have hx' : x ≤ 8*t := by
    apply le_of_mul_le_mul_right _ ht
    nlinarith [Real.pi_le_four,mul_le_mul_of_nonneg_right Real.pi_le_four hyp.le]
  have hx2 := Real.sq_sqrt hx.le
  have ht2 := Real.sq_sqrt ht.le
  have hpt := Real.sqrt_pos.mpr ht
  have hpx := Real.sqrt_pos.mpr hx
  by_cases hbig : t ≤ K*x
  · have hu : U ≤ x := le_of_mul_le_mul_left (htu.trans hbig) hK
    have hyx : near K x y := by
      constructor
      · nlinarith [mul_le_mul_of_nonneg_right hx' hx.le,
          mul_le_mul_of_nonneg_right Real.pi_le_four hyp.le,
          mul_le_mul_of_nonneg_right hk hyp.le]
      · nlinarith [mul_le_mul_of_nonneg_right hbig hx.le,
          mul_le_mul_of_nonneg_right Real.pi_gt_three.le hyp.le]
    have hs : Real.sqrt x ≤ 3*Real.sqrt t := by nlinarith
    apply (hU _ hu _ hyx).trans
    calc
      _ = ε/3*Real.sqrt x*Real.sqrt x := by rw [mul_assoc,Real.mul_self_sqrt hx.le]
      _ ≤ ε/3*Real.sqrt x*(3*Real.sqrt t) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  · have hu : (16/ε)^2*x ≤ t := (mul_le_mul_of_nonneg_right
      (show (16/ε)^2 ≤ K by unfold K;linarith) hx.le).trans (not_le.mp hbig).le
    have hs : (16/ε)*Real.sqrt x ≤ Real.sqrt t := by
      apply le_of_sq_le_sq _ hpt.le
      rw [mul_pow,hx2,ht2];exact hu
    have hss : 16 * Real.sqrt x ≤ Real.sqrt t * ε := by
      rw [div_mul_eq_mul_div,div_le_iff₀ he] at hs
      exact hs
    apply (weighted_triv hx y).trans
    calc
      _ = (16*Real.sqrt x)*Real.sqrt x := by rw [mul_assoc,Real.mul_self_sqrt hx.le]
      _ ≤ (Real.sqrt t*ε)*Real.sqrt x := mul_le_mul_of_nonneg_right hss hpx.le
      _ = _ := by ring

end GramRecip
end
