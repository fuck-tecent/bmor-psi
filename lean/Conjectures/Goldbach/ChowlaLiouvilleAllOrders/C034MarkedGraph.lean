import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C028Paths
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C031Waves

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.MarkedGraph.Basic
/-! # Finite scales and separated intervals for the marked graph -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

/-- Coordinates for the labelled graph. -/
def position (h x : ℕ) : ℝ := (x:ℝ)/(100*h)
def height (X h : ℕ) : ℝ := position h X
def width (h : ℕ) (Q : ℝ) : ℝ := h / Q
def length (X : ℕ) (Q : ℝ) : ℕ := ⌈3*X/Q⌉₊
def step (h : ℕ) (Q : ℝ) : ℕ := ⌊(h:ℝ)/(8*Q)⌋₊

structure Scale (X h : ℕ) (Q : ℝ) : Prop where
  pos : 0 < h
  one : 1 ≤ Q
  long : 8 * Q ≤ h
  small : Q ≤ height X h

structure Primes (P U : Finset ℕ) (Q : ℝ) : Prop where
  inner : ∀ p ∈ P, p.Prime
  outer : ∀ q ∈ U, q.Prime
  disjoint : Disjoint P U
  band : ∀ q ∈ U, Q ≤ q ∧ (q:ℝ) ≤ 2*Q
  nonempty : U.Nonempty

def Supported (x h : ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ n, a n ≠ 0 → x ≤ n ∧ n < x+h

def UnitTest (a : ℕ → ℂ) : Prop := ∀ n, ‖a n‖ ≤ 1

structure Blocks {ι : Type*} (X h : ℕ) (z : ι → ℕ) : Prop where
  extent : ∀ i, X ≤ z i ∧ z i < 2*X
  sep : ∀ i j, i ≠ j → z i + 100*h ≤ z j ∨ z j + 100*h ≤ z i

def score (P U : Finset ℕ) (j h x : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ico x (x+h), (F P (mark U) j n : ℂ) * f n

def weight (P U : Finset ℕ) (j n : ℕ) : ℝ := ν P j n * mark U n

def blockMass (P U : Finset ℕ) (j h x : ℕ) : ℝ :=
  ∑ n ∈ Ico x (x+h), weight P U j n

variable {ι : Type*} {X h : ℕ} {Q : ℝ} {P U : Finset ℕ}

namespace Scale
variable (a : Scale X h Q)
include a

theorem hpos : 0 < (h:ℝ) := by exact_mod_cast a.pos
theorem qpos : 0 < Q := zero_lt_one.trans_le a.one
theorem wide : 1 ≤ width h Q := (one_le_div a.qpos).mpr (by linarith only [a.long,a.one])
theorem ypos : 0 < height X h := a.qpos.trans_le a.small

theorem qh : Q * (100*h) ≤ X := (le_div_iff₀ (by have := a.hpos; positivity)).mp a.small
theorem hx : 100*h ≤ X := by
  have h₁ : (100:ℝ)*h ≤ X := (le_mul_of_one_le_left (by positivity) a.one).trans a.qh
  exact_mod_cast h₁
theorem xpos : 0 < X := (Nat.mul_pos (by decide) a.pos).trans_le a.hx
theorem qx : Q ≤ X := (le_mul_of_one_le_right a.qpos.le (by
  have h₁ : 1 ≤ (h:ℝ) := by exact_mod_cast a.pos
  linarith only [h₁])).trans a.qh

theorem step_pos : 0 < step h Q := Nat.floor_pos.mpr
  ((one_le_div (by have := a.qpos; positivity)).mpr a.long)
theorem step_le : (step h Q:ℝ)*(8*Q) ≤ h := by
  have := a.qpos
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem length_lo : 3*X ≤ Q * length X Q := by
  rw [mul_comm Q]
  exact (div_le_iff₀ a.qpos).mp (Nat.le_ceil _)
theorem length_hi : Q * length X Q ≤ 4*X := by
  have hp := a.qpos
  have h₁ := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 3*X/Q by positivity)
  have h₂ := mul_lt_mul_of_pos_right h₁ hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at h₂
  unfold length
  linarith only [h₂,a.qx]
theorem length_pos : 0 < length X Q := by
  have h₁ := a.qpos
  have h₂ := a.xpos
  exact Nat.ceil_pos.mpr (by positivity)

theorem y_width : 100 * height X h * width h Q = X / Q := by
  have := a.hpos
  unfold height position width
  field_simp

end Scale

theorem Primes.mass_pos (a : Primes P U Q) : 0 < mass U := Levels.Band.mass_pos a.outer a.nonempty
theorem Primes.mass_lo (a : Primes P U Q) (hQ : 0 < Q) :
    (U.card:ℝ) ≤ 2*Q * mass U := by
  rw [mass,mul_sum]
  apply le_trans (b := ∑ _ ∈ U, (1:ℝ)) (by simp)
  apply sum_le_sum
  intro q hq
  have h₁ := a.band _ hq
  have h₂ := hQ.trans_le h₁.1
  rw [← mul_div_assoc,mul_one]
  exact (one_le_div h₂).mpr h₁.2

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Divisor
/-! # Divisor identities and a first moment without boundary error -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

variable {P U : Finset ℕ} {Q : ℝ}

theorem mass_nonneg (P : Finset ℕ) : 0 ≤ mass P := sum_nonneg fun _ _ => by positivity

theorem nu_nonneg (P : Finset ℕ) (j n : ℕ) : 0 ≤ ν P j n :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr (mass_nonneg _)) _)
    (sum_nonneg fun _ _ => by split <;> norm_num)

theorem weight_nonneg (P U : Finset ℕ) (j n : ℕ) : 0 ≤ weight P U j n :=
  mul_nonneg (nu_nonneg ..) (mul_nonneg (inv_nonneg.mpr (mass_nonneg _))
    (sum_nonneg fun _ _ => by split <;> norm_num))

theorem Primes.nu_mul (g : Primes P U Q) {q : ℕ} (hq : q ∈ U) (j n : ℕ) :
    ν P j (q*n) = ν P j n := by
  unfold ν count
  congr 1
  apply sum_congr rfl
  intro v hv
  have hc : (∏ i, (v i:ℕ)).Coprime q := by
    apply Nat.Coprime.prod_left
    intro i _
    apply (Nat.coprime_primes (g.inner _ (v i).property) (g.outer _ hq)).mpr
    exact fun h => disjoint_left.mp g.disjoint (v i).property (h.symm ▸ hq)
  simp only [hc.dvd_mul_left]

theorem reciprocal_tuples (P : Finset ℕ) (j : ℕ) :
    (∑ v : Fin j → ↥P, (1:ℝ) / ((∏ i, (v i:ℕ):ℕ):ℝ)) = (mass P)^j := by
  simp only [Nat.cast_prod,one_div,← prod_inv_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin j => fun p : ↥P => ((p:ℕ):ℝ)⁻¹)]
  simp only [prod_const,card_univ,Fintype.card_fin,mass,one_div]
  rw [sum_coe_sort P (fun p => (p:ℝ)⁻¹)]

/-- On positive arguments the number of multiples never exceeds the
unrounded upper endpoint divided by the divisor. -/
theorem multiples_le (M : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ Ico 1 M, if d ∣ n then (1:ℝ) else 0) ≤ (M:ℝ)/d := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,le_div_iff₀ (Nat.cast_pos.mpr hd)]
  have hc : ((Ico 1 M).filter fun n => d ∣ n).card ≤ M/d := by
    apply le_trans (b := (Ioc 0 (M/d)).card) _ (by simp)
    apply card_le_card_of_injOn (fun n => n/d)
    · intro n hn
      obtain ⟨hn,hnd⟩ := mem_filter.mp hn
      obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hn
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn₁ hnd) hd,
        Nat.div_le_div_right hn₂.le⟩
    · intro x hx y hy hxy
      exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
        ((congrArg (· * d) hxy).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
  exact_mod_cast (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self _ _)

theorem nu_sum_le (hp : ∀ p ∈ P, Nat.Prime p) (j M : ℕ) :
    ∑ n ∈ Ico 1 M, ν P j n ≤ M := by
  unfold ν count
  rw [← mul_sum,sum_comm]
  calc
    _ ≤ (mass P)⁻¹ ^ j * ∑ v : Fin j → ↥P,
          M * ((1:ℝ) / ((∏ i, (v i:ℕ):ℕ):ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr (mass_nonneg _)) _)
      apply sum_le_sum
      intro v _
      rw [← mul_div_assoc,mul_one]
      exact multiples_le _ (prod_pos fun i _ => (hp _ (v i).property).pos)
    _ ≤ M := by
      rw [← mul_sum,reciprocal_tuples,mul_left_comm,← mul_pow]
      have hm : (mass P)⁻¹ * mass P ≤ 1 := by
        by_cases hz : mass P = 0
        · simp [hz]
        rw [inv_mul_cancel₀ hz]
      have hu := mass_nonneg P
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hm)

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Cofactor
/-! # Extracting one prime and applying Cauchy–Schwarz on the cofactor -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

variable {P U : Finset ℕ} {Q η : ℝ} {X h j : ℕ} {A : ℕ → ℂ}

def total (P U : Finset ℕ) (j X : ℕ) (A : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ico 1 (3*X), (F P (mark U) j n : ℂ) * A n

def comb (U : Finset ℕ) (A : ℕ → ℂ) (m : ℕ) : ℂ := ∑ q ∈ U, A (q*m)

def energy (M : ℕ) (w : ℕ → ℝ) (U : Finset ℕ) (A : ℕ → ℂ) : ℝ :=
  ∑ m ∈ Ico 1 M, w m * ‖comb U A m‖^2

theorem dilate_sum {B M q : ℕ} (hq : 0 < q) (hb : B ≤ q*M)
    (f : ℕ → ℂ) (hf : ∀ n, B ≤ n → f n = 0) :
    (∑ n ∈ Ico 1 B, if q ∣ n then f n else 0) = ∑ m ∈ Ico 1 M, f (q*m) := by
  calc
    _ = ∑ n ∈ Ico 1 (q*M), if q ∣ n then f n else 0 := by
      apply sum_subset (Ico_subset_Ico le_rfl hb)
      intro n hn hn'
      have h₁ := (mem_Ico.mp hn).1
      have h₂ : B ≤ n := le_of_not_gt (fun h => hn' (mem_Ico.mpr ⟨h₁,h⟩))
      simp [hf n h₂]
    _ = _ := by
      rw [← sum_filter]
      refine sum_bij' (fun n _ => n/q) (fun m _ => q*m) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hn,hd⟩ := mem_filter.mp hn
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
        exact mem_Ico.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hd) hq,
          (Nat.div_lt_iff_lt_mul hq).mpr (by rwa [mul_comm])⟩
      · intro m hm
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hq h₁,
          Nat.mul_lt_mul_of_pos_left h₂ hq⟩,dvd_mul_right _ _⟩
      · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
      · exact fun m _ => Nat.mul_div_cancel_left _ hq
      · intro n hn
        rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

theorem marked_eq (g : Primes P U Q) (n j : ℕ) :
    (mass U:ℂ) * F P (mark U) j n =
      ∑ q ∈ U, if q ∣ n then (L n:ℂ) * (ν P j n:ℂ) else 0 := by
  have hm : mass U * mark U n = ∑ q ∈ U, if q ∣ n then (1:ℝ) else 0 := by
    rw [mark,← mul_assoc,mul_inv_cancel₀ g.mass_pos.ne',one_mul]
  rw [F,← Complex.ofReal_mul]
  rw [show mass U * (L n * mark U n * ν P j n) =
    mass U * mark U n * (L n * ν P j n) by ring,hm]
  simp only [sum_mul,ite_mul,one_mul,zero_mul,Complex.ofReal_sum,Complex.ofReal_mul,
    apply_ite Complex.ofReal,Complex.ofReal_zero]

theorem cofactor (a : Scale X h Q) (g : Primes P U Q)
    (hs : ∀ n, 3*X ≤ n → A n = 0) :
    (mass U:ℂ) * total P U j X A =
      ∑ m ∈ Ico 1 (length X Q), (-(L m:ℂ)) * ν P j m * comb U A m := by
  have hq (q : ℕ) (hq : q ∈ U) : 3*X ≤ q*length X Q := by
    exact_mod_cast a.length_lo.trans
      (mul_le_mul_of_nonneg_right (g.band q hq).1 (by positivity))
  unfold total
  simp only [mul_sum, ← mul_assoc, marked_eq g, sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  unfold comb
  simp only [mul_sum]
  rw [sum_comm (s := Ico 1 (length X Q))]
  apply sum_congr rfl
  intro q hmem
  rw [dilate_sum (g.outer q hmem).pos (hq q hmem) _
    (fun n hn => by simp [hs n hn])]
  exact sum_congr rfl fun m _ => by
    rw [L_mul_prime (g.outer _ hmem),g.nu_mul hmem,Complex.ofReal_neg]

theorem cofactor_cs (hp : ∀ p ∈ P, Nat.Prime p) (U : Finset ℕ) (j M : ℕ) (A : ℕ → ℂ) :
    ‖∑ m ∈ Ico 1 M, (-(L m:ℂ)) * ν P j m * comb U A m‖^2 ≤
      (M:ℝ) * energy M (ν P j) U A := by
  let f (m : ℕ) := (-(L m:ℂ)) * ν P j m * comb U A m
  have he (m : ℕ) (hm : m ∈ Ico 1 M) :
      ‖f m‖^2 ≤ ν P j m * (ν P j m * ‖comb U A m‖^2) := by
    unfold f
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      Law.abs_L_eq (mem_Ico.mp hm).1,one_mul,Complex.norm_of_nonneg (nu_nonneg ..)]
    exact le_of_eq (by ring)
  have hn (m : ℕ) (_hm : m ∈ Ico 1 M) : 0 ≤ ν P j m * ‖comb U A m‖^2 :=
    mul_nonneg (nu_nonneg ..) (sq_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    ((sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun m _ => nu_nonneg P j m) hn he).trans
      (mul_le_mul_of_nonneg_right (nu_sum_le hp j M) (sum_nonneg hn)))

/-- Normalization with no implicit constants. -/
theorem energy_lower (a : Scale X h Q) (g : Primes P U Q)
    (hs : ∀ n, 3*X ≤ n → A n = 0) (hη : 0 < η)
    (hb : η*X ≤ ‖total P U j X A‖) :
    η^2 * X * (U.card:ℝ)^2 ≤ 16*Q * energy (length X Q) (ν P j) U A := by
  let E := energy (length X Q) (ν P j) U A
  have he : 0 ≤ E :=
    sum_nonneg fun _ _ => mul_nonneg (nu_nonneg ..) (sq_nonneg _)
  have hQ := a.qpos
  have hX : 0 < (X:ℝ) := Nat.cast_pos.mpr a.xpos
  have h₁ : η*X*U.card ≤ 2*Q * (mass U * ‖total P U j X A‖) := by
    linarith only [mul_le_mul hb (g.mass_lo hQ) (by positivity) (norm_nonneg _)]
  have h₂ : (mass U * ‖total P U j X A‖)^2 ≤ length X Q * E := by
    rw [← Complex.norm_of_nonneg g.mass_pos.le, ← norm_mul, cofactor a g hs]
    exact cofactor_cs g.inner U j _ A
  have h₃ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (2*Q)^2 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right a.length_hi (mul_nonneg hQ.le he)
  change _ ≤ 16*Q * E
  apply le_of_mul_le_mul_left _ hX
  linarith only [h₃,h₄,h₅]

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Phases
/-! # Phase alignment on a separated set of intervals -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

variable {ι : Type*} [Fintype ι] {P U : Finset ℕ} {Q η δ σ : ℝ}
  {X h j : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ}

def bundle (c : ι → ℂ) (f : ι → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i, c i * f i n

def phase (w : ℂ) := conj w / ‖w‖

theorem phase_unit (w : ℂ) : ‖phase w‖ ≤ 1 := by
  by_cases hw : w = 0
  · simp [phase,hw]
  rw [phase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    RCLike.norm_conj,div_self (norm_ne_zero_iff.mpr hw)]

theorem phase_eq (w : ℂ) : phase w * w = ‖w‖ := by
  rw [phase,div_mul_eq_mul_div,mul_comm (conj w),Complex.mul_conj']
  by_cases hw : w = 0
  · simp [hw]
  rw [sq,mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hw)]

omit [Fintype ι] in theorem Blocks.contained (a : Scale X h Q) (b : Blocks X h z) (i : ι) :
    Ico (z i) (z i+h) ⊆ Ico 1 (3*X) := by
  have h₁ := a.hx
  have h₂ := b.extent i
  have h₃ := a.xpos
  exact Ico_subset_Ico (by omega) (by omega)

theorem Blocks.global (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ)
    {n : ℕ} (hn : bundle c f n ≠ 0) :
    X ≤ n ∧ n < 3*X := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h₁ := hf i n (right_ne_zero_of_mul hi)
  have h₂ := b.extent i
  have h₃ := a.hx
  omega

theorem Blocks.total_eq (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ) :
    total P U j X (bundle c f) = ∑ i, c i * score P U j h (z i) (f i) := by
  unfold total bundle score
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm _ (c i)]
  apply Eq.symm
  apply sum_subset (b.contained a i)
  intro n _ hn
  have he : f i n = 0 := by
    by_contra hf'
    exact hn (mem_Ico.mpr (hf i n hf'))
  simp [he]

theorem Blocks.aligned (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) :
    ∃ c : ι → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
      ‖total P U j X (bundle c f)‖ = ∑ i, ‖score P U j h (z i) (f i)‖ := by
  refine ⟨fun i => phase (score P U j h (z i) (f i)), fun _ => phase_unit _,?_⟩
  rw [b.total_eq a hf]
  simp only [phase_eq,← Complex.ofReal_sum]
  exact Complex.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)

theorem score_lower (a : Scale X h Q) (hδ : 0 < δ) (hσ : 0 < σ)
    (hv : δ * height X h ≤ Fintype.card ι)
    (hb : ∀ i, σ*h ≤ ‖score P U j h (z i) (f i)‖) :
    (δ*σ/100) * X ≤ ∑ i, ‖score P U j h (z i) (f i)‖ := by
  have hh := a.hpos
  apply le_trans _ (sum_le_sum (s := univ) (fun i _ => hb i))
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hv (by positivity))
  unfold height position
  exact le_of_eq (by field_simp)

theorem Blocks.weighted (a : Scale X h Q) (b : Blocks X h z) (g : Primes P U Q)
    (hf : ∀ i, Supported (z i) h (f i)) (hη : 0 < η)
    (hb : η * X ≤ ∑ i, ‖score P U j h (z i) (f i)‖) :
    ∃ c : ι → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
      η^2 * X * (U.card:ℝ)^2 ≤ 16*Q * energy (length X Q) (ν P j) U (bundle c f) := by
  obtain ⟨c,hc,he⟩ := b.aligned (P := P) (U := U) (j := j) a hf
  have hs (n : ℕ) (hn : 3*X ≤ n) : bundle c f n = 0 := by
    by_contra hz
    exact (b.global a hf c hz).2.not_ge hn
  exact ⟨c,hc,energy_lower a g hs hη (hb.trans_eq he.symm)⟩

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Window
/-! # Short cofactor windows meet at most one interval for each prime -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

variable {ι : Type*} [Fintype ι] {P U : Finset ℕ} {Q : ℝ}
  {X h j : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ} {x q t : ℕ}

theorem Scale.step_width (a : Scale X h Q) {q : ℕ} (hq : (q:ℝ) ≤ 2*Q) :
    q * step h Q ≤ h := by
  have h₁ := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (step h Q))
  exact_mod_cast (by linarith only [h₁,a.step_le,a.hpos] :
    (q:ℝ)*step h Q ≤ h)

omit [Fintype ι] in theorem Blocks.unique (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) {d u v : ℕ} (hq : q*d ≤ h)
    {i l : ι} (hu : u < d) (hv : v < d)
    (hi : f i (q*(x+u)) ≠ 0) (hl : f l (q*(x+v)) ≠ 0) : i = l := by
  by_contra hne
  have h₁ := hf i _ hi
  have h₂ := hf l _ hl
  rw [Nat.mul_add] at h₁ h₂
  have h₃ := Nat.mul_le_mul_left q hu.le
  have h₄ := Nat.mul_le_mul_left q hv.le
  rcases b.sep _ _ hne with h | h <;> omega

theorem Blocks.window [Nonempty ι] (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ) (hq : (q:ℝ) ≤ 2*Q) (x : ℕ) :
    ∃ i, ∀ u ∈ range (step h Q), bundle c f (q*(x+u)) = c i * f i (q*(x+u)) := by
  classical
  by_cases h : ∃ i, ∃ u ∈ range (step h Q), f i (q*(x+u)) ≠ 0
  · obtain ⟨i,u,hu,hi⟩ := h
    refine ⟨i,fun v hv => sum_eq_single_of_mem i (mem_univ _) ?_⟩
    intro l _ hne
    have ht : f l (q*(x+v)) = 0 := by
      by_contra hl
      exact hne (b.unique hf (a.step_width hq)
        (mem_range.mp hv) (mem_range.mp hu) hl hi)
    rw [ht,mul_zero]
  push Not at h
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact ⟨i, fun u hu => by simp [bundle, h _ u hu]⟩

theorem Blocks.early_zero (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ) (hq : (q:ℝ) ≤ 2*Q)
    (ht : t < step h Q) : bundle c f (q*t) = 0 := by
  by_contra hn
  have h₁ := (b.global a hf c hn).1
  have h₂ := Nat.mul_le_mul_left q ht.le
  have h₃ := a.hx
  have h₄ := a.pos
  have h₅ := a.step_width hq
  omega

theorem Blocks.late_zero (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ) (hq : Q ≤ q)
    (ht : length X Q ≤ t) : bundle c f (q*t) = 0 := by
  by_contra hn
  have h₁ := (b.global a hf c hn).2
  have h₂ := a.length_lo.trans
    (mul_le_mul hq (Nat.cast_le (α := ℝ) |>.mpr ht) (by positivity) (by positivity))
  exact h₁.not_ge (by exact_mod_cast h₂)

/-- Summing an initial segment over all offsets of a window. The zero
margins allow this exact identity even at the ends of the segment. -/
theorem sliding_eq {M d : ℕ} (F : ℕ → ℂ)
    (h₁ : ∀ t < d, F t = 0) (h₂ : ∀ t, M ≤ t → F t = 0) :
    (∑ x ∈ range M, ∑ u ∈ range d, F (x+u)) = d * ∑ t ∈ range M, F t := by
  rw [sum_comm]
  apply Eq.trans _ (show (∑ _ ∈ range d, ∑ t ∈ range M, F t) = _ by
    rw [sum_const,card_range,nsmul_eq_mul])
  refine sum_congr rfl fun u hu => ?_
  have hs := sum_Ico_eq_sum_range F u (u+M)
  rw [Nat.add_sub_cancel_left] at hs
  simp_rw [add_comm _ u]
  rw [← hs]
  have e₁ : (∑ t ∈ range u, F t) = 0 :=
    sum_eq_zero fun t ht => h₁ t ((mem_range.mp ht).trans (mem_range.mp hu))
  have e₂ : (∑ t ∈ Ico M (u+M), F t) = 0 :=
    sum_eq_zero fun t ht => h₂ t (mem_Ico.mp ht).1
  have e₃ := sum_range_add_sum_Ico F (show M ≤ u+M by omega)
  rw [e₂,add_zero] at e₃
  have e₄ := sum_range_add_sum_Ico F (show u ≤ u+M by omega)
  rw [e₁,zero_add] at e₄
  exact e₄.trans e₃.symm

def pair (A B : ℕ → ℂ) (p q t : ℕ) : ℂ := A (q*t) * conj (B (p*t))

def overlap (M : ℕ) (A B : ℕ → ℂ) (p q : ℕ) : ℂ :=
  ∑ t ∈ range M, pair A B p q t

def fluctuation (P : Finset ℕ) (j : ℕ) (A B : ℕ → ℂ) (p q t : ℕ) : ℂ :=
  ((ν P j t - 1:ℝ):ℂ) * pair A B p q t

/-- The arithmetic replacement input, requiring only products of two
individual tests on each short window. -/
def Discrepancy (P U : Finset ℕ) (j M d : ℕ) (f : ι → ℕ → ℂ) (κ : ℝ) : Prop :=
  ∀ p ∈ U, ∀ q ∈ U, ∀ i l : ℕ → ι, (∑ x ∈ range M,
    ‖∑ u ∈ range d, fluctuation P j (f (i x)) (f (l x)) p q (x+u)‖) ≤ κ * M * d

theorem Blocks.fluctuation_sum [Nonempty ι] (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) {κ : ℝ}
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) {p : ℕ} (hp : p ∈ U) (hq : q ∈ U) :
    ‖∑ t ∈ range (length X Q), fluctuation P j (bundle c f) (bundle c f) p q t‖ ≤
      κ * length X Q := by
  let F := fluctuation P j (bundle c f) (bundle c f) p q
  have h₁ (t : ℕ) (ht : t < step h Q) : F t = 0 := by
    simp [F,fluctuation,pair,b.early_zero a hf c (g.band q hq).2 ht]
  have h₂ (t : ℕ) (ht : length X Q ≤ t) : F t = 0 := by
    simp [F,fluctuation,pair,b.late_zero a hf c (g.band q hq).1 ht]
  choose i hi using b.window a hf c (g.band q hq).2
  choose l hl using b.window a hf c (g.band p hp).2
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr a.step_pos)
  rw [mul_comm _ (step h Q:ℝ), ← Complex.norm_natCast (step h Q),← norm_mul,
    ← sliding_eq F h₁ h₂,Complex.norm_natCast]
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (ha p hp q hq i l)
  refine sum_le_sum fun x _ => ?_
  have he : ∑ u ∈ range (step h Q), F (x+u) = c (i x) * conj (c (l x)) *
      ∑ u ∈ range (step h Q), fluctuation P j (f (i x)) (f (l x)) p q (x+u) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro u hu
    unfold F fluctuation pair
    rw [hi x u hu,hl x u hu,map_mul]
    ring
  rw [he,norm_mul,norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans (hc _))

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Selection
/-! # From a large sliding average to separated high-correlation blocks -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

variable {P U : Finset ℕ} {Q ε : ℝ} {X h j : ℕ} {f : ℕ → ℕ → ℂ}

theorem norm_score {x : ℕ} (hf : UnitTest (f x)) :
    ‖score P U j h x (f x)‖ ≤ blockMass P U j h x := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,F,mul_assoc,mul_comm (mark U n),
    abs_mul,← weight,abs_of_nonneg (weight_nonneg P U j n)]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (weight_nonneg ..)) (hf n)).trans
    (mul_le_of_le_one_left (weight_nonneg P U j n) (Law.abs_L n))

def Good (P U : Finset ℕ) (j h : ℕ) (f : ℕ → ℕ → ℂ) (ε : ℝ) (x : ℕ) : Prop :=
  (ε/4)*h ≤ ‖score P U j h x (f x)‖ ∧ blockMass P U j h x ≤ 2*h

open scoped Classical in
theorem score_dom {x : ℕ} (hf : UnitTest (f x)) (he : 0 < ε) :
    ‖score P U j h x (f x)‖ ≤
      (ε/4)*h + (if Good P U j h f ε x then 2*(h:ℝ) else 0) +
        2 * |blockMass P U j h x - h| := by
  have h₁ : 0 ≤ (ε/4)*h := by positivity
  have h₂ := abs_nonneg (blockMass P U j h x - h)
  split
  · next hy => linarith only [norm_score (P := P) (U := U) (j := j) (h := h) hf,hy.2,h₁,h₂]
  · next hy =>
    unfold Good at hy
    push Not at hy
    by_cases hsmall : (ε/4)*h ≤ ‖score P U j h x (f x)‖
    · linarith only [hy hsmall,norm_score (P := P) (U := U) (j := j) (h := h) hf,h₁,
        le_abs_self (blockMass P U j h x - h)]
    · linarith only [le_of_not_ge hsmall,h₂]

open scoped Classical in
theorem good_many (hh : 0 < h) (he : 0 < ε)
    (hf : ∀ x ∈ Ico X (2*X), UnitTest (f x))
    (hc : ε * X * h ≤ ∑ x ∈ Ico X (2*X), ‖score P U j h x (f x)‖)
    (hm : (∑ x ∈ Ico X (2*X), |blockMass P U j h x - h|) ≤ ε * X * h / 8) :
    (ε/4)*X ≤ (((Ico X (2*X)).filter (Good P U j h f ε)).card:ℝ) := by
  have hu := hc.trans (sum_le_sum (fun x hx => score_dom (P := P) (U := U) (j := j)
    (h := h) (hf x hx) he))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum, ← sum_filter,sum_const,
    sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.card_Ico,show 2*X-X=X by omega] at hu
  rw [← mul_sum] at hu
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr hh)
  linarith only [hu,hm]

theorem residue_sep {x y k : ℕ} (hne : x ≠ y) (he : x % k = y % k) :
    x + k ≤ y ∨ y + k ≤ x := by
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp he)
    omega
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp he.symm)
    omega

theorem separate (hh : 0 < h) {S : Finset ℕ} (hs : S ⊆ Ico X (2*X))
    (hc : ε*X ≤ S.card) :
    ∃ V ⊆ S, ε * height X h ≤ V.card ∧ Blocks X h (fun x : V => x.val) := by
  have hh' : 0 < 100*h := Nat.mul_pos (by decide) hh
  have hm : ∀ x ∈ S, x % (100*h) ∈ range (100*h) := fun _ _ =>
    mem_range.mpr (Nat.mod_lt _ hh')
  have h₁ : (range (100*h)).card • (ε*height X h) ≤ (S.card:ℝ) := by
    rw [card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,height,position]
    apply le_trans _ hc
    exact le_of_eq (by field_simp)
  obtain ⟨r, _, hr⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hm
    (nonempty_range_iff.mpr hh'.ne') h₁
  refine ⟨S.filter (fun x => x % (100*h) = r),filter_subset _ _, hr,?_,?_⟩
  · exact fun x => mem_Ico.mp (hs (mem_filter.mp x.property).1)
  · intro x y hne
    exact residue_sep (Subtype.val_injective.ne hne)
      ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm)

theorem select_blocks (hh : 0 < h) (he : 0 < ε)
    (hf : ∀ x ∈ Ico X (2*X), UnitTest (f x))
    (hc : ε * X * h ≤ ∑ x ∈ Ico X (2*X), ‖score P U j h x (f x)‖)
    (hm : (∑ x ∈ Ico X (2*X), |blockMass P U j h x - h|) ≤ ε * X * h / 8) :
    ∃ V ⊆ Ico X (2*X), (ε/4) * height X h ≤ V.card ∧
      Blocks X h (fun x : V => x.val) ∧ ∀ x ∈ V, Good P U j h f ε x := by
  classical
  obtain ⟨V,hV,hb,hz⟩ := separate hh (filter_subset _ _) (good_many hh he hf hc hm)
  exact ⟨V,hV.trans (filter_subset _ _),hb,hz,fun _ hx => (mem_filter.mp (hV hx)).2⟩

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Expansion
/-! # Expanding the cofactor square into unweighted overlap sums -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

variable {ι : Type*} [Fintype ι] {P U : Finset ℕ} {Q : ℝ}
  {X h j M : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ} {A : ℕ → ℂ}

theorem energy_nonneg (P U : Finset ℕ) (j M : ℕ) (A : ℕ → ℂ) :
    0 ≤ energy M (ν P j) U A :=
  sum_nonneg fun _ _ => mul_nonneg (nu_nonneg ..) (sq_nonneg _)

theorem comb_pair (U : Finset ℕ) (A : ℕ → ℂ) (t : ℕ) :
    ((‖comb U A t‖^2:ℝ):ℂ) = ∑ p ∈ U, ∑ q ∈ U, pair A A p q t := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',comb,map_sum,mul_sum]
  exact sum_congr rfl fun p _ => sum_mul _ _ _

theorem energy_expand (hA : A 0 = 0) :
    (energy M (ν P j) U A:ℂ) =
      ∑ p ∈ U, ∑ q ∈ U, ((∑ t ∈ range M, fluctuation P j A A p q t) +
        overlap M A A p q) := by
  have he (m : ℕ) : ((ν P j m * ‖comb U A m‖^2:ℝ):ℂ) =
      ∑ p ∈ U, ∑ q ∈ U, (fluctuation P j A A p q m + pair A A p q m) := by
    rw [Complex.ofReal_mul,comb_pair,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by
      rw [fluctuation,Complex.ofReal_sub,Complex.ofReal_one]
      ring
  rw [energy,Complex.ofReal_sum]
  calc
    _ = ∑ m ∈ range M, ((ν P j m * ‖comb U A m‖^2:ℝ):ℂ) := by
      apply sum_subset (fun n hn => mem_range.mpr (mem_Ico.mp hn).2)
      intro n hn hn'
      have h : n = 0 := by
        by_contra hh
        exact hn' (mem_Ico.mpr ⟨Nat.pos_of_ne_zero hh,mem_range.mp hn⟩)
      simp [h,comb,hA]
    _ = _ := by
      simp only [he,overlap, ← sum_add_distrib]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

theorem overlap_bundle (M p q : ℕ) (f : ι → ℕ → ℂ) (c : ι → ℂ)
    (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖overlap M (bundle c f) (bundle c f) p q‖ ≤
      ∑ i, ∑ l, ‖overlap M (f i) (f l) p q‖ := by
  have he : overlap M (bundle c f) (bundle c f) p q =
      ∑ i, ∑ l, c i * conj (c l) * overlap M (f i) (f l) p q := by
    simp only [overlap,pair,bundle,map_sum,sum_mul,mul_sum,map_mul]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun t _ => by ring
  rw [he]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l _
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans (hc _))

def overlapSum (M : ℕ) (U : Finset ℕ) (f : ι → ℕ → ℂ) : ℝ :=
  ∑ p ∈ U, ∑ q ∈ U, ∑ i, ∑ l, ‖overlap M (f i) (f l) p q‖

theorem Blocks.erase [Nonempty ι] (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) {κ : ℝ}
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
    energy (length X Q) (ν P j) U (bundle c f) ≤
      κ * length X Q * (U.card:ℝ)^2 + overlapSum (length X Q) U f := by
  let M := length X Q
  let A := bundle c f
  have hz : A 0 = 0 := b.early_zero a hf c (q := 1) (by
    have h := a.one
    push_cast
    linarith) (t := 0) a.step_pos
  rw [← Complex.norm_of_nonneg (energy_nonneg ..), energy_expand hz]
  apply le_trans (b := ∑ p ∈ U, ∑ q ∈ U, (κ * M + ∑ i, ∑ l, ‖overlap M (f i) (f l) p q‖))
  · apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro p hp
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro q hq
    exact (norm_add_le _ _).trans (add_le_add (b.fluctuation_sum a g hf ha c hc hp hq)
      (overlap_bundle _ _ _ f c hc))
  · simp only [sum_add_distrib,sum_const,nsmul_eq_mul,M,overlapSum]
    exact le_of_eq (by ring)

theorem Blocks.overlaps [Nonempty ι] (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) {κ η : ℝ} (hη : 0 < η)
    (hb : η * X ≤ ∑ i, ‖score P U j h (z i) (f i)‖)
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (hk : 128 * κ ≤ η^2) :
    3 * η^2 * height X h * width h Q * (U.card:ℝ)^2 ≤ overlapSum (length X Q) U f := by
  obtain ⟨c,hc,he⟩ := b.weighted a g hf hη hb
  have hQ := a.qpos
  have h₁ := he.trans (mul_le_mul_of_nonneg_left (b.erase a g hf ha c hc) (by positivity))
  have h₂ := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ Q * length X Q * (U.card:ℝ)^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right a.length_hi
    (show 0 ≤ η^2 * (U.card:ℝ)^2 by positivity)
  have h₄ := (eq_div_iff hQ.ne').mp a.y_width
  apply le_of_mul_le_mul_left _ hQ
  linarith only [h₁,h₂,h₃,mul_nonneg (sq_nonneg η)
    (show 0 ≤ (X:ℝ)*(U.card:ℝ)^2 by positivity),
    congrArg (fun x : ℝ => x * η^2 * (U.card:ℝ)^2) h₄]

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Location
/-! # Locality and multiplicity of the cofactor overlaps -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

open Chowla.Lift

variable {ι : Type*} {P U : Finset ℕ} {Q : ℝ}
  {X h M p q : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ}

theorem nat_sep (m n : ℕ) (h : m ≠ n) : 1 ≤ |(m:ℝ) - n| := by
  rcases lt_or_gt_of_ne h with lt | gt
  · have h₁ : (m:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt lt
    linarith only [h₁,neg_le_abs ((m:ℝ)-n)]
  · have h₁ : (n:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt gt
    linarith only [h₁,le_abs_self ((m:ℝ)-n)]

theorem overlap_le (a : Scale X h Q) {x : ℕ} {u v : ℕ → ℂ}
    (hs : Supported x h u) (hu : UnitTest u) (hv : UnitTest v) (hq : Q ≤ q) :
    ‖overlap M u v p q‖ ≤ 2 * width h Q := by
  let S := (range M).filter fun t => u (q*t) ≠ 0
  have ht : ∑ t ∈ range M, pair u v p q t = ∑ t ∈ S, pair u v p q t := by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm hm'
    have he : u (q*m) = 0 := by
      by_contra hn
      exact hm' (mem_filter.mpr ⟨hm,hn⟩)
    simp [pair,he]
  have h₁ : ∀ t ∈ S, 0 ≤ (q:ℝ)*t-x ∧ (q:ℝ)*t-x ≤ h := by
    intro t ht
    obtain ⟨hl,hr⟩ := hs _ (mem_filter.mp ht).2
    exact ⟨sub_nonneg.mpr (by exact_mod_cast hl),
      (sub_le_iff_le_add.mpr (by rw [add_comm]; exact_mod_cast hr.le))⟩
  have h₂ : ∀ t ∈ S, ∀ w ∈ S, |(t:ℝ)-w| ≤ width h Q := by
    intro t ht w hw
    have hq₀ := a.qpos
    rw [width,le_div_iff₀ hq₀,mul_comm]
    apply (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans
    rw [← abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q),← abs_mul,mul_sub,abs_le]
    constructor <;> linarith only [(h₁ t ht).1,(h₁ t ht).2,(h₁ w hw).1,(h₁ w hw).2]
  rw [overlap,ht]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _t ∈ S, (1:ℝ))
  · apply sum_le_sum
    intro t _
    rw [pair,norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu _)).trans (hv _)
  rw [sum_const,nsmul_eq_mul,mul_one]
  apply (separated_count S Nat.cast nat_sep (zero_le_one.trans a.wide) h₂).trans
  linarith only [a.wide]

theorem supported_loc {x y : ℕ} {u v : ℕ → ℂ}
    (a : Scale X h Q) (hu : Supported x h u) (hv : Supported y h v)
    (hp : (p:ℝ) ≤ 2*Q) (hq : (q:ℝ) ≤ 2*Q) (he : overlap M u v p q ≠ 0) :
    |p * position h x - q * position h y| ≤ Q/10 := by
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨hx₁,hx₂⟩ := hu (q*t) (left_ne_zero_of_mul ht)
  have hv' : v (p*t) ≠ 0 := fun h => ht (by simp [pair,h])
  obtain ⟨hy₁,hy₂⟩ := hv _ hv'
  have hu₁ : (p:ℝ)*x ≤ p*(q*t:ℝ) := by exact_mod_cast Nat.mul_le_mul_left p hx₁
  have hu₂ : (p:ℝ)*(q*t:ℝ) ≤ p*(x+h:ℝ) := by exact_mod_cast Nat.mul_le_mul_left p hx₂.le
  have hv₁ : (q:ℝ)*y ≤ q*(p*t:ℝ) := by exact_mod_cast Nat.mul_le_mul_left q hy₁
  have hv₂ : (q:ℝ)*(p*t:ℝ) ≤ q*(y+h:ℝ) := by exact_mod_cast Nat.mul_le_mul_left q hy₂.le
  have hh := a.hpos
  have hc : 0 < (100:ℝ)*h := by positivity
  have hp₁ := mul_le_mul_of_nonneg_right hp hh.le
  have hq₁ := mul_le_mul_of_nonneg_right hq hh.le
  have h₁ := mul_pos a.qpos hh
  rw [position,position,← mul_div_assoc,← mul_div_assoc,← sub_div,abs_div,abs_of_pos hc,
    div_le_iff₀ hc,abs_le]
  constructor <;> linarith only [hu₁,hu₂,hv₁,hv₂,hp₁,hq₁,h₁]

def live (M : ℕ) (U : Finset ℕ) (f : ι → ℕ → ℂ) : Edges ι :=
  fun i l => (U ×ˢ U).filter (fun pq => overlap M (f i) (f l) pq.1 pq.2 ≠ 0)

theorem mem_live {i l : ι} : (p,q) ∈ live M U f i l ↔
    p ∈ U ∧ q ∈ U ∧ overlap M (f i) (f l) p q ≠ 0 := by
  simp [live,and_assoc]

theorem Blocks.positions (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (M : ℕ) :
    Positions (live M U f) (fun i => position h (z i)) U (height X h) Q := by
  have hh := a.hpos
  have ht : 0 < 100*(h:ℝ) := by positivity
  refine ⟨a.one.trans a.small,a.one,?_,?_,g.outer,g.band,?_,?_⟩
  · intro i
    obtain ⟨hi,hj⟩ := b.extent i
    unfold height position
    rw [← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hi) ht.le,
      div_le_div_of_nonneg_right (by exact_mod_cast hj.le) ht.le⟩
  · intro i l hne
    rw [position,position,← sub_div,abs_div,abs_of_pos ht,one_le_div ht]
    rcases b.sep _ _ hne with hl | hr
    · have h : (z i:ℝ)+100*h ≤ z l := by exact_mod_cast hl
      linarith only [h,neg_le_abs ((z i:ℝ)-z l)]
    · have h : (z l:ℝ)+100*h ≤ z i := by exact_mod_cast hr
      linarith only [h,le_abs_self ((z i:ℝ)-z l)]
  · intro i l p q he
    exact ⟨(mem_live.mp he).1,(mem_live.mp he).2.1⟩
  · intro i l p q he
    obtain ⟨hp,hq,hne⟩ := mem_live.mp he
    exact supported_loc a (hf _) (hf _) (g.band _ hp).2 (g.band _ hq).2 hne

theorem diag_iff {T : ι → ℝ} {Y : ℝ} {E : Edges ι} (hpos : Positions E T U Y Q)
    (hQ : Q ≤ Y) {i l : ι} (h : (p,q) ∈ E i l) : i = l ↔ p = q := by
  have he := hpos.loc h
  have hp := (hpos.band p (hpos.labels h).1).1
  have hq := hpos.qpos
  constructor
  · rintro rfl
    by_contra hne
    rw [← sub_mul,abs_mul,abs_of_pos (hpos.xpos i)] at he
    have h₁ := le_mul_of_one_le_left (hpos.xpos i).le (nat_sep p q hne)
    linarith only [he,h₁,(hpos.scale i).1,hQ,hq]
  · rintro rfl
    by_contra hne
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg p)] at he
    have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) p) (hpos.sep i l hne)
    linarith only [he,h₁,hp,hq]

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Edges
/-! # Counting significant labelled overlaps and excluding the diagonal -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

open Chowla.Lift

variable {ι : Type*} {P U : Finset ℕ} {Q δ : ℝ}
  {X h M p q : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ} {i l : ι}

def strong (M : ℕ) (U : Finset ℕ) (f : ι → ℕ → ℂ) (δ : ℝ) : Edges ι :=
  fun i l => (live M U f i l).filter fun pq =>
    pq.1 ≠ pq.2 ∧ δ ≤ ‖overlap M (f i) (f l) pq.1 pq.2‖

def loops (E : Edges ι) : Edges ι :=
  fun i l => (E i l).filter fun pq => pq.1 = pq.2

theorem mem_strong : (p,q) ∈ strong M U f δ i l ↔
    (p,q) ∈ live M U f i l ∧ p ≠ q ∧ δ ≤ ‖overlap M (f i) (f l) p q‖ := by
  simp [strong]

theorem strong_sub : strong M U f δ ≤ live M U f :=
  fun _ _ => filter_subset ..

theorem overlap_symm (A B : ℕ → ℂ) (p q M : ℕ) :
    overlap M B A q p = conj (overlap M A B p q) := by
  simp only [overlap,pair,map_sum,map_mul,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem strong_balanced : Balanced (strong M U f δ) := by
  intro i l p q h
  obtain ⟨he,hpq,ht⟩ := mem_strong.mp h
  obtain ⟨hp,hq,hn⟩ := mem_live.mp he
  rw [mem_strong,mem_live,overlap_symm,RCLike.norm_conj]
  exact ⟨⟨hq,hp,by simpa using hn⟩,hpq.symm,ht⟩

variable [Fintype ι]

theorem count_max {E : Edges ι} {T : ι → ℝ} {Y : ℝ} (a : Positions E T U Y Q) :
    countEdges E univ univ ≤ 2*Y*(U.card:ℝ)^2 := by
  classical
  rw [count_rows]
  apply le_trans (b := ∑ _i : ι, (U.card:ℝ)^2)
  · exact sum_le_sum fun i _ => by exact_mod_cast a.labelling.row_le univ i
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (a.card_bound univ) (by positivity)

theorem loops_max {E : Edges ι} {T : ι → ℝ} {Y : ℝ} (a : Positions E T U Y Q) :
    countEdges (loops E) univ univ ≤ 2*Y*U.card := by
  classical
  rw [count_rows]
  have hr (i : ι) : (row (loops E) univ i).card ≤ U.card := by
    have hs : row (loops E) univ i ⊆ row E univ i := by
      rintro ⟨l,p,q⟩ h
      exact mem_row.mpr ⟨mem_univ _,(mem_filter.mp (mem_row.mp h).2).1⟩
    apply le_trans _ (card_image_le (s := U) (f := fun p => (p,p)))
    apply card_le_card_of_injOn Prod.snd _ ((a.labelling.row_inj _ _).mono hs)
    rintro ⟨l,p,q⟩ h
    obtain ⟨he,hpq⟩ := mem_filter.mp (mem_row.mp h).2
    exact mem_image.mpr ⟨p,(a.labels he).1,Prod.ext rfl hpq⟩
  apply le_trans (b := ∑ _i : ι, (U.card:ℝ))
  · exact sum_le_sum fun i _ => Nat.cast_le.mpr (hr i)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (a.card_bound univ) (by positivity)

theorem overlapSum_eq (M : ℕ) (U : Finset ℕ) (f : ι → ℕ → ℂ) :
    overlapSum M U f =
      ∑ i, ∑ l, ∑ pq ∈ live M U f i l, ‖overlap M (f i) (f l) pq.1 pq.2‖ := by
  unfold overlapSum
  rw [← sum_product']
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  symm
  apply sum_subset (filter_subset _ _)
  intro pq hp he
  have hn : overlap M (f i) (f l) pq.1 pq.2 = 0 := by
    by_contra h
    exact he (mem_filter.mpr ⟨hp,h⟩)
  simp [hn]

omit [Fintype ι] in theorem pair_sum_le (a : Scale X h Q)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hδ : 0 ≤ δ) (i l : ι) (M : ℕ) :
    (∑ pq ∈ live M U f i l, ‖overlap M (f i) (f l) pq.1 pq.2‖) ≤
      (live M U f i l).card * δ +
        (loops (live M U f) i l).card * (2 * width h Q) +
        (strong M U f δ i l).card * (2 * width h Q) := by
  let r := 2 * width h Q
  have hr : 0 ≤ r := by unfold r; linarith only [a.wide]
  let L := live M U f i l
  let H (pq : ℕ × ℕ) := pq.1 ≠ pq.2 ∧ δ ≤ ‖overlap M (f i) (f l) pq.1 pq.2‖
  apply le_trans (b := ∑ pq ∈ L, (δ + (if pq.1 = pq.2 then r else 0) +
      if H pq then r else 0))
  · refine sum_le_sum ?_
    rintro ⟨p,q⟩ hpq
    have hq := (mem_live.mp hpq).2.1
    have h₁ := overlap_le (M := M) (p := p) a (hf i) (hu i) (hu l) (g.band q hq).1
    change ‖overlap M (f i) (f l) p q‖ ≤ δ + (if p = q then r else 0) +
      if H (p,q) then r else 0
    by_cases ht : H (p,q)
    · rw [ite_eq_left ht]
      exact le_add_of_nonneg_of_le (add_nonneg hδ (by split <;> positivity)) h₁
    rw [ite_eq_right ht,add_zero]
    by_cases he : p = q
    · rw [ite_eq_left he]
      exact le_add_of_nonneg_of_le hδ h₁
    rw [ite_eq_right he,add_zero]
    exact (lt_of_not_ge fun h => ht ⟨he,h⟩).le
  · rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    exact le_rfl

theorem overlapSum_le (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hδ : 0 ≤ δ) (M : ℕ) :
    overlapSum M U f ≤ 2 * height X h * (U.card:ℝ)^2 * δ +
      2 * height X h * U.card * (2 * width h Q) +
      countEdges (strong M U f δ) univ univ * (2 * width h Q) := by
  have hs := b.positions a g hf M
  rw [overlapSum_eq]
  have ht := sum_le_sum (s := (univ : Finset ι)) fun i _ =>
    sum_le_sum (s := (univ : Finset ι)) fun l _ => pair_sum_le a g hf hu hδ i l M
  apply ht.trans
  have hw : 0 ≤ width h Q := zero_le_one.trans a.wide
  have h₁ := mul_le_mul_of_nonneg_right (count_max hs) hδ
  have h₂ := mul_le_mul_of_nonneg_right (loops_max hs) (show 0 ≤ 2*width h Q by positivity)
  simp only [sum_add_distrib,← sum_mul]
  simp only [countEdges,Nat.cast_sum] at h₁ h₂ ⊢
  exact add_le_add (add_le_add h₁ h₂) le_rfl

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Graph
/-! # The dense symmetric graph of tests -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

open Chowla.Lift

/-- Each edge labelled (p,q) at (i,l) correlates the q-dilate of i
against the p-dilate of l, on their common support. -/
structure Graph {ι : Type*} [Fintype ι] (E : Edges ι) (z : ι → ℕ)
    (f : ι → ℕ → ℂ) (U : Finset ℕ) (X h : ℕ) (Q δ : ℝ) : Prop where
  positions : Positions E (fun i => position h (z i)) U (height X h) Q
  balanced : Balanced E
  dense : δ * height X h * (U.card:ℝ)^2 ≤ countEdges E univ univ
  off : ∀ ⦃i l p q⦄, (p,q) ∈ E i l → i ≠ l ∧ p ≠ q
  large : ∀ ⦃i l p q⦄, (p,q) ∈ E i l →
    δ * width h Q ≤ ‖overlap (length X Q) (f i) (f l) p q‖

variable {ι : Type*} [Fintype ι] {P U : Finset ℕ} {Q σ δ η κ : ℝ}
  {X h j : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ}

theorem graph_of_overlap (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hn : 4 ≤ η^2 * U.card)
    (ha : 3 * η^2 * height X h * width h Q * (U.card:ℝ)^2 ≤
      overlapSum (length X Q) U f) :
    Graph (strong (length X Q) U f (η^2/4 * width h Q)) z f U X h Q (η^2/4) := by
  have hs := b.positions a g hf (length X Q)
  refine ⟨hs.sub strong_sub,strong_balanced,?_,?_,?_⟩
  · have hw : 0 < width h Q := zero_lt_one.trans_le a.wide
    have hy := a.ypos
    have ht := ha.trans (overlapSum_le a b g hf hu
      (show 0 ≤ η^2/4 * width h Q by positivity) _)
    apply le_of_mul_le_mul_right _ hw
    have h₁ := mul_le_mul_of_nonneg_right hn
      (show 0 ≤ height X h * width h Q * U.card by positivity)
    linarith only [ht,h₁,show 0 ≤ η^2 * height X h * width h Q * (U.card:ℝ)^2 by positivity]
  · intro i l p q he
    obtain ⟨h₁,h₂,_⟩ := mem_strong.mp he
    exact ⟨(diag_iff hs a.small h₁).not.mpr h₂,h₂⟩
  · exact fun _ _ _ _ he => (mem_strong.mp he).2.2

/-- A significant total over the vertices suffices for extraction.
No compatibility of the chosen phases across vertices is used. -/
theorem extract (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hη : 0 < η)
    (hb : η * X ≤ ∑ i, ‖score P U j h (z i) (f i)‖)
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (hk : 128 * κ ≤ η^2) (hn : 4 ≤ η^2 * U.card) :
    ∃ E, Graph E z f U X h Q (η^2/4) := by
  haveI : Nonempty ι := by
    by_contra! h
    have ht := a.xpos
    have h₁ : 0 < η * X := by positivity
    simpa using (not_le_of_gt h₁) (by simpa using hb)
  exact ⟨_, graph_of_overlap a b g hf hu hn (b.overlaps a g hf hη hb ha hk)⟩

/-- Vertex density and a per-vertex lower bound in the sliding
normalization imply an explicit graph density. -/
theorem extract_per_vertex (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hδ : 0 < δ) (hσ : 0 < σ) (hv : δ * height X h ≤ Fintype.card ι)
    (hb : ∀ i, σ*h ≤ ‖score P U j h (z i) (f i)‖)
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (hk : 128 * κ ≤ (δ * σ / 100)^2) (hn : 4 ≤ (δ * σ / 100)^2 * U.card) :
    ∃ E, Graph E z f U X h Q ((δ * σ / 100)^2/4) :=
  extract a b g hf hu (by positivity) (score_lower a hδ hσ hv hb) ha hk hn

end Chowla.MarkedGraph
end
end

-- Chowla.Terminal.Test
/-! # Local tests in the terminal estimate -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

/-- A class of uncut scalar sequences on the integers. -/
abbrev Family := Set (ℤ → ℂ)

/-- A test chosen separately for one interval of starts, including
the phase and complex conjugation from the harmonic pairing. -/
structure Test (T : Family) (h u : ℕ) (f : Word) : Prop where
  support : MarkedGraph.Supported u h f
  unit : UnitTest f
  shape : f = 0 ∨ ∃ w ∈ T, ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ I : Set ℤ, I.OrdConnected ∧
    ∀ n : ℕ, f n = if (n:ℤ) ∈ I then c * conj (w n) else 0

variable {T : Family} {S U : Finset ℕ} {h u j X : ℕ} {A : Wave.Source}

theorem Test.zero (T : Family) (h u : ℕ) : Test T h u 0 :=
  ⟨fun n hn => (hn rfl).elim,fun _ => by simp,Or.inl rfl⟩

def tests (T : Family) (S U : Finset ℕ) (j h u : ℕ) : Set ℝ :=
  {x | ∃ f : Word, Test T h u f ∧ ‖score S U j h u f‖ = x}

def bound (T : Family) (S U : Finset ℕ) (j h u : ℕ) : ℝ :=
  sSup (tests T S U j h u)

theorem zero_mem (T : Family) (S U : Finset ℕ) (j h u : ℕ) :
    0 ∈ tests T S U j h u := ⟨0, Test.zero .., by simp [score]⟩

theorem upper (T : Family) (S U : Finset ℕ) (j h u : ℕ) :
    BddAbove (tests T S U j h u) := by
  refine ⟨∑ n ∈ Ico u (u+h), ‖(Band.F S (Band.mark U) j n:ℂ)‖,?_⟩
  rintro x ⟨f,hf,rfl⟩
  unfold score
  exact (norm_sum_le _ _).trans (sum_le_sum fun n _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hf.unit n))

theorem bound_nonneg (T : Family) (S U : Finset ℕ) (j h u : ℕ) :
    0 ≤ bound T S U j h u := le_csSup (upper ..) (zero_mem ..)

theorem Test.le {f : Word} (hf : Test T h u f) (S U : Finset ℕ) (j : ℕ) :
    ‖score S U j h u f‖ ≤ bound T S U j h u :=
  le_csSup (upper ..) ⟨f,hf,rfl⟩

theorem Test.of_atom (A : Wave.Source) {a : Word} (ha : a ∈ A.system.atoms)
    {l r : ℕ} (hl : u ≤ l+1) (hr : r < u+h) :
    Test A.tests h u (fun n => conj (cut l r a n)) := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    simp [cut] at hn
    omega
  · intro n
    rw [Complex.norm_conj]
    exact A.system.bound (A.system.restrict l r ha) n

  · obtain ⟨b,⟨w,hw,c,hc,I,hI,he⟩,rfl⟩ := ha
    refine Or.inr ⟨w,hw,conj c, by simpa using hc,Set.Ioc (l:ℤ) r ∩ I,
      Set.ordConnected_Ioc.inter hI, fun n => ?_⟩
    dsimp only [cut]
    rw [he,Set.mem_inter_iff,Set.mem_Ioc]
    simp only [Int.ofNat_lt,Int.ofNat_le]
    split_ifs <;> simp_all

theorem envelope (A : Wave.Source) (h u j : ℕ) (S U : Finset ℕ) :
    Sliding.Envelope A.system (fun n => (Band.F S (Band.mark U) j n : ℂ))
      u h (bound A.tests S U j h u) := by
  intro a ha l r hl hr
  have ht := (Test.of_atom A ha hl hr).le S U j
  refine le_trans (le_of_eq ?_) ht
  congr 1
  unfold corr score
  rw [← sum_subset (s₁ := Ioc l r) (s₂ := Ico u (u+h)) (by
    intro n hn
    rw [mem_Ioc] at hn
    rw [mem_Ico]
    omega) (fun n _ hn => by simp [cut,show ¬(l < n ∧ n ≤ r) from mt mem_Ioc.mpr hn])]
  exact sum_congr rfl fun n hn => by simp [cut,mem_Ioc.mp hn]

theorem sum_bound (s : Finset ℕ) {M : ℝ}
    (hm : ∀ f : ℕ → Word, (∀ u ∈ s, Test T h u (f u)) →
      ∑ u ∈ s, ‖score S U j h u (f u)‖ ≤ M) :
    ∑ u ∈ s, bound T S U j h u ≤ M := by
  induction s using Finset.induction_on generalizing M with
  | empty => simpa using hm 0 (by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi, ← le_sub_iff_add_le]
    refine csSup_le ⟨0,zero_mem ..⟩ ?_
    rintro x ⟨g,hg,rfl⟩
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply ih
    intro f hf
    have hz := hm (Function.update f i g) (by
      intro v hv
      rcases mem_insert.mp hv with rfl|h
      · simpa using hg
      · simpa only [Function.update_of_ne (show v ≠ i from by rintro rfl; exact hi h)]
          using hf v h)
    rw [sum_insert hi,Function.update_self] at hz
    rw [le_sub_iff_add_le,add_comm]
    exact le_trans (le_of_eq (congrArg (_ + ·) (sum_congr rfl fun v hv => by
      rw [Function.update_of_ne (show v ≠ i from by rintro rfl; exact hi hv)]))) hz

end Chowla.Terminal
end
end

-- Chowla.Terminal.Reduction
/-! # From a fixed model to the terminal estimate -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

variable {ι : Type*} [Fintype ι] {S U : Finset ℕ} {j h u P Q X : ℕ}
  {T : Family} {x a b B C : ℝ} {A : Wave.Source}

/-- A roster of models suffices if every nonzero basic wave belongs to a model.
The number of models may depend on the inverse threshold. -/
def Covers (T : Family) (V : ι → Family) : Prop := ∀ w ∈ T, w = 0 ∨ ∃ i, w ∈ V i

theorem split_models {V : ι → Family} (hc : Covers T V) :
    bound T S U j h u ≤ ∑ i, bound (V i) S U j h u := by
  refine csSup_le ⟨0,zero_mem ..⟩ ?_
  rintro x ⟨f,hf,rfl⟩
  have hn (i : ι) (_ : i ∈ (univ:Finset ι)) := bound_nonneg (V i) S U j h u
  have hz (hf₀ : f = 0) : ‖score S U j h u f‖ ≤ ∑ i, bound (V i) S U j h u := by
    subst f
    simpa [score] using sum_nonneg hn
  rcases hf.shape with h|⟨w,hw,c,hu,I,hI,hf'⟩
  · exact hz h
  rcases hc w hw with rfl|⟨i,hi⟩
  · apply hz
    funext n
    simp [hf']
  have hi' : Test (V i) h u f := ⟨hf.support,hf.unit,Or.inr ⟨w,hi,c,hu,I,hI,hf'⟩⟩
  exact (hi'.le S U j).trans (single_le_sum hn (mem_univ i))

def LocalSum (T : Family) (S U : Finset ℕ) (j h X : ℕ) (η : ℝ) : Prop :=
  ∀ f : ℕ → Word, (∀ u ∈ Ico X (2*X), Test T h u (f u)) →
    ∑ u ∈ Ico X (2*X), ‖score S U j h u (f u)‖ ≤ η*X*h

theorem combine {V : ι → Family} (hc : Covers A.tests V)
    (hx : 1 < x) (hr : 1 ≤ R x) (hi : 2*(Fintype.card ι:ℝ) ≤ R x)
    (hV : ∀ i, LocalSum (V i) S U j h ⌈x⌉₊ (1/(R x)^2)) :
    OnDyadic A.system (fun n => (Band.F S (Band.mark U) j n:ℂ)) x h := by
  refine ⟨bound A.tests S U j h,fun u _ => bound_nonneg ..,
    fun u _ => envelope A h u j S U,?_⟩
  let X := ⌈x⌉₊
  have hsub : points x (2*x) ⊆ Ico X (2*X) :=
    Ico_subset_Ico le_rfl (Nat.ceil_le.mpr (by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil x) (by norm_num)))

  have h₀ : (X:ℝ) ≤ 2*x := by
    unfold X
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => bound_nonneg ..)).trans ?_
  refine (sum_le_sum (fun _ _ => split_models hc)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun i _ => sum_bound _ (hV i))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hx' : 0 < x := by linarith
  have hr' : 0 < R x := by linarith
  calc
    _ ≤ (R x/2)*((1/(R x)^2)*(2*x)*h) := by
      gcongr
      linarith
    _ = _ := by field_simp

/-- Fixed parameters can be chosen in advance of the number of prime slots.
The length range may be chosen afterwards. -/
def ModelEstimate (T : Family) (b : ℝ) : Prop :=
  ∀ a B : ℝ, 0 < a → b ≤ B →
    ∀ᶠ j : ℕ in atTop, ∀ C : ℝ, 0 < C →
      ∀ᶠ x : ℝ in atTop, ∀ P Q h : ℕ, ∀ S : Finset ℕ,
        TerminalWindow x P Q h S a b B C →
        LocalSum T S (primes Q) j h ⌈x⌉₊ (1/(R x)^2)

theorem marked {V : ι → Family} (hc : Covers A.tests V) (hb : 2 ≤ b)
    (hV : ∀ i, ModelEstimate (V i) b) : Ladder.Marked A.system := by
  refine ⟨b,hb,fun a B ha hB => ?_⟩
  have hj := (eventually_all (ι:=ι)).mpr (fun i => hV i a B ha hB)
  filter_upwards [hj] with j hj
  intro C hC
  have hx := (eventually_all (ι:=ι)).mpr (fun i => hj i C hC)
  filter_upwards [hx, Ladder.R_tendsto.eventually_ge_atTop (2*(Fintype.card ι:ℝ))]
    with x hx hr
  intro P Q h S hs
  exact combine hc hs.large hs.scale hr (fun i => hx i P Q h S hs)

end Chowla.Terminal
end
end

-- Chowla.Terminal.Locations
/-! # Selection of many disjoint intervals with large correlation -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

/-- Data held fixed through the descent in dimension. -/
structure Scene where
  x : ℝ
  P : ℕ
  Q : ℕ
  h : ℕ
  S : Finset ℕ
  j : ℕ

namespace Scene

variable (D : Scene)

def X := ⌈D.x⌉₊
def U := primes D.Q
def Y := MarkedGraph.height D.X D.h
def sizeAt (u : ℕ) (f : Word) := ‖score D.S D.U D.j D.h u f‖
def massAt (u : ℕ) := blockMass D.S D.U D.j D.h u

def Window (a b B C : ℝ) : Prop :=
  TerminalWindow D.x D.P D.Q D.h D.S a b B C

def MassError (ε : ℝ) : Prop :=
  (∑ u ∈ Ico D.X (2*D.X), |D.massAt u - D.h|) ≤ ε * D.X * D.h / 8

/-- A large individual block. Both thresholds are explicit. -/
structure Large (T : ℝ) (u : ℕ) (f : Word) : Prop where
  support : MarkedGraph.Supported u D.h f
  bounded : UnitTest f
  mass : D.massAt u ≤ 2*D.h
  corr : (D.h:ℝ) ≤ T * D.sizeAt u f

/-- The same test model works on all retained blocks. The polynomial
and observable parameters may depend on the block. -/
structure Many (T : ℝ) (M : ℕ → Word → Prop) : Prop where
  one : 1 ≤ T
  data : ∃ V : Finset ℕ, Blocks D.X D.h (fun x : V => x.val) ∧
    D.Y ≤ T * V.card ∧ ∀ u ∈ V, ∃ f, M u f ∧ D.Large T u f

variable {D : Scene} {M M' : ℕ → Word → Prop} {T T' : ℝ} {V : Finset ℕ}
  {f : Word} {u : ℕ} {A : Family}

theorem size_nonneg (D : Scene) (u : ℕ) (f : Word) : 0 ≤ D.sizeAt u f := norm_nonneg _

theorem Large.mono (h : D.Large T u f) (ht : T ≤ T') : D.Large T' u f :=
  {h with corr := h.corr.trans (mul_le_mul_of_nonneg_right ht (size_nonneg ..))}

theorem Many.transfer (h : D.Many T M) (ht : T ≤ T')
    (hf : ∀ u f, D.Large T u f → M u f → ∃ g, M' u g ∧ D.Large T' u g) :
    D.Many T' M' := by
  obtain ⟨V,hV,hd,hg⟩ := h.data
  refine ⟨h.one.trans ht,V,hV,hd.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)),
    fun u hu => ?_⟩
  obtain ⟨f,hm,hl⟩ := hg u hu
  exact hf u f hl hm

theorem many_of_large (hh : 0 < D.h) (hr : 1 ≤ R D.x)
    (he : D.MassError (1/(R D.x)^2))
    (hf : ¬ LocalSum A D.S D.U D.j D.h D.X (1/(R D.x)^2)) :
    D.Many (4*(R D.x)^2) (Test A D.h) := by
  unfold LocalSum at hf
  push Not at hf
  obtain ⟨f,hf,hb⟩ := hf
  have hr' : 0 < R D.x := by linarith

  obtain ⟨V,hV,hd,hv,hg⟩ := select_blocks hh (by positivity)
    (fun u hu => (hf u hu).unit) hb.le he
  refine ⟨by nlinarith,V,hv,?_,fun u hu => ?_⟩
  · change (1/(R D.x)^2/4) * D.Y ≤ (V.card:ℝ) at hd
    field_simp at hd
    linarith
  · obtain ⟨h₁,h₂⟩ := hg u hu
    refine ⟨f u,hf u (hV hu),(hf u (hV hu)).support,(hf u (hV hu)).unit,h₂,?_⟩
    change 1/(R D.x)^2/4 * D.h ≤ D.sizeAt u (f u) at h₁
    field_simp at h₁
    linarith
end Scene
end Chowla.Terminal
end
end

-- Chowla.Terminal.Rate
/-! # Losses at the last length -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Ladder

open Real

def rate (x : ℝ) (k : ℕ) := exp ((log (R x))^k)

variable {x : ℝ} {k m : ℕ}

@[simp] theorem rate_pos (x : ℝ) (k : ℕ) : 0 < rate x k := exp_pos _

theorem rate_one (hx : 0 < R x) : rate x 1 = R x := by
  rw [rate,pow_one,exp_log hx]

theorem rate_ge_one (hx : 1 ≤ R x) (k : ℕ) : 1 ≤ rate x k :=
  Real.one_le_exp_iff.mpr (pow_nonneg (Real.log_nonneg hx) _)

theorem rate_mono (hx : 1 ≤ log (R x)) (hm : k ≤ m) :
    rate x k ≤ rate x m :=
  exp_le_exp.mpr (pow_le_pow_right₀ hx hm)

theorem tendsto_log_R : Tendsto (fun x : ℝ => log (R x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Ladder.R_tendsto

theorem rate_pow {A : ℝ} (ha : A ≤ log (R x)) (hx : 0 ≤ log (R x)) (k : ℕ) :
    rate x k ^ A ≤ rate x (k+1) := by
  rw [rate, rate, ← exp_mul, exp_le_exp, pow_succ]
  exact mul_le_mul_of_nonneg_left ha (pow_nonneg hx _)

theorem rate_nat_pow {A : ℕ} (ha : (A:ℝ) ≤ log (R x))
    (hx : 0 ≤ log (R x)) (k : ℕ) :
    rate x k ^ A ≤ rate x (k+1) := by
  rw [← Real.rpow_natCast]
  exact rate_pow ha hx k

theorem rate_max_mul (hx : 2 ≤ log (R x)) (a b : ℕ) :
    rate x a * rate x b ≤ rate x (max a b + 1) := by
  have hx' : 1 ≤ log (R x) := by linarith
  have h₁ := rate_mono hx' (le_max_left a b)
  have h₂ := rate_mono hx' (le_max_right a b)
  refine (mul_le_mul h₁ h₂ (rate_pos ..).le (rate_pos ..).le).trans ?_
  rw [← sq]
  exact rate_nat_pow (by simpa using hx) (by linarith) _

theorem rate_lt_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, rate x k < exp (a * R x) := by
  have ho := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ) < 1)).def
    (show 0 < a/2 by positivity)
  filter_upwards [R_tendsto.eventually ho,R_tendsto.eventually_ge_atTop 1]
    with x hx hr
  have hp : 0 < R x := by linarith
  have hl := Real.log_nonneg hr
  change ‖log (R x) ^ (k:ℝ)‖ ≤ a/2 * ‖R x ^ (1:ℝ)‖ at hx

  rw [Real.rpow_natCast,Real.rpow_one,norm_of_nonneg (by positivity),
    norm_of_nonneg hp.le] at hx
  exact exp_lt_exp.mpr (by linarith [mul_pos ha hp])

theorem rate_atTop (k : ℕ) (hk : 0 < k) :
    Tendsto (fun x => rate x k) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop hk.ne').comp tendsto_log_R)

theorem rate_comp (k m : ℕ) :
    ∀ᶠ x : ℝ in atTop, (log (rate x k) + m)^m ≤ log (rate x ((k+1)*m)) := by
  filter_upwards [tendsto_log_R.eventually_ge_atTop ((m:ℝ)+1)] with x hx
  simp only [rate,Real.log_exp,pow_mul,pow_succ]
  have hl : 1 ≤ log (R x) := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hl' : 0 ≤ log (R x) := by linarith
  exact pow_le_pow_left₀ (by positivity)
    (by nlinarith [one_le_pow₀ (n:=k) hl]) _

end Chowla.Terminal
end
end

-- Chowla.Terminal.Limits
/-! # Uniform parameters for the marked estimate -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

open Real

/-- The dyadic scale tends to infinity with fixed prime exponents and
a fixed number of slots. All other parameters are uniform. -/
def scenes (a b B C : ℝ) (j : ℕ) : Filter Scene :=
  comap Scene.x atTop ⊓ 𝓟 {D | D.Window a b B C ∧ D.j = j}

variable {a b B C : ℝ} {j : ℕ}

theorem along_iff {p : Scene → Prop} :
    (∀ᶠ D in scenes a b B C j, p D) ↔
      ∀ᶠ x : ℝ in atTop, ∀ P Q h S, TerminalWindow x P Q h S a b B C →
        p ⟨x,P,Q,h,S,j⟩ := by
  rw [scenes, eventually_inf_principal, eventually_comap]
  constructor
  · intro h
    filter_upwards [h] with x hx
    intro P Q H S h'
    exact hx ⟨x,P,Q,H,S,j⟩ rfl ⟨h',rfl⟩
  intro h
  filter_upwards [h] with x hx
  rintro ⟨y,P,Q,H,S,i⟩ he ⟨hw,hj⟩
  change y = x at he
  change i = j at hj
  subst y i
  exact hx P Q H S hw

theorem window : ∀ᶠ D in scenes a b B C j, D.Window a b B C ∧ D.j = j :=
  along_iff.mpr (Eventually.of_forall fun _ _ _ _ _ h => ⟨h,rfl⟩)

theorem large_x : Tendsto Scene.x (scenes a b B C j) atTop :=
  tendsto_comap.mono_left inf_le_left

theorem rad_tendsto : Tendsto (fun D => R D.x) (scenes a b B C j) atTop :=
  Ladder.R_tendsto.comp large_x

theorem log_rad_tendsto : Tendsto (fun D => log (R D.x)) (scenes a b B C j) atTop :=
  tendsto_log_R.comp large_x

theorem rate_tendsto {k : ℕ} (hk : 0 < k) :
    Tendsto (fun D => rate D.x k) (scenes a b B C j) atTop :=
  (rate_atTop k hk).comp large_x

theorem X_tendsto : Tendsto (fun D => (D.X:ℝ)) (scenes a b B C j) atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_ceil _) large_x

theorem lower_exp :
    ∀ᶠ D in scenes a b B C j, exp (a*R D.x) ≤ D.P := by
  filter_upwards [window] with D hw
  have h := hw.1
  exact (Real.exp_le_exp.mpr h.lowerP).trans_eq
    (Real.exp_log (by exact_mod_cast (show 0 < D.P by linarith [h.posP])))

theorem rate_lt_P (ha : 0 < a) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, rate D.x k < D.P := by
  filter_upwards [large_x.eventually (rate_lt_exp k ha), lower_exp (a:=a)] with D h h'
  exact h.trans_le h'
end Chowla.Terminal
end
end

-- Chowla.Terminal.Partition
/-! # Passing to a common bounded parameter on many blocks -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

namespace Scene

variable {D : Scene} {T U : ℝ} {M N : ℕ → Word → Prop} {ι : Type*}

theorem Many.mono (h : D.Many T M) (ht : T ≤ U) : D.Many U M :=
  h.transfer ht (fun _ f hl hf => ⟨f,hf,hl.mono ht⟩)

theorem Many.map (h : D.Many T M)
    (hf : ∀ u f, D.Large T u f → M u f → N u f) : D.Many T N :=
  h.transfer le_rfl (fun u f hl hm => ⟨f,hf u f hl hm,hl⟩)

theorem Blocks_subset {V W : Finset ℕ} (h : Blocks D.X D.h (fun v : V => v.val))
    (hs : W ⊆ V) : Blocks D.X D.h (fun w : W => w.val) where
  extent w := h.extent ⟨w.val,hs w.property⟩
  sep w z hn := h.sep ⟨w.val,hs w.property⟩ ⟨z.val,hs z.property⟩
    (fun h => hn (Subtype.ext (congrArg (fun v : V => v.val) h)))

theorem y_pos {a b B C : ℝ} (h : D.Window a b B C) : 0 < D.Y := by
  have hx : 0 < D.x := zero_lt_one.trans h.large
  have hX : 0 < D.X := Nat.ceil_pos.mpr hx
  have hh : 0 < D.h := (pow_pos (by linarith [h.posQ]) _).trans_le h.length
  unfold Y MarkedGraph.height position
  positivity

/-- The same rational relation or vertical frequency may be retained
on a positive proportion of the original separated blocks. -/
theorem Many.partition (h : D.Many T M) (hy : 0 < D.Y)
    {A : Finset ι} {F : ι → ℕ → Word → Prop}
    (hT : T ≤ U) (hA : T * A.card ≤ U)
    (step : ∀ u, D.X ≤ u → u < 2*D.X → ∀ f, D.Large T u f → M u f →
      ∃ i ∈ A, ∃ g, F i u g ∧ D.Large U u g) :
    ∃ i ∈ A, D.Many U (F i) := by
  obtain ⟨V,hV,hc,hg⟩ := h.data
  have ht := zero_lt_one.trans_le h.one
  have hu := ht.trans_le hT
  have hv : V.Nonempty := by
    by_contra hv
    rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero,mul_zero] at hc
    exact hy.not_ge hc
  have hs : ∀ u ∈ V, ∃ i ∈ A, ∃ g, F i u g ∧ D.Large U u g := by
    intro u hu
    obtain ⟨f,hm,hl⟩ := hg u hu
    exact step u (hV.extent ⟨u,hu⟩).1 (hV.extent ⟨u,hu⟩).2 f hl hm
  obtain ⟨u,hu'⟩ := hv
  obtain ⟨i,hi,_⟩ := hs u hu'
  let _ : Nonempty ι := ⟨i⟩
  choose! p hp hw using hs
  have hi' : A.card • (D.Y/U) ≤ (V.card:ℝ) := by
    rw [nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hu]
    calc
      _ ≤ (A.card:ℝ)*(T*V.card) := by gcongr
      _ = (V.card:ℝ)*(T*A.card) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨r,hr,hr'⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hp ⟨i,hi⟩ hi'
  refine ⟨r,hr,h.one.trans hT,V.filter (fun u => p u = r),
    Blocks_subset hV (filter_subset _ _),?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hu).mp hr'
  · intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    rw [← he]
    exact hw v hv
end Scene
end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Scales
/-! # Scales for the terminal graph -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

theorem Scene.Window.Q_two (w : D.Window a b B C) : 2 ≤ (D.Q:ℝ) := by
  exact_mod_cast w.posQ

theorem Scene.Window.Q_pos (w : D.Window a b B C) : 0 < (D.Q:ℝ) := by linarith [w.Q_two]

theorem Scene.Window.long (w : D.Window a b B C) : (D.Q:ℝ)^20 ≤ D.h := by
  exact_mod_cast w.length

theorem Scene.Window.h_pos (w : D.Window a b B C) : 0 < D.h :=
  (pow_pos (zero_lt_two.trans_le w.posQ) 20).trans_le w.length

theorem Scene.Window.Qh (w : D.Window a b B C) : (D.Q:ℝ) ≤ D.h :=
  (le_self_pow₀ (show 1 ≤ (D.Q:ℝ) by linarith only [w.Q_two])
    (by decide : 20 ≠ 0)).trans w.long

theorem scene_long :
    ∀ᶠ D in scenes a b B C j, (D.Q:ℝ)^20 ≤ D.h :=
  window.mono fun _ hw => hw.1.long

/-- The terminal height dominates every fixed power of the length,
even when the upper exponent C depends on the number of slots. -/
theorem height_power (K : ℕ) :
    ∀ᶠ D in scenes a b B C j, (D.h:ℝ)^K ≤ D.Y := by
  have ht := (Real.tendsto_exp_div_pow_atTop 1).comp
    (rad_tendsto (a:=a) (b:=b) (B:=B) (C:=C) (j:=j))
  filter_upwards [window, ht.eventually_ge_atTop (100+((K:ℝ)+1)*C)] with D hw hl
  have w := hw.1
  have hR := w.scale
  change 100+((K:ℝ)+1)*C ≤ exp (R D.x) / (R D.x)^1 at hl
  rw [pow_one, le_div_iff₀ (zero_lt_one.trans_le hR),
    show exp (R D.x) = log D.x from Real.exp_log (Real.log_pos w.large)] at hl
  have hh : 0 < (D.h:ℝ) := Nat.cast_pos.mpr w.h_pos
  apply (le_div_iff₀ (show 0 < 100*(D.h:ℝ) by positivity)).mpr
  refine le_trans ?_ (Nat.le_ceil D.x)
  apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans w.large)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) hh.ne']
  linarith only [hR,hl,Real.log_le_self (show 0 ≤ (100:ℝ) by norm_num),
    mul_le_mul_of_nonneg_left w.upper (show 0 ≤ (K:ℝ)+1 by positivity)]

theorem rate_lt_Q (hb : 0 < b) (l : ℕ) :
    ∀ᶠ D in scenes a b B C j, rate D.x l < D.Q := by
  filter_upwards [window,large_x.eventually (rate_lt_exp l hb)] with D hw hl
  exact hl.trans_le ((Real.exp_le_exp.mpr hw.1.lowerQ).trans_eq
    (Real.exp_log hw.1.Q_pos))

theorem rate_pow_Q (hb : 0 < b) (l K : ℕ) :
    ∀ᶠ D in scenes a b B C j, (rate D.x l)^K ≤ D.Q := by
  filter_upwards [rate_lt_Q hb (l+1), log_rad_tendsto.eventually_ge_atTop (K:ℝ)]
    with D hl hk
  exact (rate_nat_pow hk ((Nat.cast_nonneg _).trans hk) l).trans hl.le

theorem scene_scale :
    ∀ᶠ D in scenes a b B C j, MarkedGraph.Scale D.X D.h D.Q := by
  filter_upwards [window,height_power 1] with D hw hy
  have w := hw.1
  rw [pow_one] at hy
  have hq : 1 ≤ (D.Q:ℝ) := by linarith only [w.Q_two]
  refine ⟨w.h_pos,hq,?_,w.Qh.trans hy⟩
  have hh : 8 ≤ (D.Q:ℝ)^19 :=
    le_trans (by norm_num : (8:ℝ) ≤ 2^19) (pow_le_pow_left₀ (by norm_num) w.Q_two _)
  exact (mul_le_mul_of_nonneg_right hh w.Q_pos.le).trans ((pow_succ _ 19).symm.le.trans w.long)

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.PrimeRange
/-! # Prime counts and inner sliding lengths -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

theorem Scene.Window.PQ (w : D.Window a b B C) (hb : 2 ≤ b) :
    2 * D.P ≤ D.Q := by
  have hp : 2 ≤ (D.P:ℝ) := by exact_mod_cast w.posP
  have hpp : 0 < (D.P:ℝ) := by linarith
  have hle : (D.P:ℝ)^2 ≤ D.Q := by
    apply (Real.log_le_log_iff (by positivity) w.Q_pos).mp
    rw [Real.log_pow]
    push_cast
    linarith only [w.upperP,w.lowerQ,mul_le_mul_of_nonneg_right hb
      (show 0 ≤ R D.x from zero_le_one.trans w.scale)]
  have hle' : 2*(D.P:ℝ) ≤ D.Q := by nlinarith only [hle,hp]
  exact_mod_cast hle'

theorem Scene.Window.card_bound (w : D.Window a b B C) :
    (D.Q:ℝ) ≤ D.U.card * (R D.x)^5 := by
  have hq := w.Q_pos
  have hr := zero_lt_one.trans_le w.scale
  have hu : 1 / (R D.x)^5 ≤ (D.U.card:ℝ)/D.Q := by
    refine w.massQ.trans ?_
    calc
      _ ≤ ∑ _p ∈ D.U, 1 / (D.Q:ℝ) :=
        sum_le_sum fun p hp => one_div_le_one_div_of_le hq
          (by exact_mod_cast (Law.mem_primes.mp hp).1.1)
      _ = _ := by rw [sum_const,nsmul_eq_mul,one_div,div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) hq,one_mul] at hu
  exact hu

theorem Scene.Window.graph_primes (w : D.Window a b B C) (hb : 2 ≤ b) :
    MarkedGraph.Primes D.S D.U D.Q := by
  have hc : 0 < (D.U.card:ℝ) * (R D.x)^5 := w.Q_pos.trans_le w.card_bound
  have hr := zero_lt_one.trans_le w.scale
  refine ⟨fun p hp => (Law.mem_primes.mp (w.primes hp)).2,
    fun p hp => (Law.mem_primes.mp hp).2, disjoint_left.mpr ?_, ?_, ?_⟩
  · intro p hp hq
    exact ((Law.mem_primes.mp (w.primes hp)).1.2.not_ge)
      ((w.PQ hb).trans (Law.mem_primes.mp hq).1.1)
  · intro p hp
    obtain ⟨⟨hl,hu⟩,_⟩ := Law.mem_primes.mp hp
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hu.le⟩
  · exact Finset.card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_left hc (by positivity)))

theorem Scene.Window.step_ge (w : D.Window a b B C) (hb : 2 ≤ b) :
    (D.P:ℝ) ≤ step D.h D.Q := by
  have hPQ := w.PQ hb
  have hPQ' : (D.P:ℝ) ≤ D.Q := by exact_mod_cast (show D.P ≤ D.Q by omega)
  suffices D.Q ≤ step D.h D.Q by exact_mod_cast (show D.P ≤ step D.h D.Q by omega)
  apply Nat.le_floor
  apply (le_div_iff₀ (by have := w.Q_pos; positivity)).mpr
  have ht : 8 ≤ (D.Q:ℝ)^18 :=
    le_trans (by norm_num : (8:ℝ) ≤ 2^18) (pow_le_pow_left₀ (by norm_num) w.Q_two _)
  calc
    _ = 8 * (D.Q:ℝ)^2 := by ring
    _ ≤ (D.Q:ℝ)^18 * (D.Q:ℝ)^2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ = (D.Q:ℝ)^20 := by ring
    _ ≤ _ := w.long

theorem scene_step : ∀ᶠ D in scenes a b B C j, (step D.h D.Q:ℝ) ≤ exp (log D.h) := by
  filter_upwards [window,scene_scale] with D hw hs
  rw [Real.exp_log (Nat.cast_pos.mpr hw.1.h_pos)]
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (show 1 ≤ 8*(D.Q:ℝ) by
    linarith only [hw.1.Q_two])).trans hs.step_le

theorem rate_pow_card (hb : 0 < b) (l K : ℕ) :
    ∀ᶠ D in scenes a b B C j, (rate D.x l)^K ≤ D.U.card := by
  filter_upwards [window,rate_pow_Q hb (max l 1) (K+5),
    log_rad_tendsto.eventually_ge_atTop 1] with D hw hq hr
  have hp := zero_lt_one.trans_le hw.1.scale
  have h₁ := rate_mono hr (le_max_left l 1)
  have h₂ := rate_mono hr (le_max_right l 1)
  rw [rate_one hp] at h₂
  refine le_of_mul_le_mul_right (le_trans ?_ (hq.trans hw.1.card_bound)) (by positivity)
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (rate_pos ..).le h₁ _) (pow_le_pow_left₀ hp.le h₂ _)
    (by positivity) (pow_nonneg (rate_pos ..).le _)
end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Rates
/-! # Rescaling the threshold on each terminal edge -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

theorem rate_width (hb : 0 < b) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, rate D.x k ≤ MarkedGraph.width D.h D.Q := by
  filter_upwards [window, rate_lt_Q hb k] with D hw ht
  have hq := hw.1.Q_pos
  refine (le_div_iff₀ hq).mpr ?_
  exact (mul_le_mul_of_nonneg_right ht.le hq.le).trans
    ((sq (D.Q:ℝ)).symm.le.trans
      ((pow_le_pow_right₀ (by linarith only [hw.1.Q_two] : 1 ≤ (D.Q:ℝ))
        (by decide : 2 ≤ 20)).trans hw.1.long))

/-- The cofactor width dominates all of the comparison losses. -/
theorem comparison_budget (hb : 0 < b) (A k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j,
      2 ≤ log (rate D.x k) ∧ exp (-log (rate D.x k)) ≤ 1/rate D.x k ∧
      exp ((log (rate D.x k)+A)^A) ≤ MarkedGraph.width D.h D.Q ∧
      (log (rate D.x k)+A)^A ≤ log (rate D.x ((k+1)*A)) := by
  filter_upwards [log_rad_tendsto.eventually_ge_atTop 2, large_x.eventually (rate_comp k A),
    rate_width hb ((k+1)*A)] with D hr hc hw
  refine ⟨?_,?_,?_,hc⟩
  · rw [rate,Real.log_exp]
    exact hr.trans (le_self_pow₀ (by linarith only [hr]) (by omega))
  · rw [Real.exp_neg,Real.exp_log (rate_pos ..),one_div]
  · exact (Real.exp_le_exp.mpr hc).trans ((Real.exp_log (rate_pos ..)).le.trans hw)

end Chowla.Terminal
end
end

-- Chowla.Terminal.Bands
/-! # Prime counts and interval scales in the terminal comparison -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

open Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

theorem Scene.dyadic (D : Scene) : D.U = PrimeTwist.dyadicPrimes D.Q := by
  unfold Scene.U Law.primes PrimeTwist.dyadicPrimes
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2), ← Nat.cast_mul,Nat.ceil_natCast,Nat.ceil_natCast]

theorem Q_tendsto (hb : 0 < b) :
    Tendsto (fun D => (D.Q:ℝ)) (scenes a b B C j) atTop :=
  tendsto_atTop_mono' _ ((rate_lt_Q hb 1).mono fun _ h => h.le) (rate_tendsto one_pos)

theorem Q_power (K : ℕ) :
    ∀ᶠ D in scenes a b B C j, (D.Q:ℝ)^K ≤ D.Y := by
  filter_upwards [window,height_power K] with D hw hh
  exact (pow_le_pow_left₀ (by positivity) hw.1.Qh _).trans hh

theorem Y_tendsto (hb : 0 < b) : Tendsto Scene.Y (scenes a b B C j) atTop :=
  tendsto_atTop_mono' _ ((Q_power 1).mono fun _ h => by simpa using h) (Q_tendsto hb)

theorem Q_five_rate (hb : 0 < b) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, (D.Q:ℝ)^5 * rate D.x k ≤ D.h := by
  filter_upwards [window,rate_lt_Q hb k] with D hw h
  refine (mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ (D.Q:ℝ)^5)).trans ?_
  rw [← pow_succ]
  exact (pow_le_pow_right₀ (by linarith [hw.1.Q_two]) (by decide : 5+1 ≤ 20)).trans
    hw.1.long

theorem Scene.Window.Y_le (hw : D.Window a b B C) : D.Y ≤ D.x := by
  have hh : 1 ≤ (D.h:ℝ) := Nat.one_le_cast.mpr hw.h_pos
  have hx := hw.large
  have h₁ : (D.X:ℝ) ≤ 2*D.x := by
    unfold Scene.X
    linarith [Nat.ceil_lt_add_one (show 0 ≤ D.x by linarith)]
  apply (div_le_iff₀ (show 0 < (100:ℝ)*D.h by linarith)).mpr
  exact h₁.trans (by nlinarith)

theorem logY_power_Q (K : ℕ) (hb : (K : ℝ) ≤ b) :
    ∀ᶠ D in scenes a b B C j, (log D.Y)^K ≤ D.Q := by
  filter_upwards [window,scene_scale] with D hw hs
  have h₁ : 0 ≤ log D.Y := log_nonneg (hs.one.trans hs.small)
  have h₂ : log D.Y ≤ log D.x := log_le_log hs.ypos hw.1.Y_le
  refine (pow_le_pow_left₀ h₁ h₂ K).trans ?_
  rw [← Real.exp_log (Real.log_pos hw.1.large),← Real.exp_nat_mul,
    ← Real.exp_log hw.1.Q_pos]
  exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hb
    (zero_le_one.trans hw.1.scale)).trans hw.1.lowerQ)

theorem rate_card (hb : 0 < b) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ D in scenes a b B C j, rate D.x k ≤ (D.U.card:ℝ)^t := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1/t)
  filter_upwards [window,rate_pow_card hb k K] with D hw hk
  calc
    _ = rate D.x k ^ (1:ℝ) := (Real.rpow_one _).symm
    _ ≤ rate D.x k ^ ((K:ℝ) * t) :=
      rpow_le_rpow_of_exponent_le (rate_ge_one hw.1.scale k) ((div_lt_iff₀ ht).mp hK).le
    _ = (rate D.x k ^ K)^t := by rw [Real.rpow_mul (rate_pos ..).le,Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (rate_pos ..).le _) hk ht.le

end Chowla.Terminal
end
end
