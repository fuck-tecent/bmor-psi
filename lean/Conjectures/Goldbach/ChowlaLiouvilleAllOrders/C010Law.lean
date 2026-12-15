import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C009Levels

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Basic
/-! # Ordinary correlations of the Liouville function -/

noncomputable section
open Filter
open scoped Topology
namespace Chowla

/-- The Liouville function with values in the reals. -/
noncomputable def L (n : ℕ) : ℝ := ArithmeticFunction.liouville n

/-- The ordinary mean over the integers from one to N. -/
noncomputable def mean (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range N, f (i+1)) / (N : ℝ)

/-- All nonempty finite shifted products have vanishing ordinary mean. -/
def ShiftChowla : Prop :=
  ∀ s : Finset ℕ, s.Nonempty →
    Tendsto (fun N => mean N (fun n => ∏ h ∈ s, L (n+h))) atTop (𝓝 0)

end Chowla
end

-- Chowla.Law.Basic
/-! # Ordinary cutoff laws

The time interval `(0,b]` is sampled on the grid `n/X`, with mass `1/X`
at each point. An ultrafilter fixes all the bounded statistics simultaneously.
-/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

structure Cut where
  U : Ultrafilter ℕ
  large : (U : Filter ℕ) ≤ atTop

abbrev Obs := ℕ → ℕ → ℝ

def Bdd (f : Obs) : Prop := ∃ C : ℝ, ∀ X n, |f X n| ≤ C

def UnitBound (f : Obs) : Prop := ∀ X n, |f X n| ≤ 1

def raw (b : ℕ) (f : Obs) (X : ℕ) : ℝ :=
  (∑ i ∈ range (b*X), f X (i+1)) / (X:ℝ)

def I (u : Cut) (b : ℕ) (f : Obs) : ℝ :=
  limUnder (u.U : Filter ℕ) (raw b f)

variable {f g : Obs} {C : ℝ}

theorem UnitBound.bdd (hf : UnitBound f) : Bdd f := ⟨1, hf⟩

theorem bdd_const (c : ℝ) : Bdd fun _ _ => c := ⟨|c|, fun _ _ => le_rfl⟩

theorem Bdd.add (hf : Bdd f) (hg : Bdd g) : Bdd fun X n => f X n + g X n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a+b, fun X n => (abs_add_le _ _).trans (add_le_add (ha X n) (hb X n))⟩

theorem Bdd.sub (hf : Bdd f) (hg : Bdd g) : Bdd fun X n => f X n - g X n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a+b, fun X n => (abs_sub _ _).trans (add_le_add (ha X n) (hb X n))⟩

theorem Bdd.mul (hf : Bdd f) (hg : Bdd g) : Bdd fun X n => f X n * g X n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a*b, fun X n => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha X n) (hb X n) (abs_nonneg _) ((abs_nonneg _).trans (ha X n))

theorem Bdd.abs (hf : Bdd f) : Bdd fun X n => |f X n| := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun X n => (abs_abs _).le.trans (ha X n)⟩

theorem Bdd.sq (hf : Bdd f) : Bdd fun X n => (f X n)^2 := by
  simp only [pow_two]
  exact hf.mul hf

theorem Bdd.comp (hf : Bdd f) (p : ℕ → ℕ) : Bdd fun X n => f X (p n) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun X n => ha X _⟩

theorem bdd_sum {α : Type*} (s : Finset α) (F : α → Obs)
    (h : ∀ a ∈ s, Bdd (F a)) : Bdd fun X n => ∑ a ∈ s, F a X n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bdd_const 0
  | @insert a s ha ih =>
    rw [forall_mem_insert] at h
    simp only [sum_insert ha]
    exact h.1.add (ih h.2)

theorem abs_raw (b : ℕ) (hf : ∀ X n, |f X n| ≤ C) (X : ℕ) (hX : 0 < X) :
    |raw b f X| ≤ b * C := by
  rw [raw, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity : (0:ℝ) < X)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul (range (b*X)) (fun i => |f X (i+1)|) C (fun i _ => hf _ _)).trans
  rw [card_range, nsmul_eq_mul, Nat.cast_mul]
  exact le_of_eq (by ring)

theorem tendsto_I (u : Cut) (b : ℕ) (hf : Bdd f) :
    Tendsto (raw b f) (u.U : Filter ℕ) (𝓝 (I u b f)) := by
  obtain ⟨a, ha⟩ := hf
  apply tendsto_nhds_limUnder
  have hm : Set.Icc (-((b:ℝ)*a)) (b*a) ∈ u.U.map (raw b f) := by
    change ∀ᶠ X in (u.U : Filter ℕ), raw b f X ∈ Set.Icc _ _
    filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hX
    exact abs_le.mp (abs_raw b ha X hX)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨x, hx⟩

end Chowla.Law
end
end

-- Chowla.Law.Reads
/-! # Finite observations of ordinary Liouville samples

The two natural-number inputs are the scale and the sampled integer. A site of a
sign query is its rational intercept divided by its positive integral slope.
-/

noncomputable section

namespace Chowla.Law

/-- A real observation formed from finite residue and time tests, together with
Liouville queries at sites from `J`. -/
inductive Reads (J : Finset ℚ) : (ℕ → ℕ → ℝ) → Prop where
  | const (a : ℝ) : Reads J (fun _ _ => a)
  | residue (q : ℕ) (hq : 0 < q) (F : ℕ → ℝ) :
      Reads J (fun _ n => F (n % q))
  | threshold (a b : ℕ) (c : ℤ) :
      Reads J (fun X n => if (a : ℤ) * n ≤ (b : ℤ) * X + c then 1 else 0)
  | sign (a : ℕ) (c : ℤ) (ha : 0 < a) (hc : (c : ℚ) / a ∈ J) :
      Reads J (fun _ n => L (((a : ℤ) * n + c).toNat))
  | map {f : ℕ → ℕ → ℝ} (hf : Reads J f) (F : ℝ → ℝ) :
      Reads J (fun X n => F (f X n))
  | map₂ {f g : ℕ → ℕ → ℝ} (hf : Reads J f) (hg : Reads J g) (F : ℝ → ℝ → ℝ) :
      Reads J (fun X n => F (f X n) (g X n))

/-- The observation can be read without querying any sign in `E`. -/
def Exterior (E : Finset ℚ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ J : Finset ℚ, Disjoint J E ∧ Reads J f

variable {J K E : Finset ℚ} {f g : ℕ → ℕ → ℝ}

namespace Reads

theorem mono (hf : Reads J f) (hJK : J ⊆ K) : Reads K f := by
  induction hf with
  | const a => exact .const a
  | residue q hq F => exact .residue q hq F
  | threshold a b c => exact .threshold a b c
  | sign a c ha hc => exact .sign a c ha (hJK hc)
  | map _ F ih => exact ih.map F
  | map₂ _ _ F ih ig => exact ih.map₂ ig F

theorem add (hf : Reads J f) (hg : Reads J g) :
    Reads J (fun X n => f X n + g X n) := hf.map₂ hg (· + ·)

theorem sub (hf : Reads J f) (hg : Reads J g) :
    Reads J (fun X n => f X n - g X n) := hf.map₂ hg (· - ·)

theorem mul (hf : Reads J f) (hg : Reads J g) :
    Reads J (fun X n => f X n * g X n) := hf.map₂ hg (· * ·)

theorem neg (hf : Reads J f) : Reads J (fun X n => -f X n) := hf.map (-·)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℕ → ℝ}
    (hF : ∀ i ∈ s, Reads J (F i)) :
    Reads J (fun X n => ∑ i ∈ s, F i X n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Reads.const (J := J) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem prod {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℕ → ℝ}
    (hF : ∀ i ∈ s, Reads J (F i)) :
    Reads J (fun X n => ∏ i ∈ s, F i X n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Reads.const (J := J) 1)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self ..)).mul
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem finite_range (hf : Reads J f) :
    (Set.range (Function.uncurry f)).Finite := by
  induction hf with
  | const a =>
    exact (Set.finite_singleton a).subset (by rintro _ ⟨x, rfl⟩; rfl)
  | residue q hq F =>
    refine ((Finset.range q).finite_toSet.image F).subset ?_
    rintro _ ⟨⟨X, n⟩, rfl⟩
    exact ⟨n % q, Finset.mem_range.mpr (Nat.mod_lt _ hq), rfl⟩
  | threshold a b c =>
    refine (Set.Finite.insert (1 : ℝ) (Set.finite_singleton 0)).subset ?_
    rintro _ ⟨⟨X, n⟩, rfl⟩
    change (if (a : ℤ) * n ≤ (b : ℤ) * X + c then (1 : ℝ) else 0) ∈ _
    split <;> simp
  | sign a c ha hc =>
    refine (Set.Finite.insert (0 : ℝ) (Set.Finite.insert 1 (Set.finite_singleton (-1)))).subset ?_
    rintro _ ⟨⟨X, n⟩, rfl⟩
    change L (((a : ℤ) * n + c).toNat) ∈ _
    generalize ((a : ℤ) * n + c).toNat = m
    by_cases hm : m = 0
    · simp [hm, L]
    · rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors m) with h | h <;>
        simp [L, ArithmeticFunction.liouville_apply hm, h]
  | map _ F ih =>
    refine (ih.image F).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  | map₂ _ _ F ih ig =>
    refine ((ih.prod ig).image (Function.uncurry F)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨(_, _), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩

end Reads

namespace Reads

private theorem nat_mul_toNat (d : ℕ) (u : ℤ) :
    ((d : ℤ) * u).toNat = d * u.toNat := by
  rcases le_total 0 u with hu | hu
  · rw [Int.toNat_mul (Int.natCast_nonneg _) hu, Int.toNat_natCast]
  · rw [Int.toNat_of_nonpos hu, Nat.mul_zero,
        Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hu)]

private theorem affine_residue {u d n m : ℕ} (hd : 0 < d) (v : ℤ)
    (he : (d : ℤ) * m = (u : ℤ) * n + v) (q : ℕ) :
    ((((u : ℤ) * (n % (d * q) : ℕ) + v) % (d * q : ℕ)).toNat / d) = m % q := by
  have hr : ((u : ℤ) * (n % (d * q) : ℕ) + v) % (d * q : ℕ) =
      ((u : ℤ) * n + v) % (d * q : ℕ) := by
    rw [Int.natCast_emod]
    conv_lhs => rw [Int.add_emod, Int.mul_emod, Int.emod_emod]
    conv_rhs => rw [Int.add_emod, Int.mul_emod]
  rw [hr, ← he, ← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast,
      Nat.mod_mul_right_div_self, Nat.mul_div_cancel_left _ hd]

private theorem affine_threshold {u d n m : ℕ} (hd : 0 < d) (v : ℤ)
    (he : (d : ℤ) * m = (u : ℤ) * n + v) (a b X : ℕ) (c : ℤ) :
    ((↑(a * u : ℕ) : ℤ) * n ≤ (↑(d * b : ℕ) : ℤ) * X + (d * c - a * v)) ↔
      (a : ℤ) * m ≤ (b : ℤ) * X + c := by
  have hd' : (0 : ℤ) < d := by omega
  conv_rhs =>
    rw [← mul_le_mul_iff_right₀ hd', mul_left_comm (d : ℤ) (a : ℤ) (m : ℤ), he,
        mul_add, mul_add, ← mul_assoc, ← mul_assoc]
  rw [Int.natCast_mul, Int.natCast_mul]
  omega

private theorem affine_sign {u d n m : ℕ} (hd : 0 < d) (v : ℤ)
    (he : (d : ℤ) * m = (u : ℤ) * n + v) (a : ℕ) (c : ℤ) :
    L (((↑(a * u : ℕ) : ℤ) * n + (a * v + d * c)).toNat) / L d =
      L (((a : ℤ) * m + c).toNat) := by
  have eq : (↑(a * u : ℕ) : ℤ) * n + (a * v + d * c) =
      (d : ℤ) * (a * (m : ℤ) + c) := by
    rw [Int.natCast_mul, mul_add (d : ℤ), mul_left_comm (d : ℤ) (a : ℤ) (m : ℤ), he]
    ring
  have hL : L d ≠ 0 := Int.cast_ne_zero.mpr (ArithmeticFunction.liouville_ne_zero hd.ne')
  rw [eq, nat_mul_toNat, show ∀ m, L (d * m) = L d * L m from fun m => by
    simp only [L, ArithmeticFunction.liouville_apply_mul, Int.cast_mul]]
  exact mul_div_cancel_left₀ _ hL

/-- On any set where `φ(n) = (u n + v) / d` exactly, the original observation
can be read at `φ(n)` using only the transformed sites. The extension outside
that set is unspecified. -/
theorem affineOn (hf : Reads J f) {u d : ℕ} (hu : 0 < u) (hd : 0 < d)
    (v : ℤ) (φ : ℕ → ℕ) (P : ℕ → Prop)
    (he : ∀ n, P n → (d : ℤ) * φ n = (u : ℤ) * n + v) :
    ∃ g, Reads (J.image (fun r => ((d : ℚ) * r + v) / u)) g ∧
      ∀ X n, P n → g X n = f X (φ n) := by
  induction hf with
  | const a => exact ⟨_, .const a, fun _ _ _ => rfl⟩
  | residue q hq F =>
    refine ⟨_, .residue (d * q) (Nat.mul_pos hd hq)
      (fun t => F ((((u : ℤ) * t + v) % (d * q : ℕ)).toNat / d)), ?_⟩
    exact fun _ n hn => congrArg F (affine_residue hd v (he n hn) q)
  | threshold a b c =>
    refine ⟨_, .threshold (a*u) (d*b) (d*c-a*v), ?_⟩
    intro X n hn
    simp only [affine_threshold hd v (he n hn) a b X c]
  | sign a c ha hc =>
    have hm : (↑(a * v + d * c : ℤ) : ℚ) / (a * u : ℕ) ∈
        J.image (fun r => ((d : ℚ) * r + v) / u) := by
      refine Finset.mem_image.mpr ⟨(c : ℚ) / a, hc, ?_⟩
      have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
          Nat.cast_mul, div_mul_eq_div_div, add_div _ _ (a : ℚ), mul_div_cancel_left₀ _ ha',
          mul_div_assoc (d : ℚ), add_comm (v : ℚ)]
    refine ⟨_, (Reads.sign (a*u) (a*v+d*c) (Nat.mul_pos ha hu) hm).map (· / L d), ?_⟩
    exact fun _ n hn => affine_sign hd v (he n hn) a c
  | map _ F ih =>
    obtain ⟨g, hg, eg⟩ := ih
    exact ⟨_, hg.map F, fun X n hn => congrArg F (eg X n hn)⟩
  | map₂ _ _ F ih ih' =>
    obtain ⟨g, hg, eg⟩ := ih
    obtain ⟨g', hg', eg'⟩ := ih'
    exact ⟨_, hg.map₂ hg' F, fun X n hn => congrArg₂ F (eg X n hn) (eg' X n hn)⟩

end Reads

namespace Reads

/-- Restrict a pullback to a readable domain and set it to zero elsewhere. -/
theorem affine (hf : Reads J f) {u d : ℕ} (hu : 0 < u) (hd : 0 < d)
    (v : ℤ) (φ : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (he : ∀ n, P n → (d : ℤ) * φ n = (u : ℤ) * n + v)
    (hP : Reads ∅ (fun _ n => if P n then 1 else 0)) :
    Reads (J.image (fun r => ((d : ℚ) * r + v) / u))
      (fun X n => if P n then f X (φ n) else 0) := by
  obtain ⟨g, hg, eg⟩ := hf.affineOn hu hd v φ P he
  have eq : (fun X n => if P n then f X (φ n) else (0 : ℝ)) =
      (fun X n => (if P n then (1 : ℝ) else 0) * g X n) := by
    funext X n
    by_cases hn : P n
    · simp only [ite_eq_left hn, eg X n hn, one_mul]
    · simp only [ite_eq_right hn, zero_mul]
  rw [eq]
  exact (hP.mono (Finset.empty_subset _)).mul hg

theorem dvd {d : ℕ} (hd : 0 < d) :
    Reads J (fun _ n => if d ∣ n then 1 else 0) := by
  simpa only [Nat.dvd_iff_mod_eq_zero] using
    (Reads.residue (J := J) d hd (fun r => if r = 0 then 1 else 0))

theorem shift (hf : Reads J f) (i : ℕ) :
    Reads (J.image (fun r => r + i)) (fun X n => f X (n+i)) := by
  simpa using hf.affine (u := 1) (d := 1) Nat.one_pos Nat.one_pos i
    (fun n => n+i) (fun _ => True) (by intros; simp)
    (by simpa using Reads.const (J := ∅) 1)

theorem shiftSub (hf : Reads J f) (i : ℕ) :
    Reads (J.image (fun r => r - i)) (fun X n => if i ≤ n then f X (n-i) else 0) := by
  have hb : Reads ∅ (fun _ n => if i ≤ n then 1 else 0) := by
    have he : (fun _ : ℕ => fun n : ℕ => if i ≤ n then (1 : ℝ) else 0) =
        (fun X : ℕ => fun n : ℕ =>
          1 - (if (↑(1 : ℕ) : ℤ) * n ≤ (↑(0 : ℕ) : ℤ) * X + (i - 1 : ℤ)
            then (1 : ℝ) else 0)) := by
      funext X n
      simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add]
      split <;> split <;> simp <;> omega
    rw [he]
    exact (Reads.threshold 1 0 (i-1 : ℤ)).map (fun x => 1-x)
  simpa only [Nat.cast_one, Int.cast_neg, Int.cast_natCast, one_mul, div_one,
    ← sub_eq_add_neg] using hf.affine (u := 1) (d := 1) Nat.one_pos Nat.one_pos
      (-(i : ℤ)) (fun n => n-i) (fun n => i ≤ n) (by intros; simp; omega) hb

theorem dilate (hf : Reads J f) {d : ℕ} (hd : 0 < d) :
    Reads (J.image (fun r => r / d)) (fun X n => f X (d*n)) := by
  simpa using hf.affine hd (d := 1) Nat.one_pos 0
    (fun n => d*n) (fun _ => True) (by intros; simp)
    (by simpa using Reads.const (J := ∅) 1)

theorem divide (hf : Reads J f) {d : ℕ} (hd : 0 < d) :
    Reads (J.image (fun r => d * r)) (fun X n => if d ∣ n then f X (n/d) else 0) := by
  simpa using hf.affine (u := 1) Nat.one_pos hd 0
    (fun n => n/d) (fun n => d ∣ n) (by
      intro n hn
      simp only [Nat.cast_one, one_mul, add_zero, ← Int.natCast_mul, Nat.mul_div_cancel' hn])
    (Reads.dvd hd)

theorem swap (hf : Reads J f) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Reads (J.image (fun r => (p : ℚ) / q * r))
      (fun X n => if p ∣ n then f X (q*(n/p)) else 0) := by
  simpa only [Finset.image_image, Function.comp_def, div_eq_mul_inv, mul_assoc,
    mul_comm ((q : ℚ)⁻¹)] using (hf.dilate hq).divide hp

end Reads

end Chowla.Law
end

-- Chowla.Law.Integral
/-! # Linearity and order for the ordinary law -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

variable (u : Cut) (b : ℕ) {f g : Obs}

@[simp] theorem I_const (a : ℝ) : I u b (fun _ _ => a) = b * a := by
  apply tendsto_nhds_unique (tendsto_I u b (bdd_const a))
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hX
  simp only [raw, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]
  rw [eq_div_iff (by positivity : (X:ℝ) ≠ 0)]
  ring

@[simp] theorem I_zero : I u b (fun _ _ => 0) = 0 := by simp

theorem I_add (hf : Bdd f) (hg : Bdd g) :
    I u b (fun X n => f X n + g X n) = I u b f + I u b g := by
  apply tendsto_nhds_unique (tendsto_I u b (hf.add hg))
  unfold raw
  simpa only [raw, sum_add_distrib, add_div] using (tendsto_I u b hf).add (tendsto_I u b hg)

theorem I_sub (hf : Bdd f) (hg : Bdd g) :
    I u b (fun X n => f X n - g X n) = I u b f - I u b g := by
  apply tendsto_nhds_unique (tendsto_I u b (hf.sub hg))
  unfold raw
  simpa only [raw, sum_sub_distrib, sub_div] using (tendsto_I u b hf).sub (tendsto_I u b hg)

theorem I_const_mul (c : ℝ) (hf : Bdd f) :
    I u b (fun X n => c * f X n) = c * I u b f := by
  apply tendsto_nhds_unique (tendsto_I u b ((bdd_const c).mul hf))
  unfold raw
  simpa only [raw, ← mul_sum, mul_div_assoc] using (tendsto_I u b hf).const_mul c

theorem I_mul_const (hf : Bdd f) (c : ℝ) :
    I u b (fun X n => f X n * c) = I u b f * c := by
  simp only [mul_comm _ c]
  exact I_const_mul u b c hf

theorem I_sum {α : Type*} (s : Finset α) (F : α → Obs) (h : ∀ a ∈ s, Bdd (F a)) :
    I u b (fun X n => ∑ a ∈ s, F a X n) = ∑ a ∈ s, I u b (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [forall_mem_insert] at h
    simp only [sum_insert ha, I_add u b h.1 (bdd_sum s F h.2), ih h.2]

theorem I_le (hf : Bdd f) (hg : Bdd g)
    (h : ∀ X n, 0 < n → n ≤ b*X → f X n ≤ g X n) :
    I u b f ≤ I u b g := by
  apply le_of_tendsto_of_tendsto (tendsto_I u b hf) (tendsto_I u b hg)
  exact Eventually.of_forall fun X =>
    div_le_div_of_nonneg_right
      (sum_le_sum fun i hi => h X (i+1) (by omega) (mem_range.mp hi)) (Nat.cast_nonneg X)

theorem I_mono (hf : Bdd f) (hg : Bdd g) (h : ∀ X n, f X n ≤ g X n) :
    I u b f ≤ I u b g := I_le u b hf hg fun X n _ _ => h X n

theorem I_congr (h : ∀ X n, 0 < n → n ≤ b*X → f X n = g X n) :
    I u b f = I u b g := by
  have he : raw b f = raw b g := by
    funext X
    exact congrArg (· / (X:ℝ)) (sum_congr rfl fun i hi => h X (i+1) (by omega) (mem_range.mp hi))
  unfold I
  rw [he]

theorem I_nonneg (hf : Bdd f) (h : ∀ X n, 0 ≤ f X n) : 0 ≤ I u b f := by
  simpa using I_mono u b (bdd_const 0) hf h

theorem abs_I_le (hf : Bdd f) : |I u b f| ≤ I u b (fun X n => |f X n|) := by
  apply le_of_tendsto_of_tendsto (tendsto_I u b hf).abs (tendsto_I u b hf.abs)
  filter_upwards with X
  simp only [raw, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem I_abs_bound {C : ℝ} (hf : ∀ X n, |f X n| ≤ C) : |I u b f| ≤ b * C := by
  apply (abs_I_le u b ⟨C, hf⟩).trans
  simpa using I_mono u b (Bdd.abs ⟨C, hf⟩) (bdd_const C) hf

end Chowla.Law
end
end

-- Chowla.Law.Cylinders
/-! # Exterior observations

The forbidden set is finite. Taking products and applying arbitrary maps to
finite collections of exterior observations therefore preserve omission of
that entire set. Affine pullback moves the forbidden sites along with the
sites that are read.
-/

noncomputable section

namespace Chowla.Law

variable {J E E' : Finset ℚ} {f g : ℕ → ℕ → ℝ}

theorem Reads.exterior (hf : Reads J f) (hd : Disjoint J E) :
    Exterior E f := ⟨J, hd, hf⟩

theorem Reads.base (hf : Reads ∅ f) : Exterior E f :=
  hf.exterior (by simp)

theorem Reads.signNat (i : ℕ) (hi : (i : ℚ) ∈ J) :
    Reads J (fun _ n => L (n+i)) := by
  simpa only [Nat.cast_one, one_mul, ← Int.natCast_add, Int.toNat_natCast] using
    (Reads.sign (J := J) 1 i Nat.one_pos (by simpa using hi))

theorem Reads.restrict (hf : Reads J f) (a : ℕ) :
    Reads J (fun X n => if n ≤ a*X then f X n else 0) := by
  have h := (Reads.threshold (J := J) 1 a 0).mul hf
  simpa only [Nat.cast_one, one_mul, add_zero, ← Int.natCast_mul,
              Int.ofNat_le, ite_mul, zero_mul] using h

theorem Reads.restrictDvd (hf : Reads J f) {d : ℕ} (hd : 0 < d) :
    Reads J (fun X n => if d ∣ n then f X n else 0) := by
  simpa only [ite_mul, one_mul, zero_mul] using (Reads.dvd hd).mul hf

namespace Exterior

theorem mono (hf : Exterior E f) (he : E' ⊆ E) : Exterior E' f := by
  obtain ⟨J, hJ, hj⟩ := hf
  exact hj.exterior (hJ.mono_right he)

theorem const (a : ℝ) : Exterior E (fun _ _ => a) :=
  (Reads.const a).base

theorem residue (q : ℕ) (hq : 0 < q) (F : ℕ → ℝ) :
    Exterior E (fun _ n => F (n % q)) :=
  (Reads.residue q hq F).base

theorem dvd {d : ℕ} (hd : 0 < d) :
    Exterior E (fun _ n => if d ∣ n then 1 else 0) :=
  (Reads.dvd hd).base

theorem threshold (a b : ℕ) (c : ℤ) :
    Exterior E (fun X n => if (a : ℤ) * n ≤ (b : ℤ) * X + c then 1 else 0) :=
  (Reads.threshold a b c).base

theorem sign (a : ℕ) (c : ℤ) (ha : 0 < a) (hc : (c : ℚ) / a ∉ E) :
    Exterior E (fun _ n => L (((a : ℤ) * n + c).toNat)) :=
  ⟨{(c : ℚ) / a}, Finset.disjoint_singleton_left.mpr hc, .sign a c ha (by simp)⟩

theorem signNat (i : ℕ) (hi : (i : ℚ) ∉ E) :
    Exterior E (fun _ n => L (n+i)) :=
  ⟨{(i : ℚ)}, Finset.disjoint_singleton_left.mpr hi, Reads.signNat i (by simp)⟩

theorem map (hf : Exterior E f) (F : ℝ → ℝ) :
    Exterior E (fun X n => F (f X n)) := by
  obtain ⟨J, hJ, hj⟩ := hf
  exact (hj.map F).exterior hJ

theorem map₂ (hf : Exterior E f) (hg : Exterior E g) (F : ℝ → ℝ → ℝ) :
    Exterior E (fun X n => F (f X n) (g X n)) := by
  obtain ⟨J, hJ, hj⟩ := hf
  obtain ⟨K, hK, hk⟩ := hg
  refine ⟨J ∪ K, Finset.disjoint_union_left.mpr ⟨hJ, hK⟩, ?_⟩
  exact (hj.mono Finset.subset_union_left).map₂ (hk.mono Finset.subset_union_right) F

theorem add (hf : Exterior E f) (hg : Exterior E g) :
    Exterior E (fun X n => f X n + g X n) := hf.map₂ hg (· + ·)

theorem sub (hf : Exterior E f) (hg : Exterior E g) :
    Exterior E (fun X n => f X n - g X n) := hf.map₂ hg (· - ·)

theorem mul (hf : Exterior E f) (hg : Exterior E g) :
    Exterior E (fun X n => f X n * g X n) := hf.map₂ hg (· * ·)

theorem div (hf : Exterior E f) (hg : Exterior E g) :
    Exterior E (fun X n => f X n / g X n) := hf.map₂ hg (· / ·)

theorem neg (hf : Exterior E f) : Exterior E (fun X n => -f X n) := hf.map (-·)

theorem abs (hf : Exterior E f) : Exterior E (fun X n => |f X n|) := hf.map (fun x => |x|)

theorem sq (hf : Exterior E f) : Exterior E (fun X n => (f X n)^2) := hf.map (· ^ 2)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℕ → ℝ}
    (hF : ∀ i ∈ s, Exterior E (F i)) :
    Exterior E (fun X n => ∑ i ∈ s, F i X n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Exterior.const (E := E) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem prod {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℕ → ℝ}
    (hF : ∀ i ∈ s, Exterior E (F i)) :
    Exterior E (fun X n => ∏ i ∈ s, F i X n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Exterior.const (E := E) 1)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self ..)).mul
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem restrict (hf : Exterior E f) (a : ℕ) :
    Exterior E (fun X n => if n ≤ a*X then f X n else 0) := by
  obtain ⟨J, hJ, hj⟩ := hf
  exact (hj.restrict a).exterior hJ

theorem restrictDvd (hf : Exterior E f) {d : ℕ} (hd : 0 < d) :
    Exterior E (fun X n => if d ∣ n then f X n else 0) := by
  obtain ⟨J, hJ, hj⟩ := hf
  exact (hj.restrictDvd hd).exterior hJ

theorem shift (hf : Exterior E f) (i : ℕ) :
    Exterior (E.image (fun r => r + i)) (fun X n => f X (n+i)) := by
  obtain ⟨J, hJ, hj⟩ := hf
  exact (hj.shift i).exterior ((Finset.disjoint_image (fun _ _ => add_right_cancel)).mpr hJ)

theorem shiftSub (hf : Exterior E f) (i : ℕ) :
    Exterior (E.image (fun r => r - i)) (fun X n => if i ≤ n then f X (n-i) else 0) := by
  obtain ⟨J, hJ, hj⟩ := hf
  have hinj : Function.Injective (fun r : ℚ => r - i) := by
    intro a b h
    simpa only [sub_eq_add_neg, add_left_inj] using h
  exact (hj.shiftSub i).exterior ((Finset.disjoint_image hinj).mpr hJ)

theorem dilate_image (hf : Exterior E f) {d : ℕ} (hd : 0 < d) :
    Exterior (E.image (fun r => r / d)) (fun X n => f X (d*n)) := by
  obtain ⟨J, hJ, hj⟩ := hf
  have hinj : Function.Injective (fun r : ℚ => r / d) :=
    fun _ _ => (div_left_inj₀ (Nat.cast_ne_zero.mpr hd.ne')).mp
  exact (hj.dilate hd).exterior ((Finset.disjoint_image hinj).mpr hJ)

theorem divide_image (hf : Exterior E f) {d : ℕ} (hd : 0 < d) :
    Exterior (E.image (fun r => d * r)) (fun X n => if d ∣ n then f X (n/d) else 0) := by
  obtain ⟨J, hJ, hj⟩ := hf
  have hinj : Function.Injective (fun r : ℚ => d * r) :=
    fun _ _ => mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')
  exact (hj.divide hd).exterior ((Finset.disjoint_image hinj).mpr hJ)

theorem dilate (hf : Exterior {0} f) {d : ℕ} (hd : 0 < d) :
    Exterior {0} (fun X n => f X (d*n)) := by
  simpa using hf.dilate_image hd

theorem divide (hf : Exterior {0} f) {d : ℕ} (hd : 0 < d) :
    Exterior {0} (fun X n => if d ∣ n then f X (n/d) else 0) := by
  simpa using hf.divide_image hd

theorem swap (hf : Exterior {0} f) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Exterior {0} (fun X n => if p ∣ n then f X (q*(n/p)) else 0) :=
  (hf.dilate hq).divide hp

end Exterior

end Chowla.Law
end

-- Chowla.Law.Quadratic
/-! # Squared errors of finite predictions -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

variable (u : Cut) (b : ℕ) {f g h : Obs}

theorem abs_L_eq {n : ℕ} (hn : 0 < n) : |L n| = 1 := by
  simp [L, ArithmeticFunction.liouville_apply hn.ne', abs_pow]

theorem abs_L (n : ℕ) : |L n| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, L]
  exact (abs_L_eq (Nat.pos_of_ne_zero hn)).le

theorem L_mul (d n : ℕ) : L (d*n) = L d * L n := by
  simp [L, ArithmeticFunction.liouville_apply_mul]

theorem L_sq {d : ℕ} (hd : 0 < d) : L d ^ 2 = 1 := by
  rw [← sq_abs, abs_L_eq hd, one_pow]

theorem unit_L : UnitBound fun _ n => L n := fun _ n => abs_L n

theorem bdd_L : Bdd fun _ n => L n := unit_L.bdd

def sqerr (u : Cut) (b : ℕ) (f g : Obs) : ℝ :=
  I u b (fun X n => (f X n - g X n)^2)

def loss (u : Cut) (b : ℕ) (f : Obs) : ℝ := sqerr u b (fun _ n => L n) f

theorem sqerr_nonneg (hf : Bdd f) (hg : Bdd g) : 0 ≤ sqerr u b f g :=
  I_nonneg u b (hf.sub hg).sq fun _ _ => sq_nonneg _

theorem loss_nonneg (hf : Bdd f) : 0 ≤ loss u b f := sqerr_nonneg u b bdd_L hf

theorem sqerr_comm (f g : Obs) : sqerr u b f g = sqerr u b g f := by
  exact I_congr u b fun _ _ _ _ => sub_sq_comm _ _

def clip (x : ℝ) := max (-1 : ℝ) (min 1 x)

theorem abs_clip (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_dist {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) : |x-clip y| ≤ |x-y| := by
  obtain ⟨lo, hi⟩ := abs_le.mp hx
  rcases le_total y (-1) with h|h
  · rw [clip, max_eq_left ((min_le_right _ _).trans h), abs_of_nonneg (by linarith : 0 ≤ x - -1),
      abs_of_nonneg (by linarith : 0 ≤ x-y)]
    linarith
  rcases le_total y 1 with k|k
  · rw [clip, min_eq_right k, max_eq_right h]
  rw [clip, min_eq_left k, max_eq_right (by norm_num : (-1:ℝ) ≤ 1),
    abs_of_nonpos (by linarith : x-1 ≤ 0), abs_of_nonpos (by linarith : x-y ≤ 0)]
  linarith

theorem unit_clip (f : Obs) : UnitBound fun X n => clip (f X n) := fun _ _ => abs_clip _

theorem loss_clip (hf : Bdd f) : loss u b (fun X n => clip (f X n)) ≤ loss u b f := by
  apply I_mono u b (bdd_L.sub (unit_clip f).bdd).sq (bdd_L.sub hf).sq
  intro X n
  rw [← sq_abs, ← sq_abs (L n - f X n)]
  exact pow_le_pow_left₀ (abs_nonneg _) (clip_dist (abs_L n) _) _

theorem loss_midpoint (hf : Bdd f) (hg : Bdd g) :
    4 * loss u b (fun X n => (f X n + g X n) / 2) =
    2 * loss u b f + 2 * loss u b g - sqerr u b f g := by
  have hh : Bdd (fun X n => (f X n + g X n) / 2) := by
    simp only [div_eq_mul_inv]
    exact (hf.add hg).mul (bdd_const _)
  unfold loss sqerr
  rw [← I_const_mul _ _ 4 (bdd_L.sub hh).sq, ← I_const_mul _ _ 2 (bdd_L.sub hf).sq,
    ← I_const_mul _ _ 2 (bdd_L.sub hg).sq]
  have ha := (bdd_const 2).mul (bdd_L.sub hf).sq
  have hb := (bdd_const 2).mul (bdd_L.sub hg).sq
  rw [← I_add _ _ ha hb, ← I_sub _ _ (ha.add hb) (hf.sub hg).sq]
  exact I_congr _ _ fun _ _ _ _ => by ring

def resid (u : Cut) (b : ℕ) (f g : Obs) : ℝ :=
  I u b (fun X n => (L n - f X n) * g X n)

theorem loss_variation (hf : Bdd f) (hg : Bdd g) (t : ℝ) :
    loss u b (fun X n => f X n + t * g X n) =
    loss u b f - (2*t) * resid u b f g + t^2 * I u b (fun X n => (g X n)^2) := by
  unfold loss sqerr resid
  have ha := (bdd_L.sub hf).sq
  have hb := (bdd_L.sub hf).mul hg
  rw [← I_const_mul _ _ _ hb, ← I_const_mul _ _ _ hg.sq,
    ← I_sub _ _ ha ((bdd_const _).mul hb),
    ← I_add _ _ (ha.sub ((bdd_const _).mul hb)) ((bdd_const _).mul hg.sq)]
  exact I_congr _ _ fun _ _ _ _ => by ring

/-- Cauchy–Schwarz against the constant function, without normalizing by b. -/
theorem I_sq_le (hf : Bdd f) :
    I u b f ^ 2 ≤ b * I u b (fun X n => (f X n)^2) := by
  apply le_of_tendsto_of_tendsto
    ((tendsto_I u b hf).pow 2) ((tendsto_I u b hf.sq).const_mul (b:ℝ))
  filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hX
  have e := Finset.sum_mul_sq_le_sq_mul_sq (range (b*X)) (fun _ => (1:ℝ))
    (fun i => f X (i+1))
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, mul_one] at e
  simp only [raw]
  field_simp
  linarith only [e]

theorem I_dist_sq_le (hf : Bdd f) (hg : Bdd g) :
    I u b (fun X n => |f X n - g X n|) ^ 2 ≤ b * sqerr u b f g := by
  simpa only [sq_abs, sqerr] using I_sq_le u b (hf.sub hg).abs

end Chowla.Law
end
end

-- Chowla.Law.Fit
/-! # Optimal prediction from the exterior signs -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

variable {u : Cut} {a b : ℕ} {f g : Obs} {δ ε : ℝ}

theorem Reads.bdd {J : Finset ℚ} (hf : Reads J f) : Bdd f := by
  obtain ⟨C, hC⟩ := (hf.finite_range.image (fun x : ℝ => |x|)).bddAbove
  exact ⟨C, fun X n => hC ⟨f X n, ⟨(X,n), rfl⟩, rfl⟩⟩

theorem Exterior.bdd {E : Finset ℚ} (hf : Exterior E f) : Bdd f := by
  obtain ⟨_, _, h⟩ := hf
  exact h.bdd

/-- The squared error of f on the initial segment is within δ of the best exterior prediction. -/
structure Fit (u : Cut) (b : ℕ) (f : Obs) (δ : ℝ) : Prop where
  ext : Exterior {0} f
  bound : UnitBound f
  near : ∀ g : Obs, Exterior {0} g → loss u b f ≤ loss u b g + δ

theorem exists_fit (u : Cut) (b : ℕ) (hδ : 0 < δ) : ∃ f : Obs, Fit u b f δ := by
  let A : Set ℝ := {x | ∃ g : Obs, Exterior {0} g ∧ x = loss u b g}
  have hA : A.Nonempty := ⟨_, fun _ _ => 0, ⟨∅, by simp, Reads.const _⟩, rfl⟩
  have ha : BddBelow A := by
    refine ⟨0, ?_⟩
    rintro x ⟨g, hg, rfl⟩
    exact loss_nonneg u b hg.bdd
  obtain ⟨_, ⟨g, hg, rfl⟩, hg'⟩ := exists_lt_of_csInf_lt hA
    (show sInf A < sInf A + δ from lt_add_of_pos_right _ hδ)
  refine ⟨fun X n => clip (g X n), hg.map _, unit_clip g, ?_⟩
  intro k hk
  exact ((loss_clip u b hg.bdd).trans hg'.le).trans
    (add_le_add_left (csInf_le ha ⟨k, hk, rfl⟩) _)

theorem Fit.nonneg (hf : Fit u b f δ) : 0 ≤ δ := by
  linarith only [hf.near f hf.ext]

theorem Fit.sqerr_le (hf : Fit u b f δ) (hg : Fit u b g ε) :
    sqerr u b f g ≤ 2 * (δ + ε) := by
  have hm : Exterior {0} (fun X n => (f X n + g X n) / 2) :=
    hf.ext.map₂ hg.ext fun x y => (x+y)/2
  linarith only [hf.near _ hm, hg.near _ hm,
    loss_midpoint u b hf.bound.bdd hg.bound.bdd]
end Chowla.Law
end
end

-- Chowla.Law.Select
/-! # Selection from finite observations

All the coordinates have finite ranges. Any function of their joint values
can therefore be written as a finite sum of products of level-set indicators.
In particular a maximizing wave and its optimizing phase can be chosen
from observed coordinates without using any of the forbidden sites.
-/

noncomputable section

noncomputable section
namespace Chowla.Law

variable {ι D : Type*} {J E : Finset ℚ}

/-- An arbitrary function of finitely many readings uses the same sites.
This includes an empty family and functions with discontinuities or ties. -/
theorem Reads.apply_fin [Fintype ι] {F : ι → Obs} (hF : ∀ i, Reads J (F i))
    (G : (ι → ℝ) → ℝ) : Reads J (fun X n => G (fun i => F i X n)) := by
  classical
  let S : Finset (ι → ℝ) := Fintype.piFinset fun i => (hF i).finite_range.toFinset
  let eqTest : (ι → ℝ) → ι → Obs := fun r i X n => if F i X n = r i then 1 else 0
  let term : (ι → ℝ) → Obs := fun r X n => G r * ∏ i, eqTest r i X n
  have hsum : (fun X n => G (fun i => F i X n)) =
      (fun X n => ∑ r ∈ S, term r X n) := by
    funext X n
    let x := fun i => F i X n
    have hx : x ∈ S := Fintype.mem_piFinset.mpr fun i =>
      (hF i).finite_range.mem_toFinset.mpr ⟨(X, n), rfl⟩
    rw [Finset.sum_eq_single_of_mem x hx]
    · simp [term, eqTest, x]
    · intro r _ hne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne.symm
      have hz : eqTest r i X n = 0 := ite_eq_right hi
      unfold term
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
  rw [hsum]
  refine Reads.sum S (F := term) fun r _ => ?_
  have ht : Reads J (fun X n => ∏ i, eqTest r i X n) :=
    Reads.prod Finset.univ (F := eqTest r) fun i _ =>
      (hF i).map (fun z => if z = r i then 1 else 0)
  exact (Reads.const (G r)).mul ht

/-- A finite family of exterior observations admits a common finite reading set. -/
theorem Exterior.common_reads [Fintype ι] {F : ι → Obs} (hF : ∀ i, Exterior E (F i)) :
    ∃ J : Finset ℚ, Disjoint J E ∧ ∀ i, Reads J (F i) := by
  unfold Exterior at hF
  choose T hdis hread using hF
  refine ⟨Finset.univ.biUnion T, ?_, ?_⟩
  · exact (Finset.disjoint_biUnion_left _ _ _).mpr fun i _ => hdis i
  · exact fun i => (hread i).mono (Finset.subset_biUnion_of_mem T (Finset.mem_univ i))

/-- Exterior observations are closed under arbitrary finite selection. -/
theorem Exterior.apply_fin [Fintype ι] {F : ι → Obs} (hF : ∀ i, Exterior E (F i))
    (G : (ι → ℝ) → ℝ) : Exterior E (fun X n => G (fun i => F i X n)) := by
  obtain ⟨J, hd, hJ⟩ := Exterior.common_reads hF
  exact (Reads.apply_fin hJ G).exterior hd

/-- The two coordinates of a complex-valued rule use only the given sites. -/
theorem Reads.apply_fin_complex [Fintype ι] {F : ι → Obs} (hF : ∀ i, Reads J (F i))
    (G : (ι → ℝ) → ℂ) :
    Reads J (fun X n => (G (fun i => F i X n)).re) ∧
    Reads J (fun X n => (G (fun i => F i X n)).im) :=
  ⟨Reads.apply_fin hF (fun x => (G x).re), Reads.apply_fin hF (fun x => (G x).im)⟩

/-- Both parts of an arbitrary complex function of a finite exterior tuple are exterior. -/
theorem Exterior.apply_fin_complex [Fintype ι] {F : ι → Obs} (hF : ∀ i, Exterior E (F i))
    (G : (ι → ℝ) → ℂ) :
    Exterior E (fun X n => (G (fun i => F i X n)).re) ∧
    Exterior E (fun X n => (G (fun i => F i X n)).im) :=
  ⟨Exterior.apply_fin hF (fun x => (G x).re), Exterior.apply_fin hF (fun x => (G x).im)⟩

/-- Complex input coordinates may themselves be supplied as two exterior readings. -/
theorem Exterior.apply_complex_fin [Fintype ι] {F : ι → ℕ → ℕ → ℂ}
    (hF : ∀ i, Exterior E (fun X n => (F i X n).re) ∧
      Exterior E (fun X n => (F i X n).im)) (G : (ι → ℂ) → ℂ) :
    Exterior E (fun X n => (G (fun i => F i X n)).re) ∧
    Exterior E (fun X n => (G (fun i => F i X n)).im) := by
  let A : ι ⊕ ι → Obs := Sum.elim
    (fun i X n => (F i X n).re) (fun i X n => (F i X n).im)
  have hA : ∀ i, Exterior E (A i) := by
    rintro (i | i)
    · exact (hF i).1
    · exact (hF i).2
  exact Exterior.apply_fin_complex hA
    (fun x => G (fun i => ⟨x (.inl i), x (.inr i)⟩))

/-- A deterministic choice of a maximizing index, including ties. -/
def maxIndex [Fintype D] [Nonempty D] (score : D → ℝ) : D :=
  (Finset.univ.exists_max_image score Finset.univ_nonempty).choose

theorem le_maxIndex [Fintype D] [Nonempty D] (score : D → ℝ) (d : D) :
    score d ≤ score (maxIndex score) :=
  (Finset.univ.exists_max_image score Finset.univ_nonempty).choose_spec.2 d (Finset.mem_univ d)

/-- Choose the largest entry in absolute value. -/
def maxNormIndex [Fintype D] [Nonempty D] (v : D → ℂ) : D :=
  maxIndex fun d => ‖v d‖

theorem norm_le_maxNormIndex [Fintype D] [Nonempty D] (v : D → ℂ) (d : D) :
    ‖v d‖ ≤ ‖v (maxNormIndex v)‖ :=
  le_maxIndex (fun e => ‖v e‖) d

/-- A norm-one multiplier taking the input to its magnitude, also defined at zero. -/
def alignPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else (‖z‖ : ℂ) / z

@[simp] theorem norm_alignPhase (z : ℂ) : ‖alignPhase z‖ = 1 := by
  by_cases hz : z = 0
  · rw [alignPhase, ite_eq_left hz, ← Complex.ofReal_one, Complex.norm_of_nonneg zero_le_one]
  · rw [alignPhase, ite_eq_right hz, Complex.norm_div, Complex.norm_of_nonneg (norm_nonneg z),
       div_self (norm_ne_zero_iff.mpr hz)]

theorem alignPhase_mul (z : ℂ) : alignPhase z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [alignPhase, hz]
  · rw [alignPhase, ite_eq_right hz, div_mul_cancel₀ _ hz]

variable [Fintype ι]

/-- Pair a wave with a real word. Any real weights can be put into the word. -/
def waveSum (w : ι → ℂ) (x : ι → ℝ) : ℂ :=
  ∑ i, (x i : ℂ) * w i

variable [Fintype D] [Nonempty D]

/-- A wave index chosen to maximize the magnitude of the pairing. -/
def waveIndex (W : D → ι → ℂ) (x : ι → ℝ) : D :=
  maxNormIndex fun d => waveSum (W d) x

theorem norm_le_waveIndex (W : D → ι → ℂ) (x : ι → ℝ) (d : D) :
    ‖waveSum (W d) x‖ ≤ ‖waveSum (W (waveIndex W x)) x‖ :=
  norm_le_maxNormIndex (fun e => waveSum (W e) x) d

theorem Exterior.select_wave {F : ι → Obs} (hF : ∀ i, Exterior E (F i)) (W : D → ι → ℂ)
    (i : ι) :
    Exterior E (fun X n => (W (waveIndex W (fun j => F j X n)) i).re) ∧
    Exterior E (fun X n => (W (waveIndex W (fun j => F j X n)) i).im) :=
  Exterior.apply_fin_complex hF (fun x => W (waveIndex W x) i)

/-- Rotate the maximizing wave by its optimal phase and retain its real part. -/
def selectedWave (W : D → ι → ℂ) (x : ι → ℝ) (i : ι) : ℝ :=
  (alignPhase (waveSum (W (waveIndex W x)) x) * W (waveIndex W x) i).re

theorem abs_selectedWave_le (W : D → ι → ℂ) (x : ι → ℝ) (i : ι) :
    |selectedWave W x i| ≤ ‖W (waveIndex W x) i‖ := by
  unfold selectedWave
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [Complex.norm_mul, norm_alignPhase, one_mul])

theorem sum_mul_selectedWave (W : D → ι → ℂ) (x y : ι → ℝ) :
    ∑ i, y i * selectedWave W x i =
      (alignPhase (waveSum (W (waveIndex W x)) x) * waveSum (W (waveIndex W x)) y).re := by
  let z := waveSum (W (waveIndex W x)) x
  change _ = (alignPhase z * waveSum _ y).re
  rw [waveSum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (alignPhase z), Complex.re_ofReal_mul]
  rfl

/-- The chosen real coefficients attain the maximum on the input. -/
theorem sum_mul_selectedWave_self (W : D → ι → ℂ) (x : ι → ℝ) :
    ∑ i, x i * selectedWave W x i = ‖waveSum (W (waveIndex W x)) x‖ := by
  rw [sum_mul_selectedWave, alignPhase_mul, Complex.ofReal_re]

/-- The same real coefficients can be tested on any other word. -/
theorem abs_sum_mul_selectedWave_le (W : D → ι → ℂ) (x y : ι → ℝ) :
    |∑ i, y i * selectedWave W x i| ≤ ‖waveSum (W (waveIndex W x)) y‖ := by
  rw [sum_mul_selectedWave]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [Complex.norm_mul, norm_alignPhase, one_mul])

theorem Exterior.selected_wave_real {F : ι → Obs} (hF : ∀ i, Exterior E (F i)) (W : D → ι → ℂ)
    (i : ι) : Exterior E (fun X n => selectedWave W (fun j => F j X n) i) :=
  Exterior.apply_fin hF (fun x => selectedWave W x i)

theorem Exterior.wave_maximum {F : ι → Obs} (hF : ∀ i, Exterior E (F i)) (W : D → ι → ℂ) :
    Exterior E (fun X n => ‖waveSum (W (waveIndex W (fun j => F j X n))) (fun i => F i X n)‖) :=
  Exterior.apply_fin hF (fun x => ‖waveSum (W (waveIndex W x)) x‖)

/-- Exterior linearization of a finite maximum. A single maximizing wave at a
given sample works simultaneously for all comparison words. -/
theorem Exterior.exists_wave_maximizer {F : ι → Obs} (hF : ∀ i, Exterior E (F i))
    (W : D → ι → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1) :
    ∃ U : ι → Obs, (∀ i, Exterior E (U i) ∧ UnitBound (U i)) ∧
    (∀ X n d, ‖waveSum (W d) (fun i => F i X n)‖ ≤ ∑ i, F i X n * U i X n) ∧
    ∀ X n, ∃ d, ∀ y : ι → ℝ, |∑ i, y i * U i X n| ≤ ‖waveSum (W d) y‖ := by
  refine ⟨fun i X n => selectedWave W (fun j => F j X n) i, ?_, ?_, ?_⟩
  · intro i
    exact ⟨Exterior.selected_wave_real hF W i,
      fun X n => (abs_selectedWave_le W (fun j => F j X n) i).trans (hW _ i)⟩
  · intro X n d
    exact (norm_le_waveIndex W (fun i => F i X n) d).trans_eq
      (sum_mul_selectedWave_self W (fun i => F i X n)).symm
  · intro X n
    exact ⟨waveIndex W (fun i => F i X n), abs_sum_mul_selectedWave_le W (fun i => F i X n)⟩

end Chowla.Law
end
end

-- Chowla.Levels.Marks
/-! # Ordered prime marks for §A.17

Each tuple has ordered coordinates, repetitions allowed. Removing one
coordinate from the product divisor gives exactly the same mark of
one lower order at the divided argument. No prime-power terms are lost.
-/

noncomputable section
noncomputable section

namespace Chowla.Levels.Band

/-- Reciprocal mass of the prime band. -/
def mass (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / (p : ℝ)

/-- Weight used in the lowering operator. -/
def weight (P : Finset ℕ) (p : ℕ) : ℝ := 1 / ((p : ℝ) * mass P)

/-- Normalized count of prime divisors from a single set. -/
def mark (P : Finset ℕ) (n : ℕ) : ℝ :=
  (mass P)⁻¹ * ∑ p ∈ P, if p ∣ n then (1:ℝ) else 0

/-- Real-valued count of ordered tuples whose product divides n.
The summation type includes all maps from Fin j into the band. -/
def count (P : Finset ℕ) (j n : ℕ) : ℝ :=
  ∑ v : Fin j → ↥P, if (∏ i, (v i : ℕ)) ∣ n then (1:ℝ) else 0

def ν (P : Finset ℕ) (j n : ℕ) : ℝ := (mass P)⁻¹ ^ j * count P j n

/-- In the application W is the single mark of the second prime range. -/
def F (P : Finset ℕ) (W : ℕ → ℝ) (j n : ℕ) : ℝ := L n * W n * ν P j n

theorem mass_pos {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) :
    0 < mass P := by
  refine Finset.sum_pos (fun p h => ?_) hP
  exact one_div_pos.mpr (by exact_mod_cast (hp p h).pos)

theorem weight_nonneg (P : Finset ℕ) (p : ℕ) : 0 ≤ weight P p := by
  have hm : 0 ≤ mass P := Finset.sum_nonneg fun i _ => by positivity
  unfold weight
  positivity

theorem sum_weight {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) :
    ∑ p ∈ P, weight P p = 1 := by
  simp only [weight, div_mul_eq_div_div, ← Finset.sum_div]
  exact div_self (mass_pos hp hP).ne'

@[simp] theorem count_zero (P : Finset ℕ) (n : ℕ) : count P 0 n = 1 := by
  simp [count]

@[simp] theorem nu_zero (P : Finset ℕ) (n : ℕ) : ν P 0 n = 1 := by simp [ν]

@[simp] theorem F_zero (P : Finset ℕ) (W : ℕ → ℝ) (n : ℕ) :
    F P W 0 n = L n * W n := by simp [F]

/-- Isolate the first prime. This also covers p dividing the remaining product. -/
theorem count_succ {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (j n : ℕ) :
    count P (j+1) n = ∑ p ∈ P, if p ∣ n then count P j (n / p) else 0 := by
  rw [count, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => ↥P)),
    Fintype.sum_prod_type]
  conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hpos := (hp p.val p.property).pos
  simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  by_cases hd : p.val ∣ n
  · rw [ite_eq_left hd]
    obtain ⟨m, rfl⟩ := hd
    simp only [Nat.mul_div_cancel_left m hpos, Nat.mul_dvd_mul_iff_left hpos, count]
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun v _ => ite_eq_right (fun h => hd ((dvd_mul_right _ _).trans h))

theorem nu_one {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    ν P 1 n = mark P n := by
  rw [ν, count_succ hp]
  simp [mark]

theorem nu_succ {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (j n : ℕ) :
    ν P (j+1) n = ∑ p ∈ P, if p ∣ n then (mass P)⁻¹ * ν P j (n / p) else 0 := by
  rw [ν, count_succ hp, pow_succ', Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split <;> simp [ν, mul_assoc]

theorem L_mul_prime {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    L (p*n) = -L n := by
  simp [L, ArithmeticFunction.liouville_apply_mul,
    ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp]

/-- The outer divisor mark is unchanged on multiplication by a prime
from the disjoint internal band. -/
theorem mark_mul {P Q : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hd : Disjoint P Q) {p : ℕ} (hmem : p ∈ P) (n : ℕ) :
    mark Q (p*n) = mark Q n := by
  unfold mark
  congr 1
  refine Finset.sum_congr rfl fun q hq' => ?_
  have hne : q ≠ p := by
    rintro rfl
    exact Finset.disjoint_left.mp hd hmem hq'
  have hc := (Nat.coprime_primes (hq q hq') (hp p hmem)).2 hne
  simp only [hc.dvd_mul_left]

/-- Exact one-step identity for the arithmetic coefficients themselves. -/
theorem F_succ {P : Finset ℕ} {W : ℕ → ℝ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : ∀ p ∈ P, ∀ n, W (p*n) = W n) (j n : ℕ) :
    F P W (j+1) n =
      ∑ p ∈ P, if p ∣ n then -(mass P)⁻¹ * F P W j (n / p) else 0 := by
  rw [F, nu_succ hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp' => ?_
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd, ite_eq_left hd]
    obtain ⟨m,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left m (hp p hp').pos, L_mul_prime (hp p hp'), hw p hp', F]
    ring
  · rw [ite_eq_right hd, ite_eq_right hd, mul_zero]

theorem F_one {P : Finset ℕ} {W : ℕ → ℝ} (hp : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    F P W 1 n = L n * W n * mark P n := by rw [F, nu_one hp]

end Chowla.Levels.Band
end
end

-- Chowla.Levels.Recurrence
/-! # The exact harmonic recurrence for ordered prime products

Harmonic sums are over the naturals. Division by zero contributes zero,
so the effective domain is precisely the positive integers.
-/

noncomputable section
noncomputable section
open Function

namespace Chowla.Levels

/-- Real part of the harmonic pairing against a real sequence. -/
def pairing (f : ℕ → ℝ) (a : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ, f n * (a n).re / (n : ℝ)

namespace Band

/-- Signed average of the multiplicative restrictions, with reciprocal weights. -/
def U (P : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ P, (-weight P p) • a (p*n)

theorem U_eq (P : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) :
    U P a n = -(∑ p ∈ P, weight P p • a (p*n)) := by
  simp [U, Finset.sum_neg_distrib]

theorem finite_U {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {a : ℕ → ℂ} (ha : HasFiniteSupport a) : HasFiniteSupport (U P a) := by
  refine Set.Finite.subset
    (P.finite_toSet.biUnion (fun p h => ha.fun_comp_of_injective
      (show Injective (fun n : ℕ => p*n) from fun _ _ e => Nat.mul_left_cancel (hp p h).pos e)))
    ?_
  intro n hn
  by_contra h
  apply hn
  refine Finset.sum_eq_zero fun p hmem => ?_
  have hz : a (p*n) = 0 := by
    by_contra hne
    exact h (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hmem, hne⟩⟩)
  rw [hz, smul_zero]

/-- Substitution at one prime, including its exact harmonic multiplier.
No summability hypothesis is needed for this reindexing. -/
theorem single_prime (P : Finset ℕ) {p : ℕ} (hp : 0 < p) (f : ℕ → ℝ) (a : ℕ → ℂ) :
    (∑' n : ℕ, (if p ∣ n then -(mass P)⁻¹ * f (n/p) else 0) * (a n).re / (n : ℝ)) =
      ∑' n : ℕ, f n * ((-weight P p) • a (p*n)).re / (n : ℝ) := by
  have hinj : Injective (fun m : ℕ => p*m) := fun _ _ e => Nat.mul_left_cancel hp e
  let g (n : ℕ) := (if p ∣ n then -(mass P)⁻¹ * f (n/p) else 0) * (a n).re / (n : ℝ)
  have hs : support g ⊆ Set.range (fun m : ℕ => p*m) := by
    intro n hn
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      exact ⟨m, rfl⟩
    · exact (hn (by simp [g, hd])).elim
  rw [← hinj.tsum_eq hs]
  refine tsum_congr fun n => ?_
  simp only [g, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left n hp, Nat.cast_mul,
    Complex.smul_re, smul_eq_mul, weight, div_eq_mul_inv, mul_inv_rev]
  ring

theorem summable_pairing (f : ℕ → ℝ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    Summable fun n : ℕ => f n * (a n).re / (n : ℝ) := by
  apply summable_of_hasFiniteSupport
  refine Set.Finite.subset ha fun n hn => ?_
  intro hz
  exact hn (by simp [hz])

/-- Removing one coordinate gives the exact recurrence at every order
with any supplementary weight invariant under the selected primes. -/
theorem recurrence_invariant {P : Finset ℕ} {W : ℕ → ℝ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : ∀ p ∈ P, ∀ n, W (p*n) = W n)
    (j : ℕ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    pairing (F P W (j+1)) a = pairing (F P W j) (U P a) := by
  have hr (p : ℕ) (hmem : p ∈ P) :
      Summable fun n : ℕ => F P W j n * ((-weight P p) • a (p*n)).re / (n : ℝ) := by
    have hinj : Injective (fun n : ℕ => p*n) := fun _ _ e => Nat.mul_left_cancel (hp p hmem).pos e
    have hfin : HasFiniteSupport fun n : ℕ => (-weight P p) • a (p*n) :=
      HasFiniteSupport.smul_right (fun _ => -weight P p) (ha.fun_comp_of_injective hinj)
    exact summable_pairing _ hfin
  let f (p n : ℕ) := if p ∣ n then -(mass P)⁻¹ * F P W j (n/p) else 0
  have hl (p : ℕ) (_ : p ∈ P) :
      Summable fun n : ℕ => f p n * (a n).re / (n : ℝ) := summable_pairing _ ha
  calc
    _ = ∑' n : ℕ, ∑ p ∈ P, f p n * (a n).re / (n : ℝ) := by
      refine tsum_congr fun n => ?_
      simp only [F_succ hp hw, f, Finset.sum_mul, Finset.sum_div]
    _ = ∑ p ∈ P, ∑' n : ℕ, f p n * (a n).re / (n : ℝ) :=
      Summable.tsum_finsetSum hl
    _ = ∑ p ∈ P, ∑' n : ℕ, F P W j n * ((-weight P p) • a (p*n)).re / (n : ℝ) :=
      Finset.sum_congr rfl fun p hmem => single_prime P (hp p hmem).pos _ _
    _ = ∑' n : ℕ, ∑ p ∈ P, F P W j n * ((-weight P p) • a (p*n)).re / (n : ℝ) :=
      (Summable.tsum_finsetSum hr).symm
    _ = _ := by
      refine tsum_congr fun n => ?_
      simp only [U, Complex.re_sum, Finset.mul_sum, Finset.sum_div]

/-- The exact identity (E:rec) for the two disjoint prime bands of §A.17. -/
theorem recurrence {P Q : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hd : Disjoint P Q)
    (j : ℕ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    pairing (F P (mark Q) (j+1)) a = pairing (F P (mark Q) j) (U P a) :=
  recurrence_invariant hp (fun _ hmem => mark_mul hp hq hd hmem) j ha

end Band
end Chowla.Levels
end
end

-- Chowla.Levels.Harmonic
/-! # The finite walk on actual harmonic sequences

The abstract size and pairings are instantiated on complex sequences.
It remains to supply only geometric closure of the wave class and the
local analytic estimates. The exact recurrence is automatic.
-/

noncomputable section
noncomputable section
open Function

namespace Chowla.Levels.Harmonic

/-- Real part of the complex pairing at one integer. -/
def term (a b : ℕ → ℂ) (n : ℕ) : ℝ :=
  ((a n).re * (b n).re + (a n).im * (b n).im) / (n : ℝ)

/-- Real part of the harmonic inner product. -/
def cross (a b : ℕ → ℂ) : ℝ := ∑' n, term a b n

/-- Harmonic size of a complex sequence. -/
def size (a : ℕ → ℂ) : ℝ := Real.sqrt (cross a a)

theorem size_nonneg (a : ℕ → ℂ) : 0 ≤ size a := Real.sqrt_nonneg _

theorem term_nonneg (a : ℕ → ℂ) (n : ℕ) : 0 ≤ term a a n := by
  unfold term
  exact div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Nat.cast_nonneg _)

theorem size_sq (a : ℕ → ℂ) : size a ^ 2 = cross a a :=
  Real.sq_sqrt (tsum_nonneg (term_nonneg a))

theorem size_scale (a : ℕ → ℂ) {t : ℝ} (ht : 0 ≤ t) : size (t • a) = t * size a := by
  have h : cross (t • a) (t • a) = t ^ 2 * cross a a := by
    rw [cross, cross, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [term, Pi.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [size, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]
  rfl

theorem summable_term {a : ℕ → ℂ} (ha : HasFiniteSupport a) (b : ℕ → ℂ) :
    Summable (term a b) := by
  apply summable_of_hasFiniteSupport
  refine Set.Finite.subset ha fun n hn => ?_
  intro hz
  exact hn (by simp [term, hz])

theorem size_sub {a b : ℕ → ℂ} (ha : HasFiniteSupport a) (hb : HasFiniteSupport b) (t : ℝ) :
    size (a - t • b) ^ 2 = size a ^ 2 - 2 * t * cross a b + t ^ 2 * size b ^ 2 := by
  have h₁ := summable_term ha a
  have h₂ := (summable_term ha b).mul_left (2*t)
  have h₃ := (summable_term hb b).mul_left (t^2)
  simp only [size_sq, cross]
  rw [← tsum_mul_left, ← tsum_mul_left, ← h₁.tsum_sub h₂, ← (h₁.sub h₂).tsum_add h₃]
  refine tsum_congr fun n => ?_
  simp only [term, Pi.sub_apply, Pi.smul_apply, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  ring

theorem pairing_scale (f : ℕ → ℝ) (a : ℕ → ℂ) (t : ℝ) :
    pairing f (t • a) = t * pairing f a := by
  rw [pairing, pairing, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Pi.smul_apply, Complex.smul_re, smul_eq_mul]
  ring

theorem pairing_sub (f : ℕ → ℝ) {a b : ℕ → ℂ}
    (ha : HasFiniteSupport a) (hb : HasFiniteSupport b) (t : ℝ) :
    pairing f (a - t • b) = pairing f a - t * pairing f b := by
  have h₁ := Band.summable_pairing f ha
  have h₂ := (Band.summable_pairing f hb).mul_left t
  unfold pairing
  rw [← tsum_mul_left, ← h₁.tsum_sub h₂]
  refine tsum_congr fun n => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, Complex.sub_re, Complex.smul_re, smul_eq_mul]
  ring

/-- An admissibility predicate on complex sequences indexed by level,
support radius, and cost. -/
abbrev Tests := ℕ → ℝ → ℝ → (ℕ → ℂ) → Prop

/-- Algebraic stability of the test class itself. -/
structure Closed (D : Tests) (P : Finset ℕ) (ξ : ℝ) : Prop where
  finite {j : ℕ} {r k : ℝ} {a : ℕ → ℂ} : D j r k a → HasFiniteSupport a
  weaken {j : ℕ} {r r' k k' : ℝ} {a : ℕ → ℂ} : D j r k a → r ≤ r' → k ≤ k' → D j r' k' a
  scale {j : ℕ} {r k t : ℝ} {a : ℕ → ℂ} :
    D j r k a → 0 ≤ t → D j r (t*k) (t • a)
  sub {j : ℕ} {r k l : ℝ} {a b : ℕ → ℂ} :
    D j r k a → D j r l b → D j r (k+l) (a-b)
  lower {j : ℕ} {r k : ℝ} {a : ℕ → ℂ} :
    D (j+1) r k a → D j (r+ξ) (3*k) (Band.U P a)

/-- Harmonic model with first prime band P and second prime band Q. -/
def model (D : Tests) (P Q : Finset ℕ) : Scheme (ℕ → ℂ) where
  test := D
  U := Band.U P
  size := size
  cross := cross
  pair j := pairing (Band.F P (Band.mark Q) j)

/-- Closure and the disjoint prime sets imply the abstract structural rules. -/
theorem Closed.rules {D : Tests} {P Q : Finset ℕ} {ξ : ℝ} (H : Closed D P ξ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q) (hd : Disjoint P Q) :
    (model D P Q).Rules ξ where
  nonneg := size_nonneg
  weaken := H.weaken
  scale := H.scale
  sub := H.sub
  size_scale _ ht := size_scale _ ht
  size_sub t ha hb := size_sub (H.finite ha) (H.finite hb) t
  pair_scale t _ := pairing_scale _ _ t
  pair_sub t ha hb := pairing_sub _ (H.finite ha) (H.finite hb) t
  lower := H.lower
  recurrence ha := Band.recurrence hp hq hd _ (H.finite ha)

end Chowla.Levels.Harmonic
end
end

-- Chowla.Levels.Endpoints
/-! # The two elementary norm bounds of §A.17

If the support ratio is at most D, its harmonic mass on multiples of d
is at most D/d by counting the quotients up to D times the minimum.
With D = 64 and the second reciprocal mass at least two this already
gives the constant ten at level zero. At the initial level D = 16
gives the required norm bound four.
-/

noncomputable section
noncomputable section
open Function

namespace Chowla.Levels
open Band

/-- A finite set of positive integers of multiplicative diameter at most D. -/
structure Window (S : Finset ℕ) (D : ℕ) : Prop where
  positive : ∀ n ∈ S, 0 < n
  ratio : ∀ n ∈ S, ∀ m ∈ S, n ≤ D * m

namespace Window
variable {S : Finset ℕ} {D : ℕ} (h : Window S D)
include h

/-- A harmonic estimate with any positive modulus. -/
theorem multiples {d : ℕ} (hd : 0 < d) :
    ∑ n ∈ S, (if d ∣ n then (1:ℝ) else 0) / (n : ℝ) ≤ (D : ℝ) / (d : ℝ) := by
  let T := S.filter (fun n => d ∣ n)
  have heq : (∑ n ∈ S, (if d ∣ n then (1:ℝ) else 0) / (n : ℝ)) =
      ∑ n ∈ T, 1 / (n : ℝ) := by simp [T, Finset.sum_filter, ite_div]
  rw [heq]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [T, hS]
    positivity
  let m := S.min' hS
  have hm : m ∈ S := S.min'_mem _
  have hmpos := h.positive m hm
  have hcard : T.card ≤ D * m / d := by
    have hsub : Set.MapsTo (fun n : ℕ => n / d) (T : Set ℕ)
        (Finset.Icc 1 (D * m / d)) := by
      intro n hn
      obtain ⟨hn',hdn⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (h.positive n hn') hdn) hd,
        Nat.div_le_div_right (h.ratio n hn' m hm)⟩
    have hinj : Set.InjOn (fun n : ℕ => n / d) (T : Set ℕ) := by
      intro n hn n' hn' he
      have hh := congrArg (fun m : ℕ => d*m) he
      change d * (n / d) = d * (n' / d) at hh
      rwa [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2,
        Nat.mul_div_cancel' (Finset.mem_filter.mp hn').2] at hh
    simpa using Finset.card_le_card_of_injOn (fun n : ℕ => n / d) hsub hinj
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hmpos
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  calc
    _ ≤ ∑ _n ∈ T, 1 / (m:ℝ) := by
      refine Finset.sum_le_sum fun n hn => one_div_le_one_div_of_le hm' ?_
      exact_mod_cast S.min'_le n (Finset.mem_filter.mp hn).1
    _ = (T.card : ℝ) / (m:ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_le_div_iff₀ hm' hd']
      exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hcard

theorem harmonic : ∑ n ∈ S, 1 / (n:ℝ) ≤ (D:ℝ) := by
  simpa using h.multiples (d := 1) Nat.one_pos

private theorem pair_marks {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (∑ n ∈ S, (if p ∣ n then (1:ℝ) else 0) * (if q ∣ n then (1:ℝ) else 0) / (n:ℝ)) ≤
      (D:ℝ) * (1 / (p:ℝ)) * (1 / (q:ℝ)) +
        (if p = q then (D:ℝ) * (1 / (p:ℝ)) else 0) := by
  by_cases hne : p = q
  · subst q
    have hpos : 0 ≤ (D:ℝ) * (1 / (p:ℝ)) * (1 / (p:ℝ)) := by positivity
    calc
      _ = ∑ n ∈ S, (if p ∣ n then (1:ℝ) else 0) / (n:ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        split <;> simp
      _ ≤ (D:ℝ) / (p:ℝ) := h.multiples hp.pos
      _ ≤ _ := by
        simp only [ite_true, mul_one_div] at hpos ⊢
        exact le_add_of_nonneg_left hpos
  · have hc := (Nat.coprime_primes hp hq).2 hne
    calc
      _ = ∑ n ∈ S, (if p*q ∣ n then (1:ℝ) else 0) / (n:ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hiff : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
          ⟨fun hh => ⟨(dvd_mul_right _ _).trans hh, (dvd_mul_left _ _).trans hh⟩,
            fun hh => hc.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
        by_cases hp' : p ∣ n <;> by_cases hq' : q ∣ n <;> simp [hiff, hp', hq']
      _ ≤ (D:ℝ) / ((p*q:ℕ):ℝ) := h.multiples (Nat.mul_pos hp.pos hq.pos)
      _ = _ := by simp only [Nat.cast_mul, div_mul_eq_div_div, ite_eq_right hne, add_zero, mul_one_div]

/-- Both prime-square coincidences and distinct-prime terms are included. -/
theorem second_moment {Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) :
    ∑ n ∈ S, mark Q n ^ 2 / (n:ℝ) ≤
      (mass Q)⁻¹ ^ 2 * ((D:ℝ) * mass Q * mass Q + (D:ℝ) * mass Q) := by
  let f (p n : ℕ) := if p ∣ n then (1:ℝ) else 0
  have hexp (n : ℕ) : mark Q n ^ 2 / (n:ℝ) =
      (mass Q)⁻¹ ^ 2 * (∑ p ∈ Q, ∑ q ∈ Q, f p n * f q n / (n:ℝ)) := by
    unfold mark f
    rw [mul_pow, sq (∑ p ∈ Q, _), Finset.sum_mul_sum, mul_div_assoc]
    simp only [Finset.sum_div]
  simp_rw [hexp]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc
    _ = ∑ p ∈ Q, ∑ q ∈ Q, ∑ n ∈ S, f p n * f q n / (n:ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ Q, ∑ q ∈ Q, ((D:ℝ) * (1 / (p:ℝ)) * (1 / (q:ℝ)) +
          (if p = q then (D:ℝ) * (1 / (p:ℝ)) else 0)) := by
      exact Finset.sum_le_sum fun p hp =>
        Finset.sum_le_sum fun q hq' => h.pair_marks (hq p hp) (hq q hq')
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · unfold mass
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, Finset.sum_mul]
      · unfold mass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => by simp [hp]

theorem mark_sq_le {Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) (hm : 2 ≤ mass Q) :
    ∑ n ∈ S, mark Q n ^ 2 / (n:ℝ) ≤ (D:ℝ) * (3/2) := by
  have hpos : 0 < mass Q := by linarith
  refine le_trans (h.second_moment hq) ?_
  rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (D:ℝ) * mass Q by positivity)]

end Window

namespace Harmonic

/-- A positive finite window can be used for all sums involving this test. -/
def Supported (a : ℕ → ℂ) (D : ℕ) : Prop :=
  ∃ S : Finset ℕ, Window S D ∧ ∀ n, n ∉ S → a n = 0

theorem finite_of_supported {a : ℕ → ℂ} {D : ℕ} (ha : Supported a D) :
    HasFiniteSupport a := by
  obtain ⟨S,_,hs⟩ := ha
  exact Set.Finite.subset S.finite_toSet fun n hn => by_contra fun hu => hn (hs n hu)

theorem size_eq_sum {a : ℕ → ℂ} {S : Finset ℕ} (ha : ∀ n, n ∉ S → a n = 0) :
    size a ^ 2 = ∑ n ∈ S, term a a n := by
  rw [size_sq, cross]
  exact tsum_eq_sum fun n hn => by simp [term, ha n hn]

theorem size_le_four {a : ℕ → ℂ} (ha : Supported a 16) (hu : ∀ n, ‖a n‖ ≤ 1) :
    size a ≤ 4 := by
  obtain ⟨S,h,hs⟩ := ha
  have he : size a ^ 2 ≤ 16 := by
    rw [size_eq_sum hs]
    refine le_trans (Finset.sum_le_sum (g := fun n : ℕ => 1 / (n:ℝ)) ?_) ?_
    · intro n _
      rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hu n)) (Nat.cast_nonneg _)
    · simpa using h.harmonic
  nlinarith

/-- Harmonic Cauchy–Schwarz on any finite support of the second input. -/
theorem pairing_sq_le (f : ℕ → ℝ) {a : ℕ → ℂ} {S : Finset ℕ} (ha : ∀ n, n ∉ S → a n = 0) :
    pairing f a ^ 2 ≤ (∑ n ∈ S, f n ^ 2 / (n:ℝ)) * size a ^ 2 := by
  rw [pairing, tsum_eq_sum (s := S) (fun n hn => by simp [ha n hn]), size_eq_sum ha]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => by positivity)
    (fun n _ => term_nonneg _ n) ?_
  intro n _
  rw [term, div_pow, mul_pow, div_mul_div_comm, sq (n:ℝ)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sq (a n).re]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_self_nonneg _)) (sq_nonneg _)

/-- The endpoint estimate at level zero on support radius at most three. -/
theorem low {P Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) (hm : 2 ≤ mass Q)
    {a : ℕ → ℂ} (ha : Supported a 64) :
    pairing (F P (mark Q) 0) a ≤ 10 * size a := by
  obtain ⟨S,h,hs⟩ := ha
  have h₁ (n : ℕ) (hn : n ∈ S) : L n ^ 2 = 1 := by
    rw [L, ArithmeticFunction.liouville_apply (h.positive n hn).ne']
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have he : (∑ n ∈ S, F P (mark Q) 0 n ^ 2 / (n:ℝ)) ≤ 100 := by
    calc
      _ = ∑ n ∈ S, mark Q n ^ 2 / (n:ℝ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [F_zero, mul_pow, h₁ n hn, one_mul]
      _ ≤ _ := by
        have h₂ := h.mark_sq_le hq hm
        norm_num at h₂
        linarith
  have hh := (pairing_sq_le (F P (mark Q) 0) hs).trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  by_contra! hb
  have hpos : 0 ≤ 10 * size a := mul_nonneg (by norm_num) (size_nonneg _)
  nlinarith only [hh, mul_pos (sub_pos.mpr hb) (add_pos_of_pos_of_nonneg (hpos.trans_lt hb) hpos)]

end Harmonic
end Chowla.Levels
end
end

-- Chowla.Levels.Windows
/-! # Support windows for the harmonic walk

At center y and radius r the support is in [y / 2^r, y * 2^r].
The centers include the base case j=0 and coincide with Z B^(j-1).
-/

noncomputable section
noncomputable section

namespace Chowla.Levels.Harmonic

def InWindow (y r : ℝ) (a : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, a n ≠ 0 → y ≤ (n:ℝ) * (2:ℝ) ^ r ∧ (n:ℝ) ≤ y * (2:ℝ) ^ r

namespace InWindow

variable {y r r' : ℝ} {a b : ℕ → ℂ}

theorem finite (h : InWindow y r a) : Function.HasFiniteSupport a := by
  refine Set.Finite.subset (Finset.Iic ⌈y * (2:ℝ) ^ r⌉₊).finite_toSet fun n hn => ?_
  apply Finset.mem_Iic.mpr
  exact_mod_cast ((h n hn).2.trans (Nat.le_ceil _))

theorem supported (h : InWindow y r a) (hy : 0 < y) {m : ℕ}
    (hm : (2:ℝ) ^ r ≤ (m:ℝ)) : Supported a (m ^ 2) := by
  classical
  let S := (show (Function.support a).Finite from h.finite).toFinset
  have hs (n : ℕ) : n ∈ S ↔ a n ≠ 0 := by simp [S]
  refine ⟨S, ⟨?_,?_⟩, ?_⟩
  · intro n hn
    have hl := (h n ((hs n).mp hn)).1
    by_contra! hzero
    have hn' : n = 0 := by omega
    simp [hn'] at hl
    exact (not_le.mpr hy) hl
  · intro n hn k hk
    have hr : (n:ℝ) ≤ (k:ℝ) * ((m:ℝ) ^ 2) := by
      calc
        _ ≤ y * (2:ℝ) ^ r := (h n ((hs n).mp hn)).2
        _ ≤ ((k:ℝ) * (2:ℝ) ^ r) * (2:ℝ) ^ r :=
          mul_le_mul_of_nonneg_right (h k ((hs k).mp hk)).1 (by positivity)
        _ = (k:ℝ) * ((2:ℝ) ^ r) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) (by positivity)
    rw [mul_comm]
    exact_mod_cast hr
  · intro n hn
    exact of_not_not (fun hne => hn ((hs n).mpr hne))

theorem supported16 (h : InWindow y 2 a) (hy : 0 < y) : Supported a 16 := by
  simpa using h.supported hy (m := 4) (by norm_num)

theorem supported64 (h : InWindow y r a) (hy : 0 < y) (hr : r ≤ 3) : Supported a 64 := by
  have he : (2:ℝ) ^ r ≤ (8:ℕ) := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hr)
    norm_num
  simpa using h.supported hy he

theorem mono (h : InWindow y r a) (hy : 0 < y) (hr : r ≤ r') : InWindow y r' a := by
  intro n hn
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hr
  exact ⟨(h n hn).1.trans (mul_le_mul_of_nonneg_left he (by positivity)),
    (h n hn).2.trans (mul_le_mul_of_nonneg_left he hy.le)⟩

theorem scale (h : InWindow y r a) (t : ℝ) : InWindow y r (t • a) := by
  intro n hn
  apply h n
  intro hz
  exact hn (by simp [hz])

theorem sub (ha : InWindow y r a) (hb : InWindow y r b) : InWindow y r (a-b) := by
  intro n hn
  by_cases h : a n = 0
  · exact hb n (fun hb => hn (by simp [h,hb]))
  · exact ha n h

/-- The support cost of lowering is precisely one band width. -/
theorem lower {P : Finset ℕ} {z ξ : ℝ} (h : InWindow z r a)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hcent : ∀ p ∈ P, z ≤ (p:ℝ) * y ∧ (p:ℝ) * y ≤ z * (2:ℝ) ^ ξ)
    (hy : 0 < y) (hξ : 0 ≤ ξ) : InWindow y (r+ξ) (Band.U P a) := by
  intro n hn
  have hhit : ∃ p ∈ P, a (p*n) ≠ 0 := by
    by_contra! hm
    apply hn
    exact Finset.sum_eq_zero fun p hmem => by rw [hm p hmem, smul_zero]
  obtain ⟨p,hmem,ha⟩ := hhit
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (hp p hmem).pos
  obtain ⟨hl,hu⟩ := h _ ha
  rw [Nat.cast_mul] at hl hu
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  constructor
  · apply le_of_mul_le_mul_left _ hp₀
    calc
      _ ≤ z * (2:ℝ) ^ ξ := (hcent p hmem).2
      _ ≤ ((p:ℝ) * n * (2:ℝ) ^ r) * (2:ℝ) ^ ξ :=
        mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ hp₀
    calc
      _ ≤ z * (2:ℝ) ^ r := hu
      _ ≤ (p:ℝ) * y * (2:ℝ) ^ r := mul_le_mul_of_nonneg_right (hcent p hmem).1 (by positivity)
      _ ≤ (p:ℝ) * y * (2:ℝ) ^ r * (2:ℝ) ^ ξ :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) hξ)
      _ = _ := by ring

end InWindow

/-- The center at level one is Z and B is the lower edge of the narrow band. -/
def center (Z B : ℝ) (j : ℕ) : ℝ := Z / B * B ^ j

theorem center_pos {Z B : ℝ} (hZ : 0 < Z) (hB : 0 < B) (j : ℕ) :
    0 < center Z B j := by unfold center; positivity

theorem center_succ {Z B : ℝ} (hB : 0 < B) (j : ℕ) :
    center Z B (j+1) = Z * B ^ j := by
  rw [center, pow_succ]
  field_simp

theorem center_shift (Z B : ℝ) (j : ℕ) :
    center Z B (j+1) = B * center Z B j := by
  rw [center, center, pow_succ]
  ring

/-- Cost is allowed to depend on the level through the aligned block length. -/
abbrev Cost := ℕ → ℝ → (ℕ → ℂ) → Prop

/-- Required closure of the block costs. The lowering bound is the
three-block splitting bound. No support hypotheses occur here. -/
structure CostRules (cost : Cost) (P : Finset ℕ) : Prop where
  mono {j : ℕ} {k k' : ℝ} {a : ℕ → ℂ} : cost j k a → k ≤ k' → cost j k' a
  scale {j : ℕ} {k t : ℝ} {a : ℕ → ℂ} :
    cost j k a → 0 ≤ t → cost j (t*k) (t • a)
  sub {j : ℕ} {k l : ℝ} {a b : ℕ → ℂ} :
    cost j k a → cost j l b → cost j (k+l) (a-b)
  lower {j : ℕ} {k : ℝ} {a : ℕ → ℂ} : cost (j+1) k a → cost j (3*k) (Band.U P a)
  unit {a : ℕ → ℂ} : cost 1 1 a → ∀ n, ‖a n‖ ≤ 1

def tests (cost : Cost) (Z B : ℝ) : Tests :=
  fun j r k a => InWindow (center Z B j) r a ∧ cost j k a

theorem CostRules.closed {cost : Cost} {P : Finset ℕ} {Z B ξ : ℝ} (H : CostRules cost P)
    (hZ : 0 < Z) (hB : 0 < B) (hξ : 0 ≤ ξ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hband : ∀ p ∈ P, B ≤ (p:ℝ) ∧ (p:ℝ) ≤ B * (2:ℝ) ^ ξ) :
    Closed (tests cost Z B) P ξ where
  finite ha := ha.1.finite
  weaken ha hr hk := ⟨ha.1.mono (center_pos hZ hB _) hr, H.mono ha.2 hk⟩
  scale ha ht := ⟨ha.1.scale _, H.scale ha.2 ht⟩
  sub ha hb := ⟨ha.1.sub hb.1, H.sub ha.2 hb.2⟩
  lower := by
    intro j r k a ha
    have hc := center_pos hZ hB j
    refine ⟨ha.1.lower hp ?_ hc hξ, H.lower ha.2⟩
    intro p hmem
    rw [center_shift]
    refine ⟨mul_le_mul_of_nonneg_right (hband p hmem).1 hc.le, ?_⟩
    calc
      _ ≤ B * (2:ℝ) ^ ξ * center Z B j :=
        mul_le_mul_of_nonneg_right (hband p hmem).2 hc.le
      _ = _ := by ring

end Chowla.Levels.Harmonic
end
end

-- Chowla.Levels.Application
/-! # Finite walk on the ordered-prime sequence

The two analytic inputs are the raising estimate for the wave class and
the high-level estimate on the marked sequence. Theorem LocalEstimates.initial
then excludes the starting pairing at level one. The geometry of the support,
harmonic Cauchy–Schwarz at the lower endpoint, all norm and recurrence
identities, and the walk are proved inside the reduction.
-/

noncomputable section
noncomputable section
open Function
open scoped ComplexConjugate

namespace Chowla.Levels.Harmonic
open Band

/-- Harmonic complex inner product, linear in the first entry. -/
def ip (a b : ℕ → ℂ) : ℂ := ∑' n : ℕ, a n * conj (b n) / (n:ℂ)

theorem re_ip (a : ℕ → ℂ) {b : ℕ → ℂ} (hb : HasFiniteSupport b) :
    (ip a b).re = cross a b := by
  classical
  let S := (show (support b).Finite from hb).toFinset
  have hs (n : ℕ) (hn : n ∉ S) : b n = 0 := by simpa [S] using hn
  rw [ip, tsum_eq_sum (s := S) (fun n hn => by simp [hs n hn]),
    Complex.re_sum, cross, tsum_eq_sum (s := S) (fun n hn => by simp [term, hs n hn])]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
  simp [term, Complex.mul_re]

theorem re_ip_real (f : ℕ → ℝ) {b : ℕ → ℂ} (hb : HasFiniteSupport b) :
    (ip (fun n => (f n : ℂ)) b).re = pairing f b := by
  rw [re_ip _ hb]
  refine tsum_congr fun n => ?_
  simp [term]

theorem cross_diff_le (a : ℕ → ℂ) {b : ℕ → ℂ} (hb : HasFiniteSupport b) (v : ℝ) :
    |cross a b - v| ≤ ‖ip a b - (v : ℂ)‖ := by
  simpa only [Complex.sub_re, Complex.ofReal_re, re_ip _ hb] using
    Complex.abs_re_le_norm (ip a b - (v : ℂ))

/-- Prime and support parameters. The first band is P and Q is the
independently marked exterior range, which may be a union of many bands. -/
structure Ranges (P Q : Finset ℕ) (Z B δ : ℝ) : Prop where
  first : ∀ p ∈ P, Nat.Prime p
  second : ∀ q ∈ Q, Nat.Prime q
  disjoint : Disjoint P Q
  mass_second : 2 ≤ mass Q
  center_pos : 0 < Z
  band_pos : 0 < B
  narrow : ∀ p ∈ P, B ≤ (p:ℝ) ∧ (p:ℝ) ≤ B * (2:ℝ) ^ (δ^10)

/-- The A.5 comparison in its sum-of-errors form and the consequence of
A.16 on aligned tests with harmonic weights. Neither estimate asserts a
gain, a contraction, or a bound on intermediate pairings. -/
structure LocalEstimates (cost : Cost) (P Q : Finset ℕ) (J : ℕ) (Z B δ z R C : ℝ) : Prop where
  raise {j : ℕ} {r k : ℝ} {a : ℕ → ℂ} :
    1 ≤ j → j < J → 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow (center Z B j) r a → cost j k a →
    ∃ c : ℕ → ℂ, InWindow (center Z B (j+1)) (r + 2 * δ^10) c ∧ cost (j+1) (2*k) c ∧
      |size c ^ 2 - size (U P a) ^ 2| +
      ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ +
      max 0 (size (U P c) ^ 2 - size (U P a) ^ 2) ≤ Real.exp (-z / 2)
  terminal {r k : ℝ} {a : ℕ → ℂ} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow (center Z B J) r a → cost J k a → size a ≤ 1 →
    ‖ip (fun n => (F P (mark Q) J n : ℂ)) a‖ ≤ C * Real.exp (-Real.sqrt R)

namespace LocalEstimates

variable {cost : Cost} {P Q : Finset ℕ} {J : ℕ} {Z B δ z R C : ℝ}
variable (H : LocalEstimates cost P Q J Z B δ z R C)
variable (hcost : CostRules cost P) (hrange : Ranges P Q Z B δ)
include H hcost hrange

/-- Concrete estimates give every hypothesis of the abstract walk. -/
theorem toEstimates :
    (model (tests cost Z B) P Q).Estimates J δ z R C := by
  have hξ : 0 ≤ δ ^ 10 := by positivity
  have hclosed := hcost.closed hrange.center_pos hrange.band_pos hξ hrange.first hrange.narrow
  refine {
    toRules := hclosed.rules hrange.first hrange.second hrange.disjoint
    raise := ?_
    low := ?_
    terminal := ?_ }
  · intro j r k a hj hj' hr hr' hk hk' ha
    obtain ⟨c,hc,hkc,e⟩ := H.raise hj hj' hr hr' hk hk' ha.1 ha.2
    have hb := Band.finite_U hrange.first hc.finite
    refine ⟨c, ⟨hc,hkc⟩, le_trans ?_ e⟩
    exact add_le_add_left (add_le_add_right (cross_diff_le a hb _) _) _
  · intro r k a _ hr _ _ ha
    exact low hrange.second hrange.mass_second
      (ha.1.supported64 (center_pos hrange.center_pos hrange.band_pos _) hr)
  · intro r k a hr hr' hk hk' ha hu
    have he := H.terminal hr hr' hk hk' ha.1 ha.2 hu
    have hre := le_trans (Complex.re_le_norm _) he
    rw [re_ip_real _ ha.1.finite] at hre
    exact hre

/-- The concrete §A.17 conclusion. The real pairing here has exactly
the level-one marked function appearing after selection of a band. -/
theorem initial (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : ℕ → ℂ} (hd : InWindow Z 2 d) (hk : cost 1 1 d) :
    pairing (fun n => L n * mark Q n * mark P n) d < δ / 2 := by
  have hu := size_le_four (hd.supported16 hrange.center_pos) (hcost.unit hk)
  have hc : InWindow (center Z B 1) 2 d := by
    rw [center_succ hrange.band_pos 0, pow_zero, mul_one]
    exact hd
  have hh : pairing (F P (mark Q) 1) d < δ / 2 :=
    (H.toEstimates hcost hrange).initial hJ hδ hz hR hC ⟨hc,hk⟩ hu
  have hF : F P (mark Q) 1 = fun n => L n * mark Q n * mark P n :=
    funext (F_one hrange.first)
  rwa [hF] at hh

/-- The same conclusion with the original complex pairing. -/
theorem initial_re (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : ℕ → ℂ} (hd : InWindow Z 2 d) (hk : cost 1 1 d) :
    (ip (fun n => ((L n * mark Q n * mark P n : ℝ) : ℂ)) d).re < δ / 2 := by
  rw [re_ip_real _ hd.finite]
  exact H.initial hcost hrange hJ hδ hz hR hC hd hk

end LocalEstimates
end Chowla.Levels.Harmonic
end
end
