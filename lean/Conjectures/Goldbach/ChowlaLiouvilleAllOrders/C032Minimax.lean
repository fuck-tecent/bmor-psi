import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C031Waves

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Minimax.Projection
/-! # Projection onto the hull of the original waves

The words themselves are indexed by the naturals. Compactness in the
product topology gives a closest word on any finite initial interval.
We use the normalized real pairing and squared energy from the row model.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chowla.Minimax
open Levels Entropy Entropy.Row

abbrev Block (N : ℕ) := Fin N → ℂ

def front (N : ℕ) (x : Word) : Block N := fun i => x i.val

variable {N : ℕ}

theorem compact_hull (W : Waves) : IsCompact W.hull := by
  have hc : IsCompact {x : Word | ∀ i, x i ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite (s := fun _ : ℕ => Metric.closedBall (0 : ℂ) 1)
      (fun _ => isCompact_closedBall _ _)
  refine hc.of_isClosed_subset isClosed_closedConvexHull ?_
  exact fun _ hx i => by simpa using Waves.hull_bound hx i

theorem pair_re (x y : Block N) :
    (pair x y).re = avg (uniformLaw _) (fun i => (x i * conj (y i)).re) := by
  simp only [pair, cav, avg, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem energy_nonneg (x : Block N) : 0 ≤ energy x :=
  avg_nonneg uniformLaw_nonneg fun _ => sq_nonneg _

theorem energy_bound (hN : 0 < N) {x : Block N} (hx : ∀ i, ‖x i‖ ≤ 1) : energy x ≤ 1 := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  exact avg_le uniformLaw_nonneg (sum_uniformLaw _) fun i =>
    (pow_le_pow_left₀ (norm_nonneg _) (hx i) 2).trans_eq (one_pow _)

theorem energy_comm (x y : Block N) : energy (x-y) = energy (y-x) := by
  unfold energy
  exact avg_congr fun _ => by rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]

theorem energy_smul (x : Block N) (a : ℝ) : energy (a • x) = a^2 * energy x := by
  simp only [energy, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_avg]

private theorem complex_step (x y : ℂ) (s : ℝ) :
    ‖x + s • y‖^2 = ‖x‖^2 + (2*s) * (x * conj y).re + s^2 * ‖y‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.real_smul, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem energy_step (x y : Block N) (s : ℝ) :
    energy (x + s • y) = energy x + (2*s) * (pair x y).re + s^2 * energy y := by
  simp only [energy, pair_re, Pi.add_apply, Pi.smul_apply, complex_step, avg_add, mul_avg]

private theorem variation {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ 2*s*a + s^2*b) : 0 ≤ a := by
  by_contra! ha
  let s := min 1 (-a / (b+1))
  have hs : 0 < s := lt_min zero_lt_one (div_pos (neg_pos.mpr ha) (by positivity))
  have he := (le_div_iff₀ (by positivity : 0 < b+1)).mp
    (show s ≤ -a / (b+1) from min_le_right _ _)
  have h' : 0 ≤ s * (2*a + s*b) := by linarith only [h s hs (min_le_left _ _)]
  linarith only [nonneg_of_mul_nonneg_right h' hs, he, hs, ha]

/-- Projection does not increase distance to any comparison in the hull. -/
theorem project (W : Waves) (x : Block N) :
    ∃ y ∈ W.hull, ∀ a ∈ W.hull,
      energy (front N y - front N a) ≤ energy (x - front N a) := by
  let f : Word → ℝ := fun y => energy (front N y - x)
  have hcont : Continuous f := by
    unfold f energy avg
    refine continuous_finsetSum _ fun i _ => ?_
    change Continuous (fun y : Word => uniformLaw (Fin N) i * ‖y i.val - x i‖ ^ 2)
    fun_prop
  obtain ⟨y,hy,hmin⟩ := (compact_hull W).exists_isMinOn ⟨_, W.hull_zero⟩ hcont.continuousOn
  refine ⟨y,hy,?_⟩
  intro a ha
  let v := front N y - x
  let d := front N a - front N y
  have hpair : 0 ≤ (pair v d).re := by
    refine variation (energy_nonneg d) fun s hs hs' => ?_
    have hc : (1-s) • y + s • a ∈ W.hull :=
      convex_closedConvexHull hy ha (sub_nonneg.mpr hs') hs.le (by ring)
    have he : f ((1-s) • y + s • a) = energy (v + s • d) := by
      unfold f
      apply congrArg energy
      funext i
      simp only [v, d, front, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hh : f y ≤ f ((1-s) • y + s • a) := hmin hc
    rw [he, energy_step] at hh
    change energy v ≤ _ at hh
    linarith only [hh]
  have he : front N a - x = v + (1 : ℝ) • d := by
    rw [one_smul, add_comm]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [energy_comm, energy_comm x, he, energy_step]
  change energy d ≤ _
  linarith only [hpair, energy_nonneg v]

end Chowla.Minimax
end
end

-- Chowla.Minimax.Separation
/-! # Sparse separation by projected updates

Every failed approximation supplies one new witness. After m updates,
comparison with any fixed global word gives a regret bound with initial
cost one. Taking m at least 4/τ² gives a uniform separating margin τ/2.
This produces an actual finite mixture in the original witness class.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chowla.Minimax
open Levels Entropy Entropy.Row

variable {N m : ℕ} {W : Waves} {C : Block N} {T : Set (Block N)} {τ : ℝ}

def blend (f : Fin m → Block N) : Block N :=
  fun n => cav (uniformLaw _) fun i => f i n

theorem blend_bound (hm : 0 < m) {f : Fin m → Block N}
    (hf : ∀ i n, ‖f i n‖ ≤ 1) (n : Fin N) : ‖blend f n‖ ≤ 1 := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact norm_cav_le uniformLaw_nonneg (sum_uniformLaw _) fun i => hf i n

theorem blend_pair (f : Fin m → Block N) (x : Block N) :
    (pair x (blend f)).re = (∑ i, (pair x (f i)).re) / m := by
  unfold blend
  rw [pair_cav_right x (uniformLaw _) f]
  simp only [cav, uniformLaw, Fintype.card_fin, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_sum]
  rw [div_eq_inv_mul]

private theorem update (C : Block N) {w : Block N} {c a : Word}
    (hw : energy w ≤ 1) (he : τ ≤ (pair (C-front N c) w).re) {s : ℝ} (hs : 0 < s) :
    energy (front N c + s • w - front N a) +
      2*s*(τ - (pair (C-front N a) w).re) ≤ energy (front N c - front N a) + s^2 := by
  rw [add_sub_right_comm, energy_step]
  have h := mul_le_mul_of_nonneg_left he hs.le
  simp only [pair_sub, Complex.sub_re] at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_left hw (sq_nonneg s)]

private theorem accumulate (hN : 0 < N)
    (hT : ∀ w ∈ T, ∀ n, ‖w n‖ ≤ 1)
    (hsep : ∀ c ∈ W.hull, ∃ w ∈ T, τ ≤ (pair (C-front N c) w).re)
    {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∃ (f : Fin m → Block N) (c : Word), (∀ i, f i ∈ T) ∧ c ∈ W.hull ∧
      ∀ a ∈ W.hull,
        energy (front N c - front N a) +
          2*s*(m*τ - ∑ i, (pair (C-front N a) (f i)).re) ≤ 1 + m*s^2 := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, 0, fun i => Fin.elim0 i, W.hull_zero, ?_⟩
    intro a ha
    have h : front N (0 : Word) = 0 := rfl
    rw [energy_comm, h, sub_zero]
    simpa using (energy_bound hN (x := front N a) fun i => Waves.hull_bound ha i.val)
  | succ m ih =>
    obtain ⟨f,c,hf,hc,hreg⟩ := ih
    obtain ⟨w,hw,he⟩ := hsep c hc
    obtain ⟨c',hc',hproj⟩ := project W (front N c + s • w)
    refine ⟨Fin.cons (α := fun _ => Block N) w f, c', ?_, hc', ?_⟩
    · intro i
      exact Fin.cases hw hf i
    intro a ha
    have h := update C (a := a) (energy_bound hN (hT w hw)) he hs
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.cast_succ]
    linarith only [hreg a ha, hproj a ha, h]

/-- A uniform mixture of m original witnesses, repeated witnesses allowed. -/
theorem separate (hN : 0 < N) (hτ : 0 < τ) (hm : 4 ≤ (m:ℝ) * τ^2)
    (hT : ∀ w ∈ T, ∀ n, ‖w n‖ ≤ 1)
    (hsep : ∀ c ∈ W.hull, ∃ w ∈ T, τ ≤ (pair (C-front N c) w).re) :
    ∃ f : Fin m → Block N, (∀ i, f i ∈ T) ∧
      ∀ a ∈ W.hull, τ/2 ≤ (pair (C-front N a) (blend f)).re := by
  have hm' : (0 : ℝ) < m := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hm)
    (sq_nonneg _)
  obtain ⟨f,c,hf,_,hr⟩ := accumulate hN hT hsep (show 0 < τ/2 by positivity) m
  refine ⟨f,hf,?_⟩
  intro a ha
  rw [blend_pair, le_div_iff₀ hm']
  apply le_of_mul_le_mul_left _ hτ
  linarith only [hr a ha, hm, energy_nonneg (front N c - front N a)]

end Chowla.Minimax
end
end

-- Chowla.Minimax.Witness
/-! # A witness for a failed hull approximation

The local rows and the restrictions of any global competitor are in the
same hull. Thus half their difference is again a cost-one mixture. Testing
this mixture against itself uses precisely the threshold η²/4, without
an approximation to the closed hull.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N : ℕ} {P : Finset ℕ} {W : Waves} {w : P → ℝ}
  {v : ∀ _ : P, Block N} {T : Set (Block N)} {η τ : ℝ}

def mixture (w : P → ℝ) (v : ∀ _ : P, Block N) : Block N :=
  fun n => cav w (fun p => v p n)

/-- The required special case of detection for arbitrary bounded input words. -/
def Witness (W : Waves) (P : Finset ℕ) (N : ℕ) (w : P → ℝ)
    (T : Set (Block N)) (η τ : ℝ) : Prop :=
  ∀ v : ∀ _ : P, Block N, LocalRows W P N 1 v → ∀ B : Block N, (∀ i, ‖B i‖ ≤ 1) →
    η^2 / 4 ≤ ‖pair B (mixture w v)‖ → ∃ f ∈ T, τ ≤ ‖pair B f‖

def rotations (T : Set (Block N)) : Set (Block N) :=
  {g | ∃ f ∈ T, ∃ z : ℂ, ‖z‖ = 1 ∧ g = z • f}

theorem rotations_bound (hT : ∀ f ∈ T, ∀ i, ‖f i‖ ≤ 1) :
    ∀ f ∈ rotations T, ∀ i, ‖f i‖ ≤ 1 := by
  rintro _ ⟨f,hf,z,hz,rfl⟩ i
  rw [Pi.smul_apply, norm_smul, hz, one_mul]
  exact hT f hf i

theorem pair_smul_left (x y : Block N) (r : ℝ) :
    pair (r • x) y = (r : ℂ) * pair x y := by
  simp only [pair, Pi.smul_apply, Complex.real_smul, mul_assoc, mul_cav]

theorem pair_smul_right (x y : Block N) (z : ℂ) :
    pair x (z • y) = pair x y * conj z := by
  unfold pair
  rw [← cav_mul]
  exact cav_congr fun i => by rw [Pi.smul_apply, smul_eq_mul, map_mul]; ring

private theorem rotate {x f : Block N} (hf : f ∈ T) (hτ : 0 < τ)
    (h : τ ≤ ‖pair ((1/2:ℝ) • x) f‖) :
    ∃ g ∈ rotations T, τ ≤ (pair x g).re := by
  rw [pair_smul_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
  let z := pair x f
  have hz : 0 < ‖z‖ := by unfold z; linarith
  let c := z / (‖z‖ : ℂ)
  have hc : ‖c‖ = 1 := by
    unfold c
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz, div_self hz.ne']
  refine ⟨c • f, ⟨f,hf,c,hc,rfl⟩, ?_⟩
  rw [pair_smul_right]
  have he : z * conj c = (‖z‖ : ℂ) := by
    unfold c
    rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj', sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hz.ne')]
  change τ ≤ (z * conj c).re
  rw [he, Complex.ofReal_re]
  change τ ≤ 1/2 * ‖z‖ at h
  linarith

theorem unit_rows (hp : ∀ p ∈ P, 0 < p) (hv : LocalRows W P N 1 v) (p : P) (i : Fin N) :
    ‖v p i‖ ≤ 1 := by
  obtain ⟨a,ha,he⟩ := hv p ⟨i.val % p.val, Nat.mod_lt _ (hp p p.property)⟩
  rw [he i rfl]
  exact ha.bound zero_le_one _

theorem unit_mixture (hp : ∀ p ∈ P, 0 < p) (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hv : LocalRows W P N 1 v) (i : Fin N) : ‖mixture w v i‖ ≤ 1 :=
  norm_cav_le hw hw1 fun p => unit_rows hp hv p i

def differences (v : ∀ _ : P, Block N) (a : Word) : ∀ _ : P, Block N :=
  fun p => (1/2:ℝ) • (v p - front N a)

theorem differences_local (hr : Relative W) (hp : ∀ p ∈ P, 0 < p)
    (hv : LocalRows W P N 1 v) {a : Word} (ha : a ∈ W.hull) :
    LocalRows W P N 1 (differences v a) := by
  intro p b
  obtain ⟨c,⟨x,hx,rfl⟩,he⟩ := hv p b
  have hb : read b.val a ∈ W.hull :=
    Waves.hull_map (read b.val) (continuous_pi fun n => continuous_apply (b.val + n))
      (by intros; rfl) (fun _ => hr.read_mem _) ha
  let y := dilate p.val (read b.val a)
  have hy : y ∈ W.hull := Waves.hull_dilate hb (hp p p.property)
  let z := (1/2:ℝ) • x + (1/2:ℝ) • (-y)
  have hz : z ∈ W.hull :=
    convex_closedConvexHull hx (Waves.hull_neg hy) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨z, ⟨z,hz,(one_smul ℝ _).symm⟩, ?_⟩
  intro n hn
  have hny : y (n.val / p.val) = a n.val := by
    unfold y dilate Raise.read
    rw [← hn, Nat.mod_add_div]
  simp only [differences, z, front, Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
    he n hn, one_smul, hny, smul_add, smul_neg, sub_eq_add_neg]

theorem mixture_differences (hw1 : ∑ p, w p = 1) (v : ∀ _ : P, Block N) (a : Word) :
    mixture w (differences v a) = (1/2:ℝ) • (mixture w v - front N a) := by
  funext n
  simp only [mixture, differences, Pi.smul_apply, Pi.sub_apply, Complex.real_smul,
    mul_cav, cav_sub, cav_const hw1]

theorem Witness.residual (h : Witness W P N w T η τ)
    (hr : Relative W) (hp : ∀ p ∈ P, 0 < p) (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hτ : 0 < τ) (hv : LocalRows W P N 1 v) {a : Word} (ha : a ∈ W.hull)
    (he : η^2 < energy (front N a - mixture w v)) :
    ∃ g ∈ rotations T, τ ≤ (pair (mixture w v - front N a) g).re := by
  have hu := differences_local hr hp hv ha
  let B := mixture w (differences v a)
  have hB : ∀ i, ‖B i‖ ≤ 1 := unit_mixture hp hw hw1 hu
  have he' : η^2 / 4 ≤ ‖pair B B‖ := by
    rw [pair_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (energy_nonneg _)]
    unfold B
    rw [mixture_differences hw1, energy_smul, energy_comm]
    linarith only [he]
  obtain ⟨f,hf,hf'⟩ := h _ hu B hB he'
  unfold B at hf'
  rw [mixture_differences hw1] at hf'
  exact rotate hf hτ hf'

end Chowla.Minimax
end
end

-- Chowla.Minimax.Residues
/-! # Exact disintegration into prime lines

The lengths here are those of the actual lines in the half-open interval.
This avoids an endpoint error when the prime does not divide the length.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate BigOperators
namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N p : ℕ} {P : Finset ℕ}

def pad (x : Block N) : Word := fun n => if hn : n < N then x ⟨n,hn⟩ else 0

@[simp] theorem pad_apply (x : Block N) (i : Fin N) : pad x i.val = x i := by
  simp [pad]

def length (N : ℕ) (b : Fin p) : ℕ := (N + (p-b.val-1)) / p

lemma lt_length {b : Fin p} {i : ℕ} : i < length N b ↔ b.val + p * i < N := by
  have hp : 0 < p := Nat.zero_lt_of_lt b.isLt
  rw [length, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hp, Nat.succ_mul, mul_comm i]
  omega

lemma length_pos (h : p ≤ N) (b : Fin p) : 0 < length N b := by
  rw [lt_length, mul_zero, add_zero]
  exact b.isLt.trans_le h

def mass (N : ℕ) (b : Fin p) : ℝ := length N b / (N:ℝ)

theorem mass_nonneg (N : ℕ) (b : Fin p) : 0 ≤ mass N b := by
  unfold mass
  positivity

theorem mass_le (hp : p ≤ N) (b : Fin p) : mass N b ≤ 2 / (p:ℝ) := by
  have hp' : 0 < p := Nat.zero_lt_of_lt b.isLt
  have hN : 0 < N := hp'.trans_le hp
  rw [mass, div_le_div_iff₀ (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hp')]
  have h : length N b * p ≤ 2 * N :=
    (Nat.div_mul_le_self _ _).trans (by omega)
  exact_mod_cast h

theorem sum_residues (hp : 0 < p) (N : ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ range N, F n = ∑ b : Fin p, ∑ i ∈ range (length N b), F (b.val+p*i) := by
  let r (u : (_b : Fin p) × ℕ) := u.1.val + p*u.2
  rw [← sum_sigma univ (fun b : Fin p => range (length N b)) (fun u => F (r u))]
  refine sum_nbij' (fun n => ⟨⟨n % p,Nat.mod_lt n hp⟩,n/p⟩) r ?_ ?_ ?_ ?_ ?_
  · intro n hn
    refine mem_sigma.mpr ⟨mem_univ _,mem_range.mpr (lt_length.mpr ?_)⟩
    change n % p + p*(n/p) < N
    rwa [Nat.mod_add_div, ← mem_range]
  · rintro ⟨b,i⟩ h
    exact mem_range.mpr (lt_length.mp (mem_range.mp (mem_sigma.mp h).2))
  · intro n _
    exact Nat.mod_add_div _ _
  · rintro ⟨b,i⟩ _
    have h₁ : (b.val+p*i) % p = b.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    have h₂ : (b.val+p*i)/p = i := by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt b.isLt, zero_add]
    exact Sigma.ext (Fin.ext h₁) (heq_of_eq h₂)
  · intro n _
    change F n = F (n % p + p*(n/p))
    rw [Nat.mod_add_div]

theorem sum_mass (hp : 0 < p) (hN : 0 < N) : ∑ b : Fin p, mass N b = 1 := by
  have he := sum_residues hp N (fun _ => (1:ℝ))
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at he
  simp only [mass, ← sum_div, ← he, div_self (show (N : ℝ) ≠ 0 by positivity)]

/-- Real pairing with a global test, in the local probability normalization. -/
def line (b : Fin p) (x : Word) (g : Block N) : ℝ :=
  𝔼 i ∈ range (length N b), (x i * conj (pad g (b.val+p*i))).re

theorem line_le_one (h : p ≤ N) (b : Fin p) {x : Word} {g : Block N}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) : line b x g ≤ 1 := by
  refine expect_le (nonempty_range_iff.mpr (length_pos h b).ne') fun i hi => ?_
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, pad, dite_eq_left (lt_length.mp (mem_range.mp hi))]
  exact (mul_le_mul (hx i) (hg _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem pair_lines (hp : 0 < p) (v g : Block N) (x : Fin p → Word)
    (hx : ∀ b : Fin p, ∀ i : Fin N, i.val % p = b.val → v i = x b (i.val / p)) :
    (pair v g).re = ∑ b : Fin p, mass N b * line b (x b) g := by
  let F := fun n => (pad v n * conj (pad g n)).re
  have he : (pair v g).re = (∑ n ∈ range N, F n) / N := by
    rw [pair_re, ← Fin.sum_univ_eq_sum_range F N]
    simp only [avg, uniformLaw, Fintype.card_fin, F, pad_apply, inv_mul_eq_div, ← sum_div]
  rw [he, sum_residues hp, sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [mass, line, div_mul_eq_mul_div, ← card_mul_expect, card_range]
  congr 2
  refine expect_congr rfl fun i hi => ?_
  have hi' : b.val + p*i < N := lt_length.mp (mem_range.mp hi)
  have hx' := hx b ⟨_,hi'⟩ (by
    change (b.val+p*i) % p = b.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt])
  change v ⟨_,hi'⟩ = x b ((b.val+p*i)/p) at hx'
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt b.isLt, zero_add] at hx'
  unfold F
  rw [pad, dite_eq_left hi', hx']

theorem mixture_re (w : P → ℝ) (v : ∀ _ : P, Block N) (g : Block N) :
    (pair (mixture w v) g).re = ∑ p, w p * (pair (v p) g).re := by
  unfold mixture
  rw [pair_cav_left w v g]
  simp only [cav, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

end Chowla.Minimax
end
end

-- Chowla.Minimax.Support
/-! # Passing a comparison from atoms to closed mixtures -/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate BigOperators

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N p : ℕ} {W : Waves} {g : Block N} {A : ℝ}

/-- The maximum exists even when the supremum over individual waves is not attained. -/
theorem support (W : Waves) (g : Block N) :
    ∃ a ∈ W.hull, 0 ≤ (pair (front N a) g).re ∧
      ∀ x ∈ W.atoms, (pair (front N x) g).re ≤ (pair (front N a) g).re := by
  let F : Word → ℝ := fun a => (pair (front N a) g).re
  have hc : Continuous F := by
    simp only [F, pair_re, avg, front]
    refine continuous_finsetSum _ fun i _ => ?_
    change Continuous (fun a : Word => uniformLaw (Fin N) i * (a i.val * conj (g i)).re)
    fun_prop
  obtain ⟨a,ha,hmax⟩ := (compact_hull W).exists_isMaxOn ⟨_,W.hull_zero⟩ hc.continuousOn
  refine ⟨a,ha,?_,fun _ hx => hmax (Waves.mem_hull hx)⟩
  have he : F 0 = 0 := by simp [F, pair, front, cav]
  exact he.symm.trans_le (hmax W.hull_zero)

theorem line_continuous (b : Fin p) (g : Block N) : Continuous fun x => line b x g := by
  simp only [line, expect_eq_sum_div_card]
  refine Continuous.div_const (continuous_finsetSum _ fun i _ => ?_) _
  exact Complex.continuous_re.comp ((continuous_apply i).mul continuous_const)

theorem line_linear (b : Fin p) (g : Block N) (x y : Word) (s t : ℝ) :
    line b (s • x + t • y) g = s * line b x g + t * line b y g := by
  unfold line
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  refine expect_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, add_mul, mul_assoc,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem line_hull {b : Fin p} (h : ∀ x ∈ W.atoms, line b x g ≤ A)
    {x : Word} (hx : x ∈ W.hull) : line b x g ≤ A := by
  let C := {x : Word | line b x g ≤ A}
  have hc : IsClosed C := isClosed_le (line_continuous b g) continuous_const
  have hv : Convex ℝ C := by
    intro x hx y hy s t hs ht hst
    change line b x g ≤ A at hx
    change line b y g ≤ A at hy
    change line b (s • x + t • y) g ≤ A
    rw [line_linear]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)).trans_eq
      (by rw [← add_mul, hst, one_mul])
  exact closedConvexHull_min (show W.atoms ⊆ C from fun _ => h _) hv hc hx

/-- The local comparison with any global upper bound on the atomic pairings. -/
def Compare (W : Waves) (b : Fin p) (g : Block N) (ε : ℝ) : Prop :=
  ∀ A : ℝ, (∀ x ∈ W.atoms, (pair (front N x) g).re ≤ A) →
    ∀ x ∈ W.atoms, line b x g ≤ A + ε

theorem Compare.mono {b : Fin p} {ε ε' : ℝ} (h : Compare W b g ε) (he : ε ≤ ε') :
    Compare W b g ε' :=
  fun A hA x hx => (h A hA x hx).trans (add_le_add_right he _)

/-- Local control for a fixed prime, including every exceptional residue in full. -/
theorem pair_prime (hp : 0 < p) (hpN : p ≤ N) {v : Block N} {ε : ℝ}
    (hv : ∀ b : Fin p, ∃ x : Word, W.Scaled 1 x ∧
      ∀ i : Fin N, i.val % p = b.val → v i = x (i.val / p))
    (hg : ∀ i, ‖g i‖ ≤ 1) (hA : ∀ x ∈ W.atoms, (pair (front N x) g).re ≤ A)
    (hε : 0 ≤ A + ε) (E : Finset (Fin p))
    (he : ∀ b, b ∉ E → Compare W b g ε) :
    (pair v g).re ≤ A + ε + ∑ b ∈ E, mass N b := by
  choose x hx hxr using hv
  have hx' (b : Fin p) : x b ∈ W.hull := by
    obtain ⟨a,ha,he⟩ := hx b
    rwa [he,one_smul]
  rw [pair_lines hp v g x hxr]
  calc
    _ ≤ ∑ b : Fin p, (mass N b * (A + ε) + if b ∈ E then mass N b else 0) := by
      refine sum_le_sum fun b _ => ?_
      have hm := mass_nonneg N b
      by_cases hb : b ∈ E
      · rw [ite_eq_left hb]
        have hh := line_le_one hpN b (Waves.hull_bound (hx' b)) hg
        exact (mul_le_of_le_one_right hm hh).trans (le_add_of_nonneg_left (mul_nonneg hm hε))
      · rw [ite_eq_right hb, add_zero]
        exact mul_le_mul_of_nonneg_left (line_hull (he b hb A hA) (hx' b)) hm
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, sum_mass hp (hp.trans_le hpN), one_mul,
        sum_ite_mem, univ_inter]

end Chowla.Minimax
end
end

-- Chowla.Minimax.Exceptions
/-! # Exception accounting for prime line comparisons

The denominator M counts all available primes, including those with
weight zero. Uniform residue probabilities are converted to actual
line lengths with a factor at most two. Taking a union over finitely
many manifolds costs the sum of the individual exceptional fractions.
-/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N M : ℕ} {P Q : Finset ℕ} {w : P → ℝ} {D : ℝ}

abbrev Exceptions (P : Finset ℕ) := ∀ p : P, Finset (Fin p.val)

/-- Uniform primes and, conditionally on a prime, uniform residues. -/
def fraction (M : ℕ) (E : Exceptions P) : ℝ :=
  (∑ p : P, (E p).card / (p.val:ℝ)) / M

def trim (h : P ⊆ Q) (E : Exceptions Q) : Exceptions P :=
  fun p => E ⟨p.val,h p.property⟩

theorem fraction_trim (M : ℕ) (h : P ⊆ Q) (E : Exceptions Q) :
    fraction M (trim h E) ≤ fraction M E := by
  let e : P → Q := fun p => ⟨p.val,h p.property⟩
  have hi : Function.Injective e := fun _ _ he => Subtype.ext (congrArg (fun p : Q => p.val) he)
  let F := fun p : Q => ((E p).card:ℝ) / p.val
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change ∑ p : P, F (e p) ≤ ∑ p : Q, F p
  rw [← sum_image hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => by unfold F; positivity

def union {ι : Type*} [Fintype ι] (E : ι → Exceptions P) : Exceptions P :=
  fun p => univ.biUnion fun i => E i p

theorem fraction_union {ι : Type*} [Fintype ι] (M : ℕ) (E : ι → Exceptions P) :
    fraction M (union E) ≤ ∑ i, fraction M (E i) := by
  unfold fraction
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (Nat.cast_nonneg _)

/-- Weighted probability of an exceptional pair under the actual line lengths. -/
def charge (N : ℕ) (w : P → ℝ) (E : Exceptions P) : ℝ :=
  ∑ p : P, w p * ∑ b ∈ E p, mass N b

theorem charge_le (hM : 0 < M) (hpN : ∀ p ∈ P, p ≤ N)
    (hw : ∀ p, 0 ≤ w p) (hcap : ∀ p, (M:ℝ) * w p ≤ D) (E : Exceptions P) :
    charge N w E ≤ 2 * D * fraction M E := by
  have hM' : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  rw [charge, fraction, ← mul_div_assoc, mul_sum, sum_div]
  refine sum_le_sum fun p _ => ?_
  have hmass : ∑ b ∈ E p, mass N b ≤ (E p).card * (2 / (p.val:ℝ)) := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := E p) (fun b _ => mass_le (hpN _ p.property) b))
  have hwp : w p ≤ D / M := (le_div_iff₀ hM').mpr ((mul_comm _ _).trans_le (hcap p))
  exact (mul_le_mul hwp hmass (sum_nonneg fun _ _ => mass_nonneg _ _)
    ((hw p).trans hwp)).trans_eq (by ring)

variable {W : Waves} {v : ∀ _ : P, Block N} {g : Block N} {ε : ℝ}

theorem comparison (hp : ∀ p ∈ P, 0 < p) (hpN : ∀ p ∈ P, p ≤ N)
    (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hv : LocalRows W P N 1 v) (hg : ∀ i, ‖g i‖ ≤ 1)
    (hε : 0 ≤ ε) (E : Exceptions P)
    (he : ∀ p : P, ∀ b, b ∉ E p → Compare W b g ε) :
    ∃ a ∈ W.hull, (pair (mixture w v - front N a) g).re ≤ ε + charge N w E := by
  obtain ⟨a,ha,hA,hmax⟩ := support W g
  let A := (pair (front N a) g).re
  refine ⟨a,ha,?_⟩
  have hh : (pair (mixture w v) g).re ≤ A + ε + charge N w E := by
    rw [mixture_re, charge]
    calc
      _ ≤ ∑ p : P, w p * (A + ε + ∑ b ∈ E p, mass N b) := by
        refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw p)
        exact pair_prime (hp _ p.property) (hpN _ p.property)
          (hv p) hg hmax (add_nonneg hA hε) (E p) (he p)
      _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul]
  rw [pair_sub, Complex.sub_re]
  change (pair (mixture w v) g).re - A ≤ _
  linarith only [hh]

end Chowla.Minimax
end
end

-- Chowla.Minimax.Lift
/-! # From simultaneous local lift comparisons to a global word

The witness input concerns one arbitrary bounded word. The lift input
concerns a single uniform mixture of a specified number of rotated
witnesses, tested against the original atomic family. In particular, the
exceptional sets may depend on the mixture, but not on the local waves.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N m : ℕ} {P Q : Finset ℕ} {W : Waves} {w : P → ℝ}
  {v : ∀ _ : P, Block N} {T : Set (Block N)} {η τ ε δ D : ℝ}

/-- Only the pairing inequality is needed for each original manifold. -/
def AtomicLift (W : Waves) (atoms : Set Word) (Q : Finset ℕ) (N : ℕ)
    (T : Set (Block N)) (m : ℕ) (ε δ : ℝ) : Prop :=
  ∀ f : Fin m → Block N, (∀ i, f i ∈ rotations T) →
    ∃ E : Exceptions Q, fraction Q.card E ≤ δ ∧
    ∀ p : Q, ∀ b, b ∉ E p → ∀ A : ℝ,
      (∀ x ∈ W.atoms, (pair (front N x) (blend f)).re ≤ A) →
        ∀ x ∈ atoms, line b x (blend f) ≤ A + ε

/-- The joint pairing hypothesis on all the original manifolds. -/
def LiftPairing (W : Waves) (Q : Finset ℕ) (N : ℕ) (T : Set (Block N))
    (m : ℕ) (ε δ : ℝ) : Prop :=
  ∀ f : Fin m → Block N, (∀ i, f i ∈ rotations T) →
    ∃ E : Exceptions Q, fraction Q.card E ≤ δ ∧
      ∀ p : Q, ∀ b, b ∉ E p → Compare W b (blend f) ε

theorem lift_union {ι : Type*} [Fintype ι] (atoms : ι → Set Word)
    (hcover : ∀ x ∈ W.atoms, ∃ i, x ∈ atoms i) {δ : ι → ℝ}
    (h : ∀ i, AtomicLift W (atoms i) Q N T m ε (δ i)) :
    LiftPairing W Q N T m ε (∑ i, δ i) := by
  intro f hf
  choose E hE he using fun i => h i f hf
  refine ⟨union E, (fraction_union _ E).trans (sum_le_sum fun i _ => hE i), ?_⟩
  intro p b hb A hA x hx
  obtain ⟨i,hi⟩ := hcover x hx
  exact he i p b (fun hh => hb (mem_biUnion.mpr ⟨i,mem_univ i,hh⟩)) A hA x hi

/-- Explicit support size for the geometric lift. -/
def sparseSize (τ : ℝ) : ℕ := ⌈4 / τ^2⌉₊

theorem sparseSize_lower (hτ : 0 < τ) : 4 ≤ (sparseSize τ : ℝ) * τ^2 :=
  (div_le_iff₀ (by positivity : 0 < τ^2)).mp (Nat.le_ceil _)

theorem sparseSize_upper (hτ : 0 < τ) (hτ' : τ ≤ 1) : (sparseSize τ : ℝ) ≤ 5 / τ^2 := by
  have h : τ^2 ≤ 1 := (pow_le_pow_left₀ hτ.le hτ' 2).trans_eq (one_pow _)
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 / τ^2)).le.trans ?_
  rw [le_div_iff₀ (by positivity : 0 < τ^2), add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith only [h]

/-- Unit-cost conclusion for arbitrary prime weights dominated by D times
the uniform weight on Q. The support P can be strictly smaller than Q. -/
theorem weighted (hN : 0 < N) (hQ : Q.Nonempty) (hsub : P ⊆ Q)
    (hp : ∀ p ∈ P, 0 < p) (hpN : ∀ p ∈ P, p ≤ N)
    (hr : Relative W) (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hcap : ∀ p, (Q.card:ℝ) * w p ≤ D) (hD : 0 ≤ D)
    (hτ : 0 < τ) (hm : 4 ≤ (m:ℝ) * τ^2) (hε : 0 ≤ ε)
    (hsmall : ε + 2*D*δ < τ/2) (hT : ∀ x ∈ T, ∀ i, ‖x i‖ ≤ 1)
    (hwit : Witness W P N w T η τ) (hlift : LiftPairing W Q N T m ε δ)
    (hv : LocalRows W P N 1 v) :
    ∃ a ∈ W.hull, energy (front N a - mixture w v) ≤ η^2 := by
  by_contra! h
  obtain ⟨f,hf,hsep⟩ := separate (C := mixture w v) (W := W)
    hN hτ hm (rotations_bound hT) (fun a ha =>
      hwit.residual hr hp hw hw1 hτ hv ha (h a ha))
  have hm' : (0:ℝ) < m := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hm)
    (sq_nonneg _)
  have hg := blend_bound (Nat.cast_pos.mp hm') (f := f)
    (fun i => rotations_bound hT _ (hf i))
  obtain ⟨E,hE,he⟩ := hlift f hf
  obtain ⟨a,ha,hpair⟩ := comparison hp hpN hw hw1 hv hg hε (trim hsub E)
    (fun p => he ⟨p.val,hsub p.property⟩)
  have hcharge := (charge_le (card_pos.mpr hQ) hpN hw hcap (trim hsub E)).trans
    (mul_le_mul_of_nonneg_left ((fraction_trim Q.card hsub E).trans hE) (by positivity))
  exact (not_lt_of_ge ((hsep a ha).trans (hpair.trans (add_le_add_right hcharge ε)))) hsmall

end Chowla.Minimax
end
end

-- Chowla.Minimax.Approximation
/-! # Cost-preserving prime approximation

We use the full band Q for the exceptional fractions and the actual
support P for the block and the reciprocal probability law.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N m : ℕ} {P Q : Finset ℕ} {W : Waves} {w : P → ℝ}
  {v : ∀ _ : P, Block N} {T : Set (Block N)} {η τ ε δ D K : ℝ}

theorem mixture_smul (w : P → ℝ) (v : ∀ _ : P, Block N) (t : ℝ) :
    mixture w (fun p => t • v p) = t • mixture w v := by
  funext n
  simp only [mixture, Pi.smul_apply, Complex.real_smul, mul_cav]

theorem lower_cost (hK : 0 < K) (hv : LocalRows W P N K v) :
    LocalRows W P N 1 (fun p => K⁻¹ • v p) := by
  intro p b
  obtain ⟨x,hx,h⟩ := hv p b
  have hc := hx.scale K⁻¹
  rw [inv_mul_cancel₀ hK.ne'] at hc
  exact ⟨_,hc,fun i hi => by simp only [Pi.smul_apply,h i hi]⟩

/-- General scaling step for the unscaled conclusion of the comparison theorem. -/
theorem scale (hK : 0 < K) (hv : LocalRows W P N K v)
    (h : ∀ y : ∀ _ : P, Block N, LocalRows W P N 1 y →
      ∃ a ∈ W.hull, energy (front N a - mixture w y) ≤ η^2) :
    ∃ c : Word, W.Scaled K c ∧ energy (front N c - mixture w v) ≤ (K*η)^2 := by
  obtain ⟨a,ha,he⟩ := h _ (lower_cost hK hv)
  refine ⟨K • a, ⟨a,ha,rfl⟩, ?_⟩
  rw [mixture_smul] at he
  have hh := mul_le_mul_of_nonneg_left he (sq_nonneg K)
  rw [← energy_smul, smul_sub, smul_inv_smul₀ hK.ne', ← mul_pow] at hh
  exact hh

def reciprocal (P : Finset ℕ) (p : P) : ℝ := Band.weight P p.val

theorem reciprocal_sum (hprime : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) :
    ∑ p, reciprocal P p = 1 :=
  (sum_coe_sort P (Band.weight P)).trans (Band.sum_weight hprime hP)

/-- Part D in the exact normalization required by a single raising step. -/
theorem approximation (hP : P.Nonempty) (hsub : P ⊆ Q)
    (hprime : ∀ p ∈ P, Nat.Prime p) (hpN : ∀ p ∈ P, p ≤ N)
    (hr : Relative W) (hcap : ∀ p, (Q.card:ℝ) * reciprocal P p ≤ D) (hD : 0 ≤ D)
    (hτ : 0 < τ) (hm : 4 ≤ (m:ℝ) * τ^2) (hε : 0 ≤ ε)
    (hsmall : ε + 2*D*δ < τ/2) (hT : ∀ x ∈ T, ∀ i, ‖x i‖ ≤ 1)
    (hwit : Witness W P N (reciprocal P) T η τ) (hlift : LiftPairing W Q N T m ε δ) :
    Approximation W P N η := by
  intro K hK v hv
  obtain ⟨p,hp⟩ := hP
  have hN := (hprime _ hp).pos.trans_le (hpN _ hp)
  exact scale (w := reciprocal P) hK hv (fun _ hy =>
    weighted hN ⟨p,hsub hp⟩ hsub (fun q hq => (hprime q hq).pos) hpN hr
      (fun p => Band.weight_nonneg _ _) (reciprocal_sum hprime ⟨p,hp⟩) hcap hD
      hτ hm hε hsmall hT hwit hlift hy)

/-- The tolerances used in the manuscript, with no implicit constants. -/
theorem calibrated (hP : P.Nonempty) (hsub : P ⊆ Q)
    (hprime : ∀ p ∈ P, Nat.Prime p) (hpN : ∀ p ∈ P, p ≤ N)
    (hr : Relative W) (hcap : ∀ p, (Q.card:ℝ) * reciprocal P p ≤ D) (hD : 0 < D)
    (hτ : 0 < τ) (hT : ∀ x ∈ T, ∀ i, ‖x i‖ ≤ 1)
    (hwit : Witness W P N (reciprocal P) T η τ)
    (hlift : LiftPairing W Q N T (sparseSize τ) (τ/20) (τ/(40*D))) :
    Approximation W P N η := by
  refine approximation hP hsub hprime hpN hr hcap hD.le hτ (sparseSize_lower hτ)
    (by positivity) ?_ hT hwit hlift
  rw [← mul_div_assoc]
  have he : 2 * D * τ / (40 * D) = τ / 20 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    ring
  rw [he]
  linarith only [hτ]

end Chowla.Minimax
end
end

-- Chowla.LocalLift.Problem
/-! # The local lift comparison problem

The objects carrying exceptional sets specify global lifts and every
local fiber before the residue or local test is revealed. Restricting
to a particular family of admissible observables is part of the object.
-/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.LocalLift
open Minimax (length Exceptions fraction)

universe u

structure Problem where
  X : Type u
  allowed : (ℕ → X → ℂ) → Prop
  globalLifts : Set (ℕ → X)
  localLifts : ∀ p : ℕ, Fin p → Set (ℕ → X)

def overall {X : Type*} (N : ℕ) (F : ℕ → X → ℂ) (g : ℕ → X) : ℝ :=
  𝔼 n ∈ range N, (F n (g n)).re

def along {X : Type*} (N : ℕ) {p : ℕ} (b : Fin p) (F : ℕ → X → ℂ) (h : ℕ → X) : ℝ :=
  𝔼 i ∈ range (length N b), (F (b.val + p*i) (h i)).re

namespace Problem

/-- Comparison with every global upper bound, equivalently the supremum
bound when the global family is nonempty and bounded. -/
def Good (D : Problem) (N : ℕ) {p : ℕ} (b : Fin p) (ε : ℝ) : Prop :=
  ∀ F, D.allowed F → ∀ h ∈ D.localLifts p b, ∀ A : ℝ,
    (∀ g ∈ D.globalLifts, (𝔼 n ∈ range N, (F n (g n)).re) ≤ A) →
      (𝔼 i ∈ range (length N b), (F (b.val+p*i) (h i)).re) ≤ A + ε

/-- One exceptional set of pairs works simultaneously for all test
families and all local lifts. -/
def Holds (D : Problem) (Q : Finset ℕ) (N : ℕ) (ε δ : ℝ) : Prop :=
  ∃ E : Exceptions Q, fraction Q.card E ≤ δ ∧
    ∀ p : Q, ∀ b, b ∉ E p → D.Good N b ε

variable {Q : Finset ℕ} {N p : ℕ} {b : Fin p} {D : Problem} {ε ε' δ δ' : ℝ}

lemma Good.mono (h : D.Good N b ε) (he : ε ≤ ε') : D.Good N b ε' :=
  fun F hF g hg A hA => (h F hF g hg A hA).trans (add_le_add le_rfl he)

lemma Holds.mono (h : D.Holds Q N ε δ) (he : ε ≤ ε') (hd : δ ≤ δ') :
    D.Holds Q N ε' δ' := by
  obtain ⟨E,hE,h⟩ := h
  exact ⟨E,hE.trans hd,fun p b hb => (h p b hb).mono he⟩

end Problem
end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Induction
/-! # Descent in the kernel dimension

At one node there is a single list of children, independent of the prime,
residue, test and local lift. A child may be chosen after seeing all four.
The size of the list is fixed before choosing the next inverse tolerance.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift
open Minimax (Exceptions fraction)

universe u
namespace Problem
variable {D D' : Problem.{u}} {N p : ℕ} {b : Fin p} {Q : Finset ℕ}
  {F : ℕ → D.X → ℂ} {h : ℕ → D.X} {η ε δ gap loss : ℝ}
  {M : ℕ} {A : Problem.{u} → Prop}

/-- A comparison of one local mean with another. Every global upper
bound for the input is also an upper bound for the child test. -/
def Transfer (D D' : Problem.{u}) (N : ℕ) {p : ℕ} (b : Fin p)
    (F : ℕ → D.X → ℂ) (h : ℕ → D.X) (η : ℝ) : Prop :=
  ∃ F', D'.allowed F' ∧ ∃ h' ∈ D'.localLifts p b,
    along N b F h ≤ along N b F' h' + η ∧
    ∀ a : ℝ, (∀ g ∈ D.globalLifts, overall N F g ≤ a) →
      ∀ g' ∈ D'.globalLifts, overall N F' g' ≤ a

lemma Transfer.le (htr : D.Transfer D' N b F h η) (hc : D'.Good N b ε)
    {a : ℝ} (ha : ∀ g ∈ D.globalLifts, overall N F g ≤ a) :
    along N b F h ≤ a + (ε + η) := by
  obtain ⟨F',hF',h',hh',hl,hg⟩ := htr
  exact hl.trans ((add_le_add (hc F' hF' h' hh' a (hg a ha)) le_rfl).trans_eq (add_assoc ..))

/-- A single descent. The first exceptional set pays for recurrence at
this node. The list is quantified before any local data. -/
def Step (D : Problem.{u}) (Q : Finset ℕ) (N : ℕ) (gap loss : ℝ)
    (M : ℕ) (A : Problem.{u} → Prop) : Prop :=
  ∃ E : Exceptions Q, fraction Q.card E ≤ loss ∧
    ∃ S : Finset Problem.{u}, S.card ≤ M ∧ (∀ D' ∈ S, A D') ∧
      ∀ p : Q, ∀ b, b ∉ E p → ∀ F, D.allowed F → ∀ h ∈ D.localLifts p b,
        ∃ D' ∈ S, D.Transfer D' N b F h gap

lemma fraction_add (E E' : Exceptions Q) :
    fraction Q.card (fun p => E p ∪ E' p) ≤ fraction Q.card E + fraction Q.card E' := by
  unfold fraction
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun p _ => ?_
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le ..)) (Nat.cast_nonneg _)

lemma Step.holds (hstep : D.Step Q N gap loss M A)
    (ih : ∀ D', A D' → D'.Holds Q N ε δ) (hδ : 0 ≤ δ) :
    D.Holds Q N (ε + gap) (loss + M * δ) := by
  classical
  obtain ⟨E,hE,S,hS,hA,htr⟩ := hstep
  choose Es hEs hgood using fun i : S => ih i.val (hA i.val i.property)
  refine ⟨fun p => E p ∪ Minimax.union Es p, ?_, ?_⟩
  · refine (fraction_add ..).trans (add_le_add hE ((Minimax.fraction_union _ _).trans ?_))
    calc
      _ ≤ ∑ _ : S, δ := sum_le_sum fun i _ => hEs i
      _ = S.card * δ := by simp [nsmul_eq_mul]
      _ ≤ M * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hδ
  · intro p b hb F hF h hh a ha
    obtain ⟨D',hD',hc⟩ := htr p b (fun he => hb (mem_union_left _ he)) F hF h hh
    refine hc.le (hgood ⟨D',hD'⟩ p b ?_) ha
    exact fun he => hb (mem_union_right _ (mem_biUnion.mpr ⟨⟨D',hD'⟩,mem_univ _,he⟩))

lemma Step.quota {t t' : ℕ} (ht : 0 < t)
    (hstep : D.Step Q N (1 / (2 * (t : ℝ))) (1 / (2 * (t : ℝ))) M A)
    (hnext : 2 * t * (M+1) ≤ t')
    (ih : ∀ D', A D' → D'.Holds Q N (1 / (t':ℝ)) (1 / (t':ℝ))) :
    D.Holds Q N (1 / (t:ℝ)) (1 / (t:ℝ)) := by
  have ht₀ : 0 < (t : ℝ) := by exact_mod_cast ht
  have ht' : 2 * (t:ℝ) * (M+1) ≤ t' := by exact_mod_cast hnext
  have ht'₀ : 0 < (t' : ℝ) := lt_of_lt_of_le (by positivity) ht'
  have haux : 1 / (2 * (t:ℝ)) + 1 / (2 * (t:ℝ)) = 1 / (t:ℝ) := by field_simp; ring
  have ha : ((M:ℝ)+1) * (1 / (t':ℝ)) ≤ 1 / (2 * (t:ℝ)) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ ht'₀ (by positivity), one_mul, mul_comm]
    exact ht'
  refine (hstep.holds ih (by positivity)).mono ?_ ?_
  · rw [← haux]
    refine add_le_add (le_trans ?_ ha) le_rfl
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Nat.cast_nonneg M) : (1:ℝ) ≤ M + 1)
      (by positivity : 0 ≤ 1 / (t':ℝ))
  · rw [← haux]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ 1 / (t':ℝ))).trans ha)

end Problem

/-- The admissible class at remaining dimension `k` and complexity
scale `t` may include all smaller dimensions. `Ready` contains the
analytic and size hypotheses. Their use is confined to the finitely
many scales actually reached by descent. -/
structure Scheme (Q : Finset ℕ) (N : ℕ) where
  cls : ℕ → ℕ → Problem.{u} → Prop
  ready : ℕ → Prop
  count : ℕ → ℕ
  enlarge : ℕ → ℕ
  budget : ∀ t, 0 < t → ready t → 2 * t * (count t + 1) ≤ enlarge t
  terminal : ∀ t, 0 < t → ready t → ∀ D, cls 0 t D →
    D.Holds Q N (1 / (t:ℝ)) (1 / (t:ℝ))
  reduce : ∀ k t, 0 < t → ready t → ∀ D, cls (k+1) t D →
    D.Holds Q N (1 / (t:ℝ)) (1 / (t:ℝ)) ∨
    D.Step Q N (1 / (2 * (t:ℝ))) (1 / (2 * (t:ℝ))) (count t) (cls k (enlarge t))

theorem Scheme.induct {Q : Finset ℕ} {N : ℕ} (s : Scheme Q N) {k t : ℕ}
    (ht : 0 < t) (hr : ∀ j ≤ k, s.ready (s.enlarge^[j] t))
    {D : Problem} (hD : s.cls k t D) :
    D.Holds Q N (1 / (t:ℝ)) (1 / (t:ℝ)) := by
  induction k generalizing t D with
  | zero => exact s.terminal t ht (hr 0 le_rfl) D hD
  | succ k ih =>
    have h : s.ready t := hr 0 (Nat.zero_le _)
    rcases s.reduce k t ht h D hD with done | step
    · exact done
    have he := s.budget t ht h
    refine step.quota ht he (fun D' hD' => ih (lt_of_lt_of_le (by positivity) he) ?_ hD')
    intro j hj
    rw [← Function.iterate_succ_apply]
    exact hr (j+1) (Nat.succ_le_succ hj)

end Chowla.LocalLift
end
end

-- Chowla.Minimax.Joint
/-! # Joint lift of a global test and a local orbit

This file connects the comparison problem to the phase and interval
conventions on sources. A single global test is fixed before the local
wave and its cut are chosen. Both projected orbits of any comparison
lift can be read from the joint point.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical ComplexConjugate BigOperators

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise Wave LocalLift

variable {N m p : ℕ} {Q : Finset ℕ} {A : Source}
  {T : Set (Block N)} {ε δ : ℝ} {U : Set (ℤ → ℂ)}

/-- Extend an interval in the local index to the ambient coordinates. -/
def ambient (b : Fin p) (I : Set ℤ) : Set ℤ :=
  (fun n : ℤ => (n-b.val) / (p:ℤ)) ⁻¹' I

theorem ambient_interval (b : Fin p) {I : Set ℤ} (hI : I.OrdConnected) :
    (ambient b I).OrdConnected := by
  have hp : (0:ℤ) < p := by exact_mod_cast Nat.zero_lt_of_lt b.isLt
  exact hI.preimage_mono fun _ _ hxy => Int.ediv_le_ediv hp (sub_le_sub hxy le_rfl)

theorem ambient_mem (b : Fin p) (I : Set ℤ) (i : ℕ) :
    ((b.val + p*i : ℕ) : ℤ) ∈ ambient b I ↔ (i : ℤ) ∈ I := by
  have hp : (0:ℤ) < p := by exact_mod_cast Nat.zero_lt_of_lt b.isLt
  simp only [ambient, Set.mem_preimage, Nat.cast_add, Nat.cast_mul, add_sub_cancel_left,
    Int.mul_ediv_cancel_left _ hp.ne']

def jointTest {X : Type*} (φ ψ : X → ℂ) (z : ℂ) (I : Set ℤ) (n : ℕ) (x : X) : ℂ :=
  if (n : ℤ) ∈ I then z * ψ x * conj (φ x) else 0

/-- The atoms whose uncut orbits come from a single original family. -/
def pieces (U : Set (ℤ → ℂ)) : Set Word :=
  {x | ∃ u ∈ U, ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ I : Set ℤ, I.OrdConnected ∧
    ∀ i, x i = if (i:ℤ) ∈ I then z * u i else 0}

theorem pieces_cover {ι : Type*} (U : ι → Set (ℤ → ℂ))
    (h : ∀ u ∈ A.tests, ∃ i, u ∈ U i) :
    ∀ x ∈ A.system.atoms, ∃ i, x ∈ pieces (U i) := by
  rintro _ ⟨a,⟨u,hu,z,hz,I,hI,he⟩,rfl⟩
  obtain ⟨j,hj⟩ := h u hu
  exact ⟨j,u,hj,z,hz,I,hI,fun i => he i⟩

theorem pair_range (x : Word) (g : Block N) :
    (pair (front N x) g).re = 𝔼 n ∈ range N, (x n * conj (pad g n)).re := by
  rw [pair_re, expect_eq_sum_div_card, card_range,
    ← Fin.sum_univ_eq_sum_range (fun n => (x n * conj (pad g n)).re) N]
  simp only [avg, uniformLaw, Fintype.card_fin, front, pad_apply, inv_mul_eq_div, ← sum_div]

universe u

/-- The two orbit identities on the joint model, and the family of tests
needed from the comparison theorem. This places no regularity requirements
on orbit coordinates beyond the admissibility of the displayed tests. -/
def Joint (D : Problem.{u}) (A : Source) (Q : Finset ℕ) (U : Set (ℤ → ℂ))
    (g : Block N) : Prop :=
  ∃ φ : D.X → ℂ, ∀ u ∈ U, ∃ ψ : D.X → ℂ,
    (∀ z : ℂ, ‖z‖ = 1 → ∀ I : Set ℤ, I.OrdConnected → D.allowed (jointTest φ ψ z I)) ∧
    (∀ p : Q, ∀ b : Fin p.val, ∃ h ∈ D.localLifts p.val b, ∀ i < length N b,
      φ (h i) = pad g (b.val + p.val*i) ∧ ψ (h i) = u i) ∧
    (∀ t ∈ D.globalLifts, ∃ y ∈ A.tests, ∀ n < N,
      φ (t n) = pad g n ∧ ψ (t n) = y n)

theorem joint_atomic
    (h : ∀ f : Fin m → Block N, (∀ i, f i ∈ rotations T) →
      ∃ D : Problem.{u}, Joint D A Q U (blend f) ∧ D.Holds Q N ε δ) :
    AtomicLift A.system (pieces U) Q N T m ε δ := by
  intro f hf
  obtain ⟨D,⟨φ,hφ⟩,E,hE,hgood⟩ := h f hf
  refine ⟨E,hE,?_⟩
  rintro p b hb a ha x ⟨v,hv,z,hz,I,hI,hx⟩
  obtain ⟨ψ,hadm,hl,hg⟩ := hφ v hv
  obtain ⟨r,hr,hr'⟩ := hl p b
  have hbound := hgood p b hb _ (hadm z hz _ (ambient_interval b hI)) r hr a
  have hpair : line b x (blend f) =
      𝔼 i ∈ range (length N b), (jointTest φ ψ z (ambient b I) (b.val+p.val*i) (r i)).re := by
    refine expect_congr rfl fun i hi => ?_
    obtain ⟨h₁,h₂⟩ := hr' i (mem_range.mp hi)
    rw [hx, jointTest, h₁, h₂, ambient_mem]
    split <;> simp
  rw [hpair]
  refine hbound fun t ht => ?_
  obtain ⟨y,hy,hy'⟩ := hg t ht
  let a' := fun n : ℤ => if n ∈ ambient b I then z * y n else 0
  have hat := ha _ (A.mem_system (a := a') ⟨y,hy,z,hz,_,ambient_interval b hI,fun _ => rfl⟩)
  rw [pair_range] at hat
  refine Eq.trans_le (expect_congr rfl fun n hn => ?_) hat
  obtain ⟨h₁,h₂⟩ := hy' n (mem_range.mp hn)
  dsimp only [jointTest,a']
  rw [h₁,h₂]
  split <;> simp

/-- Use a different simultaneous comparison problem for each original
manifold. The same sparse mixture is fixed throughout. -/
theorem joint_lift {ι : Type*} [Fintype ι] (U : ι → Set (ℤ → ℂ))
    (hcover : ∀ u ∈ A.tests, ∃ i, u ∈ U i) {d : ι → ℝ} (hd : ∑ i, d i ≤ δ)
    (h : ∀ i, ∀ f : Fin m → Block N, (∀ j, f j ∈ rotations T) →
      ∃ D : Problem.{u}, Joint D A Q (U i) (blend f) ∧ D.Holds Q N ε (d i)) :
    LiftPairing A.system Q N T m ε δ := by
  intro f hf
  obtain ⟨E,hE,hg⟩ := lift_union (fun i => pieces (U i)) (pieces_cover U hcover)
    (fun i => joint_atomic (h i)) f hf
  exact ⟨E,hE.trans hd,hg⟩

end Chowla.Minimax
end
end

-- Chowla.LocalLift.Branches
/-! # Finite lists and prime exceptions in the descent

One branch suffices for the quotient. Each possible subgroup from
local factorization contributes a branch, with a list of global
factor pairs and (possibly varying) finitely many lattice choices.
-/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.LocalLift.Problem
open Minimax (Exceptions fraction)
open Law (primes)

universe u

abbrev Case (D : Problem.{u}) :=
  ∀ p : ℕ, Fin p → (ℕ → D.X → ℂ) → (ℕ → D.X) → Prop

def Branch (D : Problem.{u}) (P N : ℕ) (gap : ℝ) (T c M : ℕ)
    (A : Problem.{u} → Prop) (R : D.Case) : Prop :=
  ∃ E ⊆ primes P, T * E.card ≤ c * (primes P).card ∧
    ∃ S : Finset Problem.{u}, S.card ≤ M ∧ (∀ D' ∈ S, A D') ∧
      ∀ p ∈ primes P, p ∉ E → ∀ (b : Fin p) F, D.allowed F →
        ∀ h ∈ D.localLifts p b, R p b F h →
          ∃ D' ∈ S, D.Transfer D' N b F h gap

variable {D : Problem.{u}} {P N T c M : ℕ} {gap : ℝ} {A : Problem.{u} → Prop} {R : D.Case}

lemma Branch.singleton (D' : Problem.{u}) (ha : A D')
    (h : ∀ p ∈ primes P, ∀ (b : Fin p) F, D.allowed F →
      ∀ u ∈ D.localLifts p b, R p b F u → D.Transfer D' N b F u gap) :
    D.Branch P N gap T 0 1 A R := by
  classical
  refine ⟨∅,empty_subset _,by simp,{D'},le_of_eq (card_singleton _),?_,?_⟩
  · simpa using ha
  · exact fun p hp _ b F hF u hu hR =>
      ⟨D',mem_singleton_self _,h p hp b F hF u hu hR⟩

lemma Branch.pair {c' M' : ℕ} {R' : D.Case}
    (h : D.Branch P N gap T c M A R) (h' : D.Branch P N gap T c' M' A R') :
    D.Branch P N gap T (c+c') (M+M') A (fun p b F u => R p b F u ∨ R' p b F u) := by
  classical
  obtain ⟨E,hE,he,S,hS,hA,h⟩ := h
  obtain ⟨E',hE',he',S',hS',hA',h'⟩ := h'
  refine ⟨E ∪ E', union_subset hE hE', ?_, S ∪ S',
    (card_union_le ..).trans (Nat.add_le_add hS hS'),?_,?_⟩
  · rw [add_mul]
    exact (Nat.mul_le_mul_left _ (card_union_le ..)).trans
      ((mul_add ..).trans_le (Nat.add_le_add he he'))
  · intro D' hd
    exact (mem_union.mp hd).elim (hA D') (hA' D')
  · intro p hp ne b F hF u hu hr
    rcases hr with hr|hr
    · obtain ⟨D',hD',ht⟩ := h p hp (fun he => ne (mem_union_left _ he)) b F hF u hu hr
      exact ⟨D',mem_union_left _ hD',ht⟩
    · obtain ⟨D',hD',ht⟩ := h' p hp (fun he => ne (mem_union_right _ he)) b F hF u hu hr
      exact ⟨D',mem_union_right _ hD',ht⟩

lemma Branch.collect {ι : Type*} [Fintype ι] (R : ι → D.Case)
    (h : ∀ i, D.Branch P N gap T c M A (R i)) :
    D.Branch P N gap T (Fintype.card ι * c) (Fintype.card ι * M) A
      (fun p b F u => ∃ i, R i p b F u) := by
  classical
  unfold Branch at h
  choose E hE he S hS hA h using h
  refine ⟨univ.biUnion E,?_,?_,univ.biUnion S,?_,?_,?_⟩
  · exact biUnion_subset.mpr fun i _ => hE i
  · calc
      _ ≤ T * ∑ i, (E i).card := Nat.mul_le_mul_left T card_biUnion_le
      _ = ∑ i, T * (E i).card := mul_sum ..
      _ ≤ ∑ _ : ι, c * (primes P).card := sum_le_sum fun i _ => he i
      _ = _ := by simp [mul_assoc]
  · refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := univ) fun i _ => hS i
  · intro D' hd
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hd
    exact hA i _ hi
  · rintro p hp ne b F hF u hu ⟨i,hr⟩
    obtain ⟨D',hD',ht⟩ := h i p hp
      (fun hi => ne (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)) b F hF u hu hr
    exact ⟨D',mem_biUnion.mpr ⟨i,mem_univ _,hD'⟩,ht⟩

/-- Lift a bad prime to all its residues. No assumption on nonemptiness
of the prime band is needed. -/
def bad (S E : Finset ℕ) : Exceptions S :=
  fun p => if p.val ∈ E then univ else ∅

lemma fraction_bad (S E : Finset ℕ) :
    fraction S.card (bad S E) ≤ (E.card : ℝ) / S.card := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let s : Finset S := univ.filter (fun p => p.val ∈ E)
  have hcard : s.card ≤ E.card := by
    refine card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)
    exact fun p hp => (mem_filter.mp hp).2
  calc
    _ ≤ ∑ p : S, if p.val ∈ E then (1:ℝ) else 0 := by
      refine sum_le_sum fun p _ => ?_
      by_cases hp : p.val ∈ E
      · simp only [bad,ite_eq_left hp,card_univ,Fintype.card_fin]
        exact div_self_le_one _
      · simp [bad,hp]
    _ = s.card := by rw [← sum_filter]; simp [s]
    _ ≤ _ := Nat.cast_le.mpr hcard

lemma Branch.step {t : ℕ} (h : D.Branch P N gap T c M A R)
    (ht : 0 < t) (hT : 0 < T) (hbudget : 2*t*c ≤ T)
    (hall : ∀ p ∈ primes P, ∀ (b : Fin p) F, D.allowed F →
      ∀ u ∈ D.localLifts p b, R p b F u) :
    D.Step (primes P) N gap (1 / (2 * (t:ℝ))) M A := by
  obtain ⟨E,hE,he,S,hS,hA,h⟩ := h
  refine ⟨bad (primes P) E,?_,S,hS,hA,?_⟩
  · refine (fraction_bad ..).trans ?_
    have hn : 2*t*E.card ≤ (primes P).card := by
      apply Nat.le_of_mul_le_mul_left _ hT
      calc
        _ = 2*t*(T*E.card) := by ring
        _ ≤ 2*t*(c*(primes P).card) := Nat.mul_le_mul_left _ he
        _ ≤ _ := by rw [← mul_assoc (2*t)]; exact Nat.mul_le_mul_right _ hbudget
    rcases (primes P).card.eq_zero_or_pos with hz|hz
    · simp [hz]
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hz) (by positivity),one_mul,mul_comm]
    exact_mod_cast hn
  · intro p b hb F hF u hu
    have hp : p.val ∉ E := fun he => hb (by simp [bad, he])
    exact h _ p.property hp b F hF u hu (hall _ p.property b F hF u hu)

end Chowla.LocalLift.Problem
end
end
