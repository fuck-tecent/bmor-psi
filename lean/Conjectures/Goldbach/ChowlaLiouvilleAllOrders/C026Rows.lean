import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C020Rows
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C022Combine

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Entropy.Fixed
/-! # A fixed tuple of prime bins -/

noncomputable section
noncomputable section
open Finset Chowla.Erase
open scoped BigOperators
namespace Chowla.Entropy

variable {ι : Type*} [Fintype ι]

/-- The uniform mean on a product is the product of the means. -/
theorem expect_prod_letters [DecidableEq ι] {T : ι → Type*} [∀ i, Fintype (T i)]
    (F : ∀ i, T i → ℝ) :
    (𝔼 d : ∀ i, T i, ∏ i, F i (d i)) = ∏ i, 𝔼 t, F i t := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_pi, Nat.cast_prod,
    prod_div_distrib, Fintype.prod_sum]

namespace Fixed
open Haar
variable (b : ι → Bin)

/-- One choice of a prime in each bin. -/
abbrev Choice := ∀ i, (b i).Letter

def r (i : ι) (t : (b i).Letter) : ℕ := t.val
def d (c : Choice b) : ℕ := step (r b) c
def U (c : Choice b) (z : ℕ) : ℝ := ∏ i, (b i).U (c i) z
def L (z : ℕ) : ℝ := ∏ i, (b i).L z
def V [DecidableEq ι] (z : ℕ) : ℝ := 𝔼 c : Choice b, mark (d b c) z
def A [DecidableEq ι] (z : ℕ) : ℝ := 𝔼 c : Choice b, U b c z
def q : ℕ := ∏ i, (b i).q
def S : Finset ℕ := univ.biUnion (fun i => (b i).S)
def off (c : Choice b) : Finset ℕ :=
  univ.biUnion (fun i => (b i).S.erase (c i).val)
def cap : ℝ := ∏ i, (b i).cap
def X : ℝ := ∏ i, (b i).x
def Separate : Prop := Pairwise (fun i j => Disjoint (b i).S (b j).S)

theorem q_pos : 0 < q b := prod_pos fun i _ => (b i).q_pos
theorem cap_pos : 0 < cap b := prod_pos fun i _ => (b i).cap_pos
theorem X_pos : 0 < X b := prod_pos fun i _ => (b i).x_pos
theorem d_pos (c : Choice b) : 0 < d b c := prod_pos fun i _ => ((b i).prime (c i)).pos

theorem X_le (c : Choice b) : X b ≤ d b c := by
  unfold d step
  rw [Nat.cast_prod]
  exact prod_le_prod₀ (fun i _ => (b i).x_pos.le) (fun i _ => (b i).lo _ (c i).property)

theorem U_nonneg (c : Choice b) (z : ℕ) : 0 ≤ U b c z :=
  prod_nonneg fun i _ => extra_nonneg (b i).prime _ _

theorem U_le (c : Choice b) (z : ℕ) : U b c z ≤ cap b :=
  prod_le_prod₀ (fun i _ => extra_nonneg (b i).prime _ _) (fun i _ => (b i).U_le _ _)

theorem L_nonneg (z : ℕ) : 0 ≤ L b z :=
  prod_nonneg fun i _ => binWeight_nonneg (b i).prime _

theorem L_le (z : ℕ) : L b z ≤ (cap b)^2 := by
  rw [cap, ← prod_pow]
  exact prod_le_prod₀ (fun i _ => binWeight_nonneg (b i).prime _) (fun i _ => (b i).L_le z)

theorem dvd_q (i : ι) : (b i).q ∣ q b :=
  dvd_prod_of_mem (fun i => (b i).q) (mem_univ i)

theorem U_flags (c : Choice b) : Rows.Flags (off b c) (U b c) := by
  intro x y he
  refine prod_congr rfl fun i _ => extra_flags _ (c i) x y fun p hp => he p ?_
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
  exact mem_biUnion.mpr ⟨i, mem_univ _, mem_erase.mpr
    ⟨fun h => (mem_erase.mp ht).1 (Subtype.ext h), t.property⟩⟩

theorem L_flags : Rows.Flags (S b) (L b) := by
  intro x y he
  refine prod_congr rfl fun i _ => binWeight_flags _ x y fun p hp => he p ?_
  obtain ⟨t, _, rfl⟩ := mem_image.mp hp
  exact mem_biUnion.mpr ⟨i, mem_univ _, t.property⟩

theorem off_subset (c : Choice b) : off b c ⊆ S b :=
  biUnion_mono fun _ _ => erase_subset _ _

theorem prime {p : ℕ} (hp : p ∈ S b) : p.Prime := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  exact (b i).hp p hi

theorem prime_dvd_q {p : ℕ} (hp : p ∈ S b) : p ∣ q b := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  exact (dvd_modulus hi).trans (dvd_q b i)

theorem L_dep : Depends (q b) (L b) := of_flags (L_flags b) (fun _ h => prime_dvd_q b h)

theorem U_dep (c : Choice b) : Depends (q b) (U b c) :=
  of_flags (U_flags b c) (fun _ h => prime_dvd_q b (off_subset b c h))

variable {b} (hs : Separate b)
include hs

omit [Fintype ι] in
theorem Separate.disjoint (i j : ι) (h : i ≠ j) :
    Disjoint (b i).S (b j).S := hs h

omit [Fintype ι] in
theorem Separate.coprime : Pairwise (fun i j => (b i).q.Coprime (b j).q) :=
  fun _ _ h => Bin.coprime_of_disjoint (hs h)

omit [Fintype ι] in
theorem Separate.sep (i j : ι) (t : (b i).Letter) (u : (b j).Letter)
    (he : r b i t = r b j u) : i = j := by
  by_contra h
  exact disjoint_left.mp (hs h) t.property (show t.val ∈ (b j).S by
    rw [show t.val = u.val from he]; exact u.property)

theorem Separate.off_coprime (c : Choice b) {p : ℕ} (hp : p ∈ off b c) :
    p.Coprime (d b c) := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨hne, hi⟩ := mem_erase.mp hi
  refine Nat.Coprime.prod_right fun j _ =>
    (Nat.coprime_primes ((b i).hp _ hi) ((b j).prime (c j))).mpr ?_
  intro he
  by_cases h : i = j
  · subst j
    exact hne he
  exact disjoint_left.mp (hs h) hi (he.symm ▸ (c j).property)

theorem Separate.U_mul (c : Choice b) (n : ℕ) : U b c (d b c * n) = U b c n :=
  (U_flags b c).mul (fun _ hp => hs.off_coprime c hp) n

theorem Separate.q_dvd {M : ℕ} (hd : ∀ p ∈ S b, p ∣ M) : q b ∣ M := by
  refine prod_dvd M hs.coprime (fun i => ?_) univ
  rw [(b i).q_eq]
  exact prod_dvd M (b i).coprime
    (fun t => hd _ (mem_biUnion.mpr ⟨i, mem_univ i, t.property⟩)) univ

theorem Separate.mark_d (c : Choice b) (z : ℕ) :
    mark (d b c) z = ∏ i, (b i).K (c i) z :=
  mark_step (r b) (fun i => (b i).prime) hs.sep c z

variable {M : ℕ} [NeZero M] (hd : q b ∣ M)
include hd

theorem Separate.L_density : Density M (q b) (L b) :=
  density_prod hs.coprime fun i => (b i).L_density ((dvd_q b i).trans hd)

theorem Separate.U_density (c : Choice b) : Density M (q b) (U b c) :=
  density_prod hs.coprime fun i => (b i).U_density ((dvd_q b i).trans hd) (c i)

variable [DecidableEq ι]
omit hd in
theorem Separate.V_eq (z : ℕ) : V b z = ∏ i, (b i).V z := by
  simp only [V, hs.mark_d]
  exact expect_prod_letters (fun i t => (b i).K t z)

omit hs hd in
theorem A_eq (b : ι → Bin) (z : ℕ) : A b z = ∏ i, (b i).A z :=
  expect_prod_letters (fun i t => (b i).U t z)

omit hd in
theorem Separate.L_eq (z : ℕ) :
    L b z = 𝔼 c : Choice b, mark (d b c) z * U b c z := by
  simp only [L, Bin.L_eq, hs.mark_d, U, ← prod_mul_distrib]
  exact (expect_prod_letters (fun i t => (b i).K t z * (b i).U t z)).symm

theorem Separate.V_density : Density M (q b) (V b) := by
  rw [funext hs.V_eq]
  exact density_prod hs.coprime fun i => (b i).V_density ((dvd_q b i).trans hd)

theorem Separate.second_V : second M (V b) ≤ cap b := by
  rw [funext hs.V_eq, second_prod hs.coprime
    (fun i => (b i).V_density ((dvd_q b i).trans hd))]
  exact prod_le_prod₀ (fun i _ => second_nonneg _ _)
    (fun i _ => (b i).second_V ((dvd_q b i).trans hd))

omit hd in
theorem Separate.V_flags : Rows.Flags (S b) (V b) := by
  intro x y he
  rw [hs.V_eq x, hs.V_eq y]
  refine prod_congr rfl fun i _ => expect_congr rfl fun t _ => ?_
  have hp : t.val ∈ S b := mem_biUnion.mpr ⟨i, mem_univ i, t.property⟩
  simp only [Bin.K, mark, he _ hp]

end Fixed
end Chowla.Entropy
end
end

-- Chowla.Entropy.StageBins
/-! # Averaging over the bins in a set of slots

The two estimates apply to any number of slots. In particular they
hold for each of the initial segment, the suffix and one individual stage.
-/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.Entropy.StageBins
open Haar

variable {ι : Type*} [Fintype ι] (s : ι → Slot)

/-- One bin label for each slot. -/
abbrev Label := ∀ i, (s i).Label
def chosen (a : Label s) (i : ι) := (s i).bin (a i)
def prior (a : Label s) : ℝ := ∏ i, (s i).prior (a i)
def q : ℕ := ∏ i, (s i).q
def S : Finset ℕ := univ.biUnion (fun i => (s i).S)
def Separate : Prop := Pairwise (fun i j => Disjoint (s i).S (s j).S)
def budget : ℝ := ∑ i, 8 / (s i).V

theorem q_pos : 0 < q s := prod_pos fun i _ => (s i).q_pos

theorem prior_nonneg (a : Label s) : 0 ≤ prior s a :=
  prod_nonneg fun i _ => (s i).prior_nonneg _

theorem prior_sum [DecidableEq ι] : ∑ a, prior s a = 1 := by
  unfold prior
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => (s i).prior_sum

theorem subset (a : Label s) : Fixed.S (chosen s a) ⊆ S s :=
  biUnion_mono fun i _ => (s i).bin_subset _

theorem chosen_q_dvd (a : Label s) : Fixed.q (chosen s a) ∣ q s :=
  prod_dvd_prod_of_dvd _ _ fun i _ => (s i).dvd_q _

theorem dvd_q (i : ι) : (s i).q ∣ q s :=
  dvd_prod_of_mem (fun j => (s j).q) (mem_univ i)

theorem prime {p : ℕ} (hp : p ∈ S s) : p.Prime := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hi
  exact ((s i).bin a).hp p ha

theorem prime_dvd_q {p : ℕ} (hp : p ∈ S s) : p ∣ q s := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hi
  exact ((Erase.dvd_modulus ha).trans ((s i).dvd_q a)).trans (dvd_q s i)

variable {s} (hs : Separate s)
include hs

omit [Fintype ι] in
theorem Separate.fixed (a : Label s) : Fixed.Separate (chosen s a) :=
  fun i j h => (hs h).mono ((s i).bin_subset (a i)) ((s j).bin_subset (a j))

omit [Fintype ι] in
theorem Separate.coprime : Pairwise (fun i j => (s i).q.Coprime (s j).q) :=
  fun _ _ h => Slot.coprime_of_disjoint (hs h)

theorem Separate.q_dvd {M : ℕ} (hd : ∀ p ∈ S s, p ∣ M) : q s ∣ M := by
  refine prod_dvd M hs.coprime (fun i => ?_) univ
  refine prod_dvd M (s i).coprime (fun j => ?_) univ
  rw [((s i).bin j).q_eq]
  exact prod_dvd M ((s i).bin j).coprime (fun t =>
    hd _ (mem_biUnion.mpr ⟨i, mem_univ i, (s i).bin_subset j t.property⟩)) univ

variable [DecidableEq ι]

omit hs in
theorem A_eq (s : ι → Slot) (n : ℕ) :
    (∑ a, prior s a * Fixed.A (chosen s a) n) = ∏ i, (s i).extraMean n := by
  simp only [Fixed.A_eq, prior, chosen, ← prod_mul_distrib, Slot.extraMean, mixture,
    Fintype.prod_sum]

theorem Separate.V_eq (n : ℕ) :
    (∑ a, prior s a * Fixed.V (chosen s a) n) = ∏ i, (s i).markMean n := by
  have he (a : Label s) := (hs.fixed a).V_eq n
  simp only [he, prior, chosen, ← prod_mul_distrib, Slot.markMean, mixture, Fintype.prod_sum]

variable {M : ℕ} [NeZero M] (hd : q s ∣ M)
include hd

theorem Separate.A_density :
    Density M (q s) (fun n => ∑ a, prior s a * Fixed.A (chosen s a) n) := by
  simp only [A_eq]
  exact density_prod hs.coprime (fun i => (s i).extraMean_density ((dvd_q s i).trans hd))

theorem Separate.V_density :
    Density M (q s) (fun n => ∑ a, prior s a * Fixed.V (chosen s a) n) := by
  simp only [hs.V_eq]
  exact density_prod hs.coprime (fun i => (s i).markMean_density ((dvd_q s i).trans hd))

/-- Squared L² bound for the mixture of extra marks. -/
theorem Separate.variance_A :
    Haar.mean M (fun n => ((∑ a, prior s a * Fixed.A (chosen s a) n) - 1)^2) ≤
      Real.exp (budget s) - 1 := by
  simp only [A_eq]
  exact variance_prod_le hs.coprime
    (fun i => (s i).extraMean_density ((dvd_q s i).trans hd))
    (fun i => (s i).second_extraMean ((dvd_q s i).trans hd))

/-- Squared L² bound for the mixture of divisibility marks. -/
theorem Separate.variance_V :
    Haar.mean M (fun n => ((∑ a, prior s a * Fixed.V (chosen s a) n) - 1)^2) ≤
      Real.exp (budget s) - 1 := by
  simp only [hs.V_eq]
  exact variance_prod_le hs.coprime
    (fun i => (s i).markMean_density ((dvd_q s i).trans hd))
    (fun i => (s i).second_markMean ((dvd_q s i).trans hd))

end Chowla.Entropy.StageBins
end
end

-- Chowla.Entropy.Average
/-! # Passing from second moments to weighted first moments -/

noncomputable section
noncomputable section
open Finset Chowla.Erase
open scoped BigOperators
namespace Chowla.Entropy.Haar

variable (M : ℕ) [NeZero M] {f : ℕ → ℝ}

theorem mean_abs_sq_le (f : ℕ → ℝ) : (mean M (fun z => |f z|))^2 ≤ second M f := by
  let c := mean M (fun z => |f z|)
  have h := mean_nonneg M (fun z => sq_nonneg (|f z| - c))
  simp only [sub_sq, sq_abs] at h
  rw [mean_add, mean_sub, mean_mul_const, mean_const_mul, mean_const] at h
  unfold second
  unfold c at h
  linarith

theorem mean_abs_le {R : ℝ} (h : mean M (fun z => (f z)^2) ≤ R) :
    mean M (fun z => |f z|) ≤ √R :=
  Real.le_sqrt_of_sq_le ((mean_abs_sq_le M f).trans h)

/-- A weight on a coprime period of mass at most one can be inserted
without loss. -/
theorem mean_mul_abs_le {m n : ℕ} {w : ℕ → ℝ}
    (hm : m ∣ M) (hn : n ∣ M) (hc : m.Coprime n)
    (hw : Depends m w) (hf : Depends n f)
    (hW : mean M w ≤ 1) {R : ℝ} (h : mean M (fun z => (f z)^2) ≤ R) :
    mean M (fun z => w z * |f z|) ≤ √R := by
  rw [mean_mul M hm hn hc hw (hf.map abs)]
  exact (mul_le_of_le_one_left (mean_nonneg M (fun z => abs_nonneg (f z))) hW).trans
    (mean_abs_le M h)

/-- Second moment for an arbitrary prior on primes. -/
theorem variance_primes {P : Finset ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hd : ∀ p ∈ P, p ∣ M)
    {w : P → ℝ} (hw : ∀ p, 0 ≤ w p) (hn : ∑ p, w p = 1)
    {δ : ℝ} (hδ : ∀ p, w p * p.val ≤ δ) :
    mean M (fun z => ((∑ p, w p * mark p.val z) - 1)^2) ≤ δ := by
  have hc : Pairwise (fun p q : P => p.val.Coprime q.val) :=
    fun p q h => (Nat.coprime_primes (hp _ p.property) (hp _ q.property)).mpr
      (fun he => h (Subtype.ext he))
  have hF (p : P) := mark_density (hd _ p.property)
  have hv := (density_mixture (dvd_refl M) (fun p => hd _ p.property) hw hn hF).variance
  change mean M (fun z => (mixture w (fun p => mark p.val) z - 1)^2) ≤ δ
  rw [hv, sub_le_iff_le_add, add_comm]
  refine second_mixture_le hc hw hn hF (fun p => ?_)
  exact le_trans (mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans
    ((hF p).second_le (mark_le _))) (hw p)) (hδ p)

end Chowla.Entropy.Haar
end
end

-- Chowla.Entropy.Stage
/-! # One step of row compression

At fixed bins the public labels determine the incidence weights.
The input readings are arbitrary functions of the row messages.
The retained subset is fixed simultaneously for all samples and targets.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Entropy.Ordinary

section Numerical

variable {D : Type*} [Fintype D]

/-- Control the information charge by the upper bound on the ratio dH/N.
The previous weight cap cancels the normalization of the message cost. -/
theorem charge_bound_of_window (η step : D → ℝ) {N H B₀ R β ρ θ L : ℝ}
    (hη : ∀ d, 0 ≤ η d) (hnorm : ∑ d, η d = 1)
    (hN : 0 < N) (hB : 0 < B₀)
    (hR : 0 ≤ R) (hb : 0 ≤ β) (hρ : 0 ≤ ρ) (hθ : 0 < θ)
    (hwin : ∀ d, step d * H / N ≤ L) :
    (∑ d, η d * step d / N * B₀ * R * β * (H * ρ / B₀)) / θ ≤ L * β * ρ * R / θ := by
  refine div_le_div_of_nonneg_right ?_ hθ.le
  calc
    _ = ∑ d, η d * (step d * H / N * β * ρ * R) := by
      refine sum_congr rfl fun d _ => ?_
      field_simp
    _ ≤ ∑ d, η d * (L * β * ρ * R) :=
      sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hwin d) hb) hρ) hR) (hη d)
    _ = _ := by rw [← sum_mul, hnorm, one_mul]

end Numerical

variable {B Ω D V : Type*} [Fintype B] [Fintype Ω] [Fintype D] [Fintype V]
  [DecidableEq B] [DecidableEq Ω] [DecidableEq D]
  {M : B → D → Type*} [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]
  (u : Cut) (k : ℕ)

/-- One deterministic subset of the messages gives a bounded dictionary
and the stated root mean square error for every bounded target. -/
def StageOutput (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (C θ β J : ℝ) : Prop :=
  ∃ S : Finset D, (S.card : ℝ) * C ≤ θ * (Fintype.card D * C) ∧
    (∀ word ∈ dictionary (labelMass u k W s) w A f S, ∀ v, |word v| ≤ 1) ∧
    ((dictionary (labelMass u k W s) w A f S).card : ℝ) ≤
      Fintype.card B * Real.exp (θ * (Fintype.card D * C)) ∧
    ∀ Y : V → Obs, (∀ v, Bdd (Y v)) →
      √(singleRisk u k W s w Y (decoded (labelMass u k W s) w A f S)) ≤
        √(risk u k W s w Y (readRows A f)) + 2*√β + √(√(8 * J))

/-- Sparse row intersections turn pointwise weight bounds into an
information estimate. The ambient law may be a subprobability. -/
theorem sparse_contraction
    (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (κ : D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (C θ β J : ℝ)
    (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n) (hWnorm : I u k W ≤ 1)
    (hw : ∀ b v d, 0 ≤ w b v d)
    (hmass : I u k (fun X n => W X n * ∑ v, rowMass (w (s X n).1 v)) ≤ 1)
    (hb : 0 ≤ β) (hβ : ∀ b v d, post (w b v) d ≤ β)
    (hκ : ∀ d, 0 ≤ κ d) (hcap : ∀ b v d, w b v d ≤ κ d)
    (hs : SingleIntersections w)
    (hC : 0 ≤ C) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp C)
    (hf : ∀ b v d x, |f b v d x| ≤ 1)
    (hJ : (∑ d, κ d * β * C) / θ ≤ J) :
    StageOutput u k W s w A f C θ β J := by
  obtain ⟨S, hcost, _, hd, herr⟩ :=
    cut_contraction_with_overlap_bound u k W s w (fun _ d => κ d * β) A f (fun _ => C)
      θ β hW hW₀ hw hmass hb hβ (fun _ d => mul_nonneg (hκ d) hb)
      (hs.overlap_le hκ hcap hw hb hβ) (fun _ => hC) hθ hcard hf
  simp only [sum_const, card_univ, nsmul_eq_mul] at hcost hd
  refine ⟨S, hcost, (fun _ h => abs_le_one_of_mem_dictionary
    (labelMass_nonneg u k hW hW₀ s) hw hf h), hd, ?_⟩
  intro Y hY
  refine (herr Y hY).trans (add_le_add le_rfl (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))))
  rw [I_mul_const u k hW]
  refine le_trans (div_le_div_of_nonneg_right ?_ hθ.le) hJ
  exact mul_le_of_le_one_left (sum_nonneg fun d _ => mul_nonneg (mul_nonneg (hκ d) hb) hC) hWnorm

end Chowla.Entropy.Ordinary
end
end

-- Chowla.Entropy.Ascend
/-! # Entropy bound for a fixed tuple of bins

The input assumptions are numerical caps, mass and window bounds, and
the finite alphabets of the preceding stage. Both the posterior estimate
and the bound on intersections are proved for the actual incidences.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Entropy.Ordinary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → Type*} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  {B Ω : Type*} [Fintype B] [DecidableEq B] [Fintype Ω] [DecidableEq Ω]
  {M : B → (∀ i, T i) → Type*} [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]
  {N H : ℕ} (u : Cut) (k : ℕ)

/-- One application of the entropy lemma at fixed bins. Here W belongs
to the cutoff law, while a denotes the old residue weight. -/
theorem prime_stage
    (W : Obs) (s : ℕ → ℕ → B × Ω) (r : ∀ i, T i → ℕ) (z : B → ℕ) (a : B → Fin N → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, Fin N → ∀ d, M b d → ℝ)
    (B₀ L ρ θ : ℝ) (R : ι → ℝ)
    (hp : ∀ i t, (r i t).Prime) (hH : ∀ i t, H ≤ r i t)
    (hinj : ∀ i, Function.Injective (r i))
    (hsep : ∀ i j t u, r i t = r j u → i = j)
    (hN : 0 < N) (hsize : ∀ d, N ≤ step r d * H)
    (hwin : ∀ d, (step r d : ℝ) * H / N ≤ L)
    (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n) (hWnorm : I u k W ≤ 1)
    (hB : 0 < B₀) (ha : ∀ b v, 0 ≤ a b v) (hA : ∀ b v, a b v ≤ B₀)
    (hR : ∀ i t y, extra (r i) y t ≤ R i)
    (hmass : I u k (fun X n => W X n * ∑ v : Fin N,
      (a (s X n).1 v * ∏ i, binWeight (r i) (z (s X n).1 + v)) / N) ≤ 1)
    (hρ : 0 ≤ ρ) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (H * ρ / B₀))
    (hf : ∀ b v d x, |f b v d x| ≤ 1) :
    StageOutput u k W s (incidence r z a) A f (H * ρ / B₀) θ
      ((2 : ℝ)^Fintype.card ι)⁻¹
      (L * ((2 : ℝ)^Fintype.card ι)⁻¹ * ρ * (∏ i, R i) / θ) := by
  let η (_ : ∀ i, T i) := (Fintype.card (∀ i, T i) : ℝ)⁻¹
  have hη (d) : 0 ≤ η d := by unfold η; positivity
  have hnorm : ∑ d, η d = 1 := by
    simp only [η, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hr : 0 ≤ ∏ i, R i := by
    refine prod_nonneg fun i _ => ?_
    obtain ⟨t⟩ := ‹∀ i, Nonempty (T i)› i
    exact (extra_nonneg (hp i) 0 t).trans (hR i t 0)
  refine sparse_contraction u k W s (incidence r z a)
    (fun d => η d * step r d / N * B₀ * ∏ i, R i) A f _ _ _ _ hW hW₀ hWnorm
    (incidence_nonneg r z a hp ha) ?_ (by positivity) (incidence_post r z a hp hsep ha)
    (fun d => mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (hη d)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hB.le) hr)
    (incidence_cap r z a hp ha hA hR) (incidence_sparse r z a hp hsep hH hinj hsize)
    (by positivity) hθ hcard hf ?_
  · simpa only [incidence_mass r z a hp hsep] using hmass
  · exact charge_bound_of_window η (fun d => step r d) hη hnorm
      (by exact_mod_cast hN) hB hr (by positivity) hρ hθ hwin

end Chowla.Entropy.Ordinary
end
end

-- Chowla.Rows.Band
/-! # Estimates for the new prime band and for a prime omitted from it -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (otherMark)

variable {M P p : ℕ} [NeZero M]

def top (P n : ℕ) := markMean P 0 n

theorem top_flags (P) : Flags (primes P) (top P) := by
  intro x y he
  exact expect_congr rfl fun p hp => by simp [Erase.mark, he _ hp]

theorem top_nonneg (P n) : 0 ≤ top P n := markMean_nonneg _ _ _

theorem top_le (P n) : top P n ≤ 2*(P:ℝ) := (le_abs_self _).trans (markMean_bound _ _ _)

theorem other_flags (P p) : Flags ((primes P).erase p) (otherMark P p) := by
  intro x y he
  refine expect_congr rfl fun q hq => ?_
  by_cases h : q = p
  · simp [h]
  simp [Erase.mark, h, he q (mem_erase.mpr ⟨h,hq⟩)]

theorem other_nonneg (P p n) : 0 ≤ otherMark P p n :=
  expect_nonneg fun _ _ => ite_nonneg le_rfl (Erase.mark_nonneg _ _)

theorem other_le (P p n) : otherMark P p n ≤ top P n := by
  refine expect_le_expect fun q _ => ?_
  split
  · exact Erase.mark_nonneg _ _
  exact le_rfl

theorem other_eq (hp : p ∈ primes P) (n) :
    otherMark P p n = top P n - Erase.mark p n / (primes P).card := by
  have he (q : ℕ) : (if q = p then 0 else Erase.mark q n) =
      Erase.mark q n - (if q = p then Erase.mark p n else 0) := by
    split
    · rename_i h
      simp [h]
    simp
  unfold otherMark top markMean
  simp only [he, expect_sub_distrib]
  congr 1
  rw [expect_eq_sum_div_card]
  simp [hp]

theorem top_density (hne : (primes P).Nonempty) (hd : ∀ q ∈ primes P, q ∣ M) :
    Density M M (top P) := by
  refine ⟨dvd_refl _, (top_flags P).depends hd, top_nonneg P, ?_⟩
  have he : Haar.mean M (top P) = 𝔼 p ∈ primes P, Haar.mean M (Erase.mark p) :=
    expect_comm univ (primes P) (fun z : ZMod M => fun q => Erase.mark q z.val)
  rw [he]
  exact (expect_congr rfl (fun q hq => mean_mark M (hd q hq))).trans (expect_const hne _)

theorem top_second (hne : (primes P).Nonempty) (hd : ∀ q ∈ primes P, q ∣ M) :
    second M (top P) ≤ 1 + (2*P:ℝ)/(primes P).card := by
  let w (_ : primes P) : ℝ := ((primes P).card : ℝ)⁻¹
  have hpos : (0:ℝ) < (primes P).card := by exact_mod_cast card_pos.mpr hne
  have hw : ∑ p, w p = 1 := by simp [w, nsmul_eq_mul, hpos.ne']
  have he (n) : top P n = ∑ p : primes P, w p * Erase.mark p.val n := by
    rw [sum_coe_sort (primes P) (fun p => ((primes P).card:ℝ)⁻¹ * Erase.mark p n),
      ← mul_sum, inv_mul_eq_div]
    exact expect_eq_sum_div_card _ _
  rw [add_comm, ← sub_le_iff_le_add, ← (top_density hne hd).variance]
  simp_rw [he]
  apply variance_primes M (fun _ h => (mem_primes.mp h).2) hd
    (fun _ => by unfold w; positivity) hw
  intro q
  unfold w
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (mem_primes.mp q.property).1.2.le) hpos.le

theorem other_mean (hp : p ∈ primes P) (hd : ∀ q ∈ primes P, q ∣ M) :
    Haar.mean M (otherMark P p) = 1 - 1 / ((primes P).card:ℝ) := by
  rw [funext (other_eq hp)]
  simp only [div_eq_mul_inv]
  rw [mean_sub, mean_mul_const, mean_mark M (hd p hp), (top_density ⟨p,hp⟩ hd).integral]

theorem other_second (hp : p ∈ primes P) (hd : ∀ q ∈ primes P, q ∣ M) :
    second M (otherMark P p) ≤ 1 + (2*P:ℝ)/(primes P).card :=
  le_trans (mean_mono M fun _ =>
    pow_le_pow_left₀ (other_nonneg _ _ _) (other_le _ _ _) 2)
    (top_second ⟨p,hp⟩ hd)

end Chowla.Rows
end
end

-- Chowla.Rows.Setting
/-! # Arithmetic hypotheses for a fixed initial segment and suffix -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (otherMark)

variable {J : Type*} [Fintype J]

/-- All quantities refer to a single fixed tuple of suffix bins.
The common period M is used only for integration. Only the old
modulus m and the suffix modulus enter the public record. -/
structure Setting (M P H m : ℕ) [NeZero M] (b : J → Bin) (W : ℕ → ℝ)
    (B R δ : ℝ) : Prop where
  length : 8 ≤ H
  large : H < P
  separate : Fixed.Separate b
  band : (primes P).Nonempty
  band_missing : 1 / ((primes P).card:ℝ) ≤ δ
  band_bound : 1 + (2*P:ℝ)/(primes P).card ≤ R
  cap : Fixed.cap b ≤ R
  lo : ∀ c, P ≤ Fixed.d b c
  hi : ∀ c, Fixed.d b c ≤ 3*P
  lower : ∀ p ∈ Fixed.S b, H < p
  upper : ∀ p ∈ Fixed.S b, p < P
  base_dvd : m ∣ M
  suffix_dvd : Fixed.q b ∣ M
  prime_dvd : ∀ p ∈ primes P, p ∣ M
  suffix_cop : ∀ p ∈ Fixed.S b, m.Coprime p
  prime_cop : ∀ p ∈ primes P, m.Coprime p
  depends : Depends m W
  nonneg : ∀ n, 0 ≤ W n
  bound : ∀ n, W n ≤ B
  average : Haar.mean M W ≤ 1
  Wd : ∀ c n, W (Fixed.d b c * n) = W n
  Wp : ∀ p ∈ primes P, ∀ n, W (p*n) = W n

namespace Setting

variable {M P H m p : ℕ} [NeZero M] {b : J → Bin} {W : ℕ → ℝ}
variable {B R δ : ℝ} (s : Setting M P H m b W B R δ)
include s

theorem H_pos : 0 < H := by have := s.length; omega
theorem P_pos : 0 < P := s.H_pos.trans s.large
theorem m_pos : 0 < m := Nat.pos_of_dvd_of_pos s.base_dvd (NeZero.pos _)
theorem B_nonneg : 0 ≤ B := (s.nonneg 0).trans (s.bound _)
theorem R_nonneg : 0 ≤ R := (Fixed.cap_pos b).le.trans s.cap
theorem δ_nonneg : 0 ≤ δ := le_trans (by positivity) s.band_missing

theorem suffix_div {r : ℕ} (hr : r ∈ Fixed.S b) : r ∣ M :=
  (Fixed.prime_dvd_q _ hr).trans s.suffix_dvd

omit s [NeZero M] in
theorem d_dvd (b : J → Bin) (c : Fixed.Choice b) : Fixed.d b c ∣ Fixed.q b :=
  Finset.prod_dvd_prod_of_dvd (fun i => (c i).val) (fun i => (b i).q) (fun i _ => Erase.dvd_modulus (c i).property)

theorem prime_suffix (hp : p ∈ primes P) {r : ℕ} (hr : r ∈ Fixed.S b) : p.Coprime r :=
  (Nat.coprime_primes (mem_primes.mp hp).2 (Fixed.prime b hr)).mpr
    ((s.upper r hr).trans_le (mem_primes.mp hp).1.1).ne'

theorem composite_prime (c : Fixed.Choice b) (hp : p ∈ primes P) :
    (Fixed.d b c).Coprime p :=
  Nat.Coprime.prod_left fun i _ =>
    (s.prime_suffix hp (mem_biUnion.mpr ⟨i, mem_univ i, (c i).property⟩)).symm

theorem old_composite (c : Fixed.Choice b) : m.Coprime (Fixed.d b c) :=
  Nat.Coprime.prod_right fun i _ =>
    s.suffix_cop _ (mem_biUnion.mpr ⟨i, mem_univ i, (c i).property⟩)

theorem composite (c : Fixed.Choice b) : Geometry M (P*H) H (Fixed.d b c) m W B := by
  refine ⟨Nat.mul_pos s.P_pos s.H_pos, Fixed.d_pos b c, s.H_pos,
    Nat.mul_le_mul_right _ (s.lo c), ?_, s.base_dvd, (d_dvd b c).trans s.suffix_dvd,
    (s.old_composite c).symm, s.depends, s.nonneg, s.bound, s.average⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (s.hi c)

theorem prime (hp : p ∈ primes P) : Geometry M (P*H) H p m W B := by
  obtain ⟨⟨hp₁, hp₂⟩, hprime⟩ := mem_primes.mp hp
  refine ⟨Nat.mul_pos s.P_pos s.H_pos, hprime.pos, s.H_pos,
    Nat.mul_le_mul_right _ hp₁, ?_, s.base_dvd, s.prime_dvd p hp,
    (s.prime_cop p hp).symm, s.depends, s.nonneg, s.bound, s.average⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem U_aux (c : Fixed.Choice b) :
    Auxiliary M H (Fixed.d b c) m (Fixed.U b c) R δ := by
  have h := s.separate.U_density s.suffix_dvd c
  refine ⟨⟨h.nonneg, ?_, h.integral.le,
    (h.second_le (Fixed.U_le b c)).trans s.cap⟩, Fixed.off b c, Fixed.U_flags b c,
    fun _ hu => Fixed.prime _ (Fixed.off_subset b c hu),
    fun _ hu => s.lower _ (Fixed.off_subset b c hu),
    fun _ hu => s.length.trans (s.lower _ (Fixed.off_subset b c hu)).le,
    fun _ hu => (s.separate.off_coprime c hu).symm,
    fun _ hu => s.suffix_cop _ (Fixed.off_subset b c hu),
    fun _ hu => s.suffix_div (Fixed.off_subset b c hu)⟩
  rw [h.integral]
  exact sub_le_self _ s.δ_nonneg

theorem V_aux [DecidableEq J] (hp : p ∈ primes P) :
    Auxiliary M H p m (Fixed.V b) R δ := by
  have h := s.separate.V_density s.suffix_dvd
  refine ⟨⟨h.nonneg, ?_, h.integral.le,
    (s.separate.second_V s.suffix_dvd).trans s.cap⟩, Fixed.S b, s.separate.V_flags,
    fun _ hu => Fixed.prime _ hu, s.lower, fun _ hu => s.length.trans (s.lower _ hu).le,
    fun _ hu => s.prime_suffix hp hu, s.suffix_cop, fun _ hu => s.suffix_div hu⟩
  rw [h.integral]
  exact sub_le_self _ s.δ_nonneg

theorem top_aux (c : Fixed.Choice b) :
    Auxiliary M H (Fixed.d b c) m (top P) R δ := by
  have h := top_density s.band s.prime_dvd
  have hl (p) (hp : p ∈ primes P) := s.large.trans_le (mem_primes.mp hp).1.1
  refine ⟨⟨h.nonneg, ?_, h.integral.le,
    (top_second s.band s.prime_dvd).trans s.band_bound⟩, primes P, top_flags P,
    fun _ hu => (mem_primes.mp hu).2, hl, fun _ hu => s.length.trans (hl _ hu).le,
    fun _ hu => s.composite_prime c hu, s.prime_cop, s.prime_dvd⟩
  rw [h.integral]
  exact sub_le_self _ s.δ_nonneg

theorem other_aux (hp : p ∈ primes P) :
    Auxiliary M H p m (otherMark P p) R δ := by
  have h := other_mean hp s.prime_dvd
  have hl (r) (hr : r ∈ (primes P).erase p) :=
    s.large.trans_le (mem_primes.mp (mem_of_mem_erase hr)).1.1
  refine ⟨⟨other_nonneg _ _, ?_, ?_,
    (other_second hp s.prime_dvd).trans s.band_bound⟩, (primes P).erase p, other_flags P p,
    fun _ hu => (mem_primes.mp (mem_of_mem_erase hu)).2, hl,
    fun _ hu => s.length.trans (hl _ hu).le,
    fun _ hu => (Nat.coprime_primes (mem_primes.mp hp).2
      (mem_primes.mp (mem_of_mem_erase hu)).2).mpr (mem_erase.mp hu).1.symm,
    fun _ hu => s.prime_cop _ (mem_of_mem_erase hu),
    fun _ hu => s.prime_dvd _ (mem_of_mem_erase hu)⟩
  · rw [h]
    exact sub_le_sub le_rfl s.band_missing
  rw [h]
  exact sub_le_self _ (by positivity)

end Setting
end Chowla.Rows
end
end

-- Chowla.Rows.Record
/-! # The common public record

For a prime query at a site v, the decoder reconstructs the row residue from
the hypothesis that the site is a hit. The record itself stores no such
prime or residue. All dictionary ties use one fixed rule.
-/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {J α β : Type*} [Fintype J] {M P H m p : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ : ℝ}

abbrev Alphabet (β : Type*) (m : ℕ) (b : J → Bin) := β × Fin (m * Fixed.q b)

def trainD (b : J → Bin) (W : ℕ → ℝ) (c : Fixed.Choice b) :=
  tilt (Fixed.d b c) W (Fixed.U b c)

def trainP (b : J → Bin) (W : ℕ → ℝ) (p : ℕ) (c : Fixed.Choice b) :=
  tilt p W (Erase.mark (Fixed.d b c))

namespace Setting

variable (s : Setting M P H m b W B R δ)

theorem public_pos (s : Setting M P H m b W B R δ) : 0 < m * Fixed.q b :=
  Nat.mul_pos s.m_pos (Fixed.q_pos _)

/-- The stored upper word and the public starting residue. -/
def record (s : Setting M P H m b W B R δ) (z : ℕ → ℕ → β) (X n : ℕ) :
    Alphabet β m b :=
  (z X n, ⟨n % (m * Fixed.q b), Nat.mod_lt _ s.public_pos⟩)

theorem record_mod (s : Setting M P H m b W B R δ) (z : ℕ → ℕ → β) (X n) :
    (s.record z X n).2.val ≡ n [MOD m * Fixed.q b] := by
  simp [record, Nat.ModEq]

theorem D_dep (s : Setting M P H m b W B R δ) (c : Fixed.Choice b) :
    Depends (m * Fixed.q b) (trainD b W c) :=
  (((Depends.mark _).of_dvd ((d_dvd b c).trans (dvd_mul_left _ m))).mul
    (s.depends.of_dvd (dvd_mul_right _ _))).mul
    ((Fixed.U_dep b c).of_dvd (dvd_mul_left _ m))

theorem P_dep (s : Setting M P H m b W B R δ) (c : Fixed.Choice b) (p : ℕ) :
    Depends (p * (m * Fixed.q b)) (trainP b W p c) :=
  (((Depends.mark _).of_dvd (dvd_mul_right _ _)).mul
    (s.depends.of_dvd ((dvd_mul_right _ (Fixed.q b)).trans (dvd_mul_left _ p)))).mul
    ((Depends.mark _).of_dvd (((d_dvd b c).trans (dvd_mul_left _ m)).trans
      (dvd_mul_left _ p)))

theorem prime_public (s : Setting M P H m b W B R δ) (hp : p ∈ primes P) :
    p.Coprime (m * Fixed.q b) := by
  refine (s.prime_cop p hp).symm.mul_right ?_
  refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.prod_right fun q hq => ?_
  exact s.prime_suffix hp (mem_biUnion.mpr ⟨i, mem_univ _, hq⟩)

def query (s : Setting M P H m b W B R δ) (d : Alphabet β m b)
    (hp : p ∈ primes P) (v : ℕ) : ℕ :=
  (Nat.chineseRemainder (s.prime_public hp) (p - v % p) d.2.val).val

theorem query_mod (s : Setting M P H m b W B R δ) (z : ℕ → ℕ → β) (X n : ℕ)
    (hp : p ∈ primes P) (v : ℕ) (hv : p ∣ n+v) :
    s.query (s.record z X n) hp v ≡ n [MOD p * (m * Fixed.q b)] := by
  have he : p ∣ (p - v % p) + v := by
    rw [dvd_at_remainder, Nat.sub_add_cancel (Nat.mod_lt _ (mem_primes.mp hp).2.pos).le]
  have h : p - v % p ≡ n [MOD p] :=
    Nat.ModEq.add_right_cancel' v ((Nat.modEq_zero_iff_dvd.mpr he).trans
      (Nat.modEq_zero_iff_dvd.mpr hv).symm)
  have hs := (Nat.chineseRemainder (s.prime_public hp) (p - v % p)
    (s.record z X n).2.val).prop
  exact (Nat.modEq_and_modEq_iff_modEq_mul (s.prime_public hp)).mp
    ⟨hs.1.trans h, hs.2.trans (s.record_mod z X n)⟩

variable [Fintype α] [Nonempty α]

/-- The two lifted dictionaries. -/
def Dwords (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ) (c : Fixed.Choice b) :=
  liftWords (s.composite c).divisor (s.composite c).short A

def Pwords (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ) (hp : p ∈ primes P) :=
  liftWords (s.prime hp).divisor (s.prime hp).short A

/-- The fitted composite label and its block. -/
def Dletter (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (c : Fixed.Choice b) : α :=
  best (fun a => distance (trainD b W c) d.2.val (s.Dwords A c a) (U d.1))

def Dword (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (c : Fixed.Choice b) : Fin (P*H) → ℝ :=
  s.Dwords A c (s.Dletter A U d c)

def Dblock (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β) (c : Fixed.Choice b) : Block (P*H) :=
  fun X n => s.Dword A U (s.record z X n) c

variable [DecidableEq J]

def Pletter (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (hp : p ∈ primes P) (n : ℕ) : α :=
  best (fun a => objective (trainP b W p) n (s.Dword A U d) (s.Pwords A hp a))

def Pword (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (hp : p ∈ primes P) (n : ℕ) :
    Fin (P*H) → ℝ :=
  s.Pwords A hp (s.Pletter A U d hp n)

def Pblock (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β) (hp : p ∈ primes P) : Block (P*H) :=
  fun X n => s.Pword A U (s.record z X n) hp n

/-- This decoder uses only the record, the queried prime and the queried site. -/
def decode (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (p : ℕ) (v : Fin (P*H)) : ℝ :=
  if hp : p ∈ primes P then s.Pword A U d hp (s.query d hp v.val) v else 0

include s
variable {A : α → Fin H → ℝ} (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β)

theorem decodes (h : ∀ a i, |A a i| ≤ 1) :
    Combine.Decodes P H B W (s.record z) (s.decode A U) := by
  constructor
  · intro d p hp v
    rw [decode, dite_eq_left hp]
    exact lift_one h (s.prime hp).divisor (s.prime hp).short _ _
  refine ⟨fun d v => W (d.2.val + v.val), fun d v => ⟨s.nonneg _,s.bound _⟩, ?_⟩
  intro X n v
  exact s.depends _ _ (((s.record_mod z X n).of_dvd (dvd_mul_right _ _)).add_right _)

theorem decode_hit (A : α → Fin H → ℝ) (X n : ℕ)
    (hp : p ∈ primes P) (v : Fin (P*H)) (hv : p ∣ n+v.val) :
    s.decode A U (s.record z X n) p v = s.Pblock A U z hp X n v := by
  have he := s.query_mod z X n hp v.val hv
  let d := s.record z X n
  have hh (a) :
      objective (trainP b W p) (s.query d hp v.val) (s.Dword A U d) (s.Pwords A hp a) =
      objective (trainP b W p) n (s.Dword A U d) (s.Pwords A hp a) := by
    refine expect_congr rfl fun c _ => expect_congr rfl fun i _ => ?_
    exact congrArg (· * _) (s.P_dep c p _ _ (he.add_right i.val))
  rw [decode, dite_eq_left hp]
  unfold Pblock Pword Pletter
  rw [funext hh]

omit [DecidableEq J] in
theorem Dbest (A : α → Fin H → ℝ) (X n : ℕ) (c : Fixed.Choice b) (a : α) :
    distance (trainD b W c) n (s.Dblock A U z c X n) (U (z X n)) ≤
      distance (trainD b W c) n (s.Dwords A c a) (U (z X n)) := by
  have he (w : Fin (P*H) → ℝ) : distance (trainD b W c) n w (U (z X n)) =
      distance (trainD b W c) (s.record z X n).2.val w (U (z X n)) := by
    refine expect_congr rfl fun i _ => ?_
    exact congrArg (· * _) (s.D_dep c _ _ ((s.record_mod z X n).symm.add_right i.val))
  rw [he, he (s.Dwords A c a)]
  exact best_le (fun a => distance (trainD b W c) (s.record z X n).2.val
    (s.Dwords A c a) (U (z X n))) a

end Setting
end Chowla.Rows
end
end

-- Chowla.Rows.Weights
/-! # Bounds and identities for the reference weights -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (otherMark)
variable {J : Type*} [Fintype J] {M P H m p : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ : ℝ}

def maxWeight (P : ℕ) (B R : ℝ) : ℝ := B*(1 + R + 5*P)

/-- Lower measure after the choices inside a fixed suffix have been averaged. -/
def lowerW [DecidableEq J] (b : J → Bin) (W : ℕ → ℝ) (P n : ℕ) : ℝ :=
  W n * (1 + Fixed.A b n + Fixed.V b n + top P n)

def upperW (b : J → Bin) (W : ℕ → ℝ) (n : ℕ) : ℝ :=
  W n * Fixed.L b n

namespace Setting
variable (s : Setting M P H m b W B R δ)
include s

theorem cap_nonneg : 0 ≤ maxWeight P B R := by
  have := s.B_nonneg
  have := s.R_nonneg
  unfold maxWeight
  positivity

theorem fullD_mul (c : Fixed.Choice b) (n) :
    full W (Fixed.U b c) (top P) (Fixed.d b c*n) = full W (Fixed.U b c) (top P) n := by
  rw [full, s.Wd, s.separate.U_mul, (top_flags P).mul (fun _ h => (s.composite_prime c h).symm)]
  rfl

theorem fullD_bound (c : Fixed.Choice b) (n) :
    full W (Fixed.U b c) (top P) n ≤ maxWeight P B R := by
  have ht := top_nonneg P n
  have hu := Fixed.U_nonneg b c n
  refine mul_le_mul (s.bound n) ?_ (by positivity) s.B_nonneg
  linarith [(Fixed.U_le b c n).trans s.cap, top_le P n, Nat.cast_nonneg (α := ℝ) P]

theorem trainD_bdd (c : Fixed.Choice b) : Bdd fun _ n => trainD b W c n :=
  (s.composite c).tilt_bdd (s.U_aux c)

theorem trainD_nonneg (c : Fixed.Choice b) (n) : 0 ≤ trainD b W c n :=
  (s.composite c).tilt_nonneg (s.U_aux c) n

theorem trainP_bdd (hp : p ∈ primes P) (c : Fixed.Choice b) :
    Bdd fun _ n => trainP b W p c n :=
  (s.prime hp).mark_bdd.mul
    <| ((Depends.mark _).of_dvd ((d_dvd b c).trans s.suffix_dvd)).bdd

theorem trainP_nonneg (hp : p ∈ primes P) (c : Fixed.Choice b) (n) :
    0 ≤ trainP b W p c n := mul_nonneg ((s.prime hp).mark_nonneg _) (Erase.mark_nonneg _ _)

theorem errD_nonneg (c : Fixed.Choice b) {N : ℕ} {Y a : Block N} (u : Cut) (k : ℕ)
    (ha : One a) (hy : One Y) : 0 ≤ err u k (trainD b W c) a Y :=
  err_nonneg u k (s.trainD_bdd c) (s.trainD_nonneg c) ha hy

omit [NeZero M] s in
theorem prime_swap (c : Fixed.Choice b) (n) :
    (𝔼 p ∈ primes P, trainP b W p c n) = tilt (Fixed.d b c) W (top P) n := by
  unfold trainP tilt rowWeight top markMean
  rw [← expect_mul, ← expect_mul]
  ring

theorem W_bdd : Bdd fun _ n => W n := (s.depends.of_dvd s.base_dvd).bdd

theorem upper_bdd : Bdd fun _ n => upperW b W n :=
  s.W_bdd.mul ((Fixed.L_dep b).of_dvd s.suffix_dvd).bdd

theorem upper_nonneg (n) : 0 ≤ upperW b W n :=
  mul_nonneg (s.nonneg _) (Fixed.L_nonneg _ _)

variable [DecidableEq J]

theorem fullP_mul (hp : p ∈ primes P) (n) :
    full W (Fixed.V b) (otherMark P p) (p*n) = full W (Fixed.V b) (otherMark P p) n := by
  have hc (r) (hr : r ∈ (primes P).erase p) : r.Coprime p :=
    (Nat.coprime_primes (mem_primes.mp (mem_of_mem_erase hr)).2 (mem_primes.mp hp).2).mpr
      (mem_erase.mp hr).1
  rw [full, s.Wp p hp, s.separate.V_flags.mul (fun _ h => (s.prime_suffix hp h).symm),
    (other_flags P p).mul hc]
  rfl

theorem V_le (n) : Fixed.V b n ≤ 3*(P:ℝ) := by
  unfold Fixed.V
  refine (expect_le_expect (g := fun _ => (3:ℝ)*P) ?_).trans_eq (Fintype.expect_const _)
  intro c _
  unfold Erase.mark
  split
  · exact_mod_cast s.hi c
  positivity

theorem fullP_bound (hp : p ∈ primes P) (n) :
    full W (Fixed.V b) (otherMark P p) n ≤ maxWeight P B R := by
  have ht := other_nonneg P p n
  have hv := (s.V_aux hp).nonneg n
  refine mul_le_mul (s.bound n) ?_ (by positivity) s.B_nonneg
  linarith only [s.V_le n, (other_le P p n).trans (top_le P n), s.R_nonneg]

omit [NeZero M] s in
theorem A_nonneg (n) : 0 ≤ Fixed.A b n :=
  expect_nonneg fun _ _ => Fixed.U_nonneg _ _ _

theorem V_nonneg (n) : 0 ≤ Fixed.V b n :=
  (s.separate.V_density s.suffix_dvd).nonneg n

theorem lower_bdd : Bdd fun _ n => lowerW b W P n := by
  have hA := bdd_expect univ (fun c _ n => Fixed.U b c n)
    (fun c _ => (s.U_aux c).depends.bdd)
  have hV := ((s.separate.V_density s.suffix_dvd).depends.of_dvd s.suffix_dvd).bdd
  have ht := (top_flags P).depends s.prime_dvd
  exact s.W_bdd.mul ((((bdd_const 1).add hA).add hV).add ht.bdd)

theorem lower_nonneg (n) : 0 ≤ lowerW b W P n :=
  mul_nonneg (s.nonneg _) (add_nonneg (add_nonneg
    (add_nonneg zero_le_one (A_nonneg (b := b) n)) (s.V_nonneg n)) (top_nonneg _ _))

theorem lowerD (n) :
    (𝔼 c, full W (Fixed.U b c) (top P) n) ≤ lowerW b W P n := by
  simp only [full, ← mul_expect, expect_add_distrib, Fintype.expect_const]
  unfold lowerW Fixed.A
  exact mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_right (s.V_nonneg n)) le_rfl)
    (s.nonneg n)

theorem lowerP (p n) : full W (Fixed.V b) (otherMark P p) n ≤ lowerW b W P n := by
  refine mul_le_mul_of_nonneg_left ?_ (s.nonneg n)
  linarith only [A_nonneg (b := b) n, other_le P p n]

theorem upperD (n) :
    (𝔼 c, trainD b W c n) = upperW b W n := by
  rw [upperW, s.separate.L_eq, mul_expect]
  refine expect_congr rfl fun c _ => ?_
  unfold trainD tilt rowWeight
  ring

omit [NeZero M] s in
theorem trainP_avg (p n) : (𝔼 c, trainP b W p c n) = tilt p W (Fixed.V b) n := by
  unfold trainP tilt Fixed.V
  rw [mul_expect]

end Setting
end Chowla.Rows
end
end

-- Chowla.Rows.Fits
/-! # The fitted composite and prime rows -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (otherMark)

variable {J α β : Type*} [Fintype J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P*H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s ha

theorem one_D (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β) (c : Fixed.Choice b) :
    One (s.Dblock A U z c) :=
  fun _ _ _ => lift_one ha (s.composite c).divisor (s.composite c).short _ _

include hu in
theorem train_composite (u : Cut) (k : ℕ) (hy : UnitBound Y) (c : Fixed.Choice b) :
    err u k (trainD b W c) (s.Dblock A U z c)
        (pull (s.composite c).divisor (s.composite c).short (select A a)) ≤
      8 * err u k (trainD b W c)
        (pull (s.composite c).divisor (s.composite c).short (select A a)) (view (P*H) Y) +
      8 * err u k (trainD b W c) (view (P*H) Y) (select U z) := by
  have h := train u k (β := Unit) (Ω := fun _ => trainD b W c)
    (W := trainD b W c) (Q := fun _ => select U z)
    (fun _ => s.trainD_bdd c) (fun _ => s.trainD_nonneg c)
    (fun _ => Fintype.expect_const _) (s.one_D ha U z c)
    (one_pull (s.composite c).divisor (s.composite c).short (one_select ha a))
    (fun _ => one_select hu z) (one_view hy (P*H))
  simp only [objective, Fintype.expect_const] at h
  exact h fun X n => s.Dbest U z A X n c (a X (origin (Fixed.d b c) n))

include hu in
theorem composite_fit (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ) (c : Fixed.Choice b)
    (hkl : k ≤ Fixed.d b c*l) (hl : Fixed.d b c*l ≤ F) :
    err u k (out (Fixed.d b c) W (top P)) (s.Dblock A U z c) (view (P*H) Y) ≤
      32 * (6 * (Fixed.d b c:ℝ) * (err u l (full W (Fixed.U b c) (top P))
        (select A a) (view H Y) + maxWeight P B R * (4*τ)) +
        err u k (trainD b W c) (view (P*H) Y) (select U z)) + 138*k*δ :=
  (s.composite c).fit (s.U_aux c) (s.top_aux c) hr hc ha
    (fun X n => s.Dletter A U (s.record z X n) c) a hy hkl hl
    (s.fullD_mul c) s.cap_nonneg (s.fullD_bound c)
    (s.train_composite ha hu a z u k hy.bound c)

variable [DecidableEq J]

theorem one_P (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β) (hp : p ∈ primes P) :
    One (s.Pblock A U z hp) :=
  fun _ _ _ => lift_one ha (s.prime hp).divisor (s.prime hp).short _ _

theorem train_prime (U : β → Fin (P*H) → ℝ) (u : Cut) (k : ℕ) (hy : UnitBound Y)
    (hp : p ∈ primes P) :
    err u k (tilt p W (Fixed.V b)) (s.Pblock A U z hp)
        (pull (s.prime hp).divisor (s.prime hp).short (select A a)) ≤
      8 * err u k (tilt p W (Fixed.V b))
        (pull (s.prime hp).divisor (s.prime hp).short (select A a)) (view (P*H) Y) +
      8 * (𝔼 c, err u k (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c)) := by
  refine train u k (s.trainP_bdd hp) (s.trainP_nonneg hp) (trainP_avg p)
    (s.one_P ha U z hp)
    (one_pull (s.prime hp).divisor (s.prime hp).short (one_select ha a))
    (s.one_D ha U z) (one_view hy (P*H)) ?_
  intro X n
  exact best_le (fun j => objective (trainP b W p) n (s.Dword A U (s.record z X n))
    (s.Pwords A hp j)) (a X (origin p n))

theorem prime_fit (U : β → Fin (P*H) → ℝ) (hy : Fit u F Y τ)
    (hr : Rate B R δ D t) (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ)
    (hp : p ∈ primes P) (hkl : k ≤ p*l) (hl : p*l ≤ F) :
    err u k (out p W (otherMark P p)) (s.Pblock A U z hp) (view (P*H) Y) ≤
      32 * (6 * (p:ℝ) * (err u l (full W (Fixed.V b) (otherMark P p))
        (select A a) (view H Y) + maxWeight P B R * (4*τ)) +
        (𝔼 c, err u k (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c))) + 138*k*δ :=
  (s.prime hp).fit (s.V_aux hp) (s.other_aux hp) hr hc ha
    (fun X n => s.Pletter A U (s.record z X n) hp n) a hy hkl hl
    (s.fullP_mul hp) s.cap_nonneg (s.fullP_bound hp)
    (s.train_prime ha a z U u k hy.bound hp)

end Setting
end Chowla.Rows
end
end

-- Chowla.Rows.Insert
/-! # Inserting the top prime by averaging the composite rows -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

/-- The cost of one fitting operation, before time normalization. -/
def charge (P k : ℕ) (δ E₀ E₁ : ℝ) : ℝ :=
  32 * (18 * P * E₀ + E₁) + 138*k*δ

theorem charge_mono {P k : ℕ} {δ a b x y : ℝ} (ha : a ≤ b) (hx : x ≤ y) :
    charge P k δ a x ≤ charge P k δ b y :=
  (add_le_add) (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) hx) (by norm_num)) le_rfl

theorem charge_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (P k : ℕ) (δ : ℝ)
    (a b : ι → ℝ) :
    (𝔼 i ∈ s, charge P k δ (a i) (b i)) =
      charge P k δ (𝔼 i ∈ s, a i) (𝔼 i ∈ s, b i) := by
  simp only [charge, expect_add_distrib, ← mul_expect, expect_const hs]

theorem charge_limit {P e k : ℕ} {x : ℝ} (he : e ≤ 3*P) (hx : 0 ≤ x) (δ y : ℝ) :
    32 * (6 * (e:ℝ) * x + y) + 138*k*δ ≤ charge P k δ x y := by
  have hh : (e:ℝ) ≤ 3*P := by exact_mod_cast he
  unfold charge
  linarith only [mul_le_mul_of_nonneg_right hh hx]

variable {J α β : Type*} [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P*H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s

theorem lowerD_err (u : Cut) (l : ℕ) {a Y : Block H} (ha : One a) (hy : One Y) :
    (𝔼 c, err u l (full W (Fixed.U b c) (top P)) a Y) ≤ err u l (lowerW b W P) a Y := by
  have hh (c : Fixed.Choice b) (_ : c ∈ univ) :=
    (s.composite c).full_bdd (s.U_aux c) (s.top_aux c)
  have hm := bdd_expect univ (fun c _ n => full W (Fixed.U b c) (top P) n) hh
  rw [← err_avg u l (Ω := fun c => full W (Fixed.U b c) (top P)) (fun c => hh c (mem_univ c))
    ha hy]
  exact err_mono u l hm s.lower_bdd ha hy s.lowerD

theorem upperD_err (u : Cut) (k : ℕ) {a Y : Block (P*H)} (ha : One a) (hy : One Y) :
    (𝔼 c, err u k (trainD b W c) Y a) = err u k (upperW b W) a Y := by
  rw [← err_avg u k s.trainD_bdd hy ha, funext s.upperD, err_comm]

omit [DecidableEq J] in
theorem swapped_err (u : Cut) (k : ℕ) (c : Fixed.Choice b)
    {a Y : Block (P*H)} (ha : One a) (hy : One Y) :
    (𝔼 p ∈ primes P, err u k (trainP b W p c) Y a) ≤
      err u k (out (Fixed.d b c) W (top P)) a Y := by
  rw [← err_average_over u k (primes P) (Ω := fun p => trainP b W p c)
    (fun _ h => s.trainP_bdd h c) hy ha, funext (prime_swap (W := W) (P := P) c),
    err_comm u k _ Y a, (s.composite c).err_out (s.top_aux c) u k ha hy]
  exact le_add_of_nonneg_left <| err_nonneg u k (s.composite c).mark_bdd
    (s.composite c).mark_nonneg ha hy

include ha hu in
theorem insert_prime (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ)
    (hkl : k ≤ P*l) (hl : 3*P*l ≤ F) :
    (𝔼 p ∈ primes P, 𝔼 c, err u k (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c)) ≤
      charge P k δ
        (err u l (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ))
        (err u k (upperW b W) (select U z) (view (P*H) Y)) := by
  let X (c : Fixed.Choice b) := err u l (full W (Fixed.U b c) (top P)) (select A a)
    (view H Y) + maxWeight P B R * (4*τ)
  let Z (c : Fixed.Choice b) := err u k (trainD b W c) (view (P*H) Y) (select U z)
  have hx (c) : 0 ≤ X c :=
    (add_nonneg) (err_nonneg u l ((s.composite c).full_bdd (s.U_aux c) (s.top_aux c))
      ((s.composite c).full_nonneg (s.U_aux c) (s.top_aux c))
      (one_select ha a) (one_view hy.bound H))
      (mul_nonneg s.cap_nonneg (mul_nonneg (by norm_num) hy.nonneg))
  rw [expect_comm]
  refine le_trans (b := 𝔼 c, charge P k δ (X c) (Z c)) ?_ ?_
  · refine expect_le_expect fun c _ => ?_
    refine (s.swapped_err u k c (s.one_D ha U z c) (one_view hy.bound _)).trans ?_
    refine (s.composite_fit ha hu a z hy hr hc c
      (hkl.trans (Nat.mul_le_mul_right _ (s.lo c)))
      ((Nat.mul_le_mul_right _ (s.hi c)).trans hl)).trans ?_
    exact charge_limit (s.hi c) (hx c) _ _
  rw [charge_avg univ univ_nonempty]
  unfold X Z
  rw [expect_add_distrib, Fintype.expect_const,
    s.upperD_err u k (one_select hu z) (one_view hy.bound _)]
  exact charge_mono (add_le_add (s.lowerD_err u l (one_select ha a)
    (one_view hy.bound _)) le_rfl) le_rfl

end Setting
end Chowla.Rows
end
end

-- Chowla.Rows.Before
/-! # Fitting the prime rows on the common public record -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (before otherMark)

variable {J α β : Type*} [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P*H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s
theorem decode_err (U : β → Fin (P*H) → ℝ) (u : Cut) (k : ℕ)
    (hp : p ∈ primes P) (Y : Obs) :
    err u k (out p W (otherMark P p))
      (fun X n => s.decode A U (s.record z X n) p) (view (P*H) Y) =
      err u k (out p W (otherMark P p)) (s.Pblock A U z hp) (view (P*H) Y) := by
  refine I_congr u k fun X n _ _ => expect_congr rfl fun v _ => ?_
  by_cases h : p ∣ n + v.val
  · simp only [s.decode_hit U z A X n hp v h]
  simp [out, rowWeight, Erase.mark, h]

include ha

theorem before_eq (U : β → Fin (P*H) → ℝ) (u : Cut) (T : ℕ) (hy : UnitBound Y) :
    before u T P H W (s.record z) (s.decode A U) Y =
    1 / (T*P:ℝ) * (𝔼 p ∈ primes P, err u (T*P*32) (out p W (otherMark P p))
      (fun X n => s.decode A U (s.record z X n) p) (view (P*H) Y)) := by
  have hd := s.decodes U z ha
  unfold before
  congr 1
  refine I_expect u (T*P*32) (primes P)
    (fun p X n => distance (out p W (otherMark P p)) n
      (s.decode A U (s.record z X n) p) (view (P*H) Y X n)) ?_
  intro p hp
  exact bdd_distance ((s.prime hp).out_bdd (s.other_aux hp))
    (a := fun X n => s.decode A U (s.record z X n) p)
    (fun _ _ _ => hd.bound _ _ hp _) (one_view hy _)

theorem prime_one_err (U : β → Fin (P*H) → ℝ) (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ)
    (hkl : k ≤ P*l) (hl : 3*P*l ≤ F) (hp : p ∈ primes P) :
    err u k (out p W (otherMark P p))
      (fun X n => s.decode A U (s.record z X n) p) (view (P*H) Y) ≤
    charge P k δ
      (err u l (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ))
      (𝔼 c, err u k (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c)) := by
  rw [s.decode_err z U u k hp]
  have hp₁ := (mem_primes.mp hp).1.1
  have hp₂ : p ≤ 3*P := by have := (mem_primes.mp hp).1.2; omega
  have hW := (s.prime hp).full_bdd (s.V_aux hp) (s.other_aux hp)
  have hN := (s.prime hp).full_nonneg (s.V_aux hp) (s.other_aux hp)
  have hlo := one_select ha a
  have hv := one_view hy.bound H
  have h0 := add_nonneg (err_nonneg u l hW hN hlo hv)
    (mul_nonneg s.cap_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hy.nonneg))
  refine (s.prime_fit ha a z U hy hr hc hp
    (hkl.trans (Nat.mul_le_mul_right _ hp₁))
    ((Nat.mul_le_mul_right _ hp₂).trans hl)).trans ?_
  refine (charge_limit hp₂ h0 _ _).trans ?_
  exact charge_mono (add_le_add (err_mono u l hW s.lower_bdd hlo hv (s.lowerP p))
    le_rfl) le_rfl

include hu in
theorem before_raw {T : ℕ} (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ) (hl : 3*P*(T*128) ≤ F) :
    before u T P H W (s.record z) (s.decode A U) Y ≤
      (1/(T*P:ℝ)) * charge P (T*P*32) δ
        (err u (T*128) (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ))
        (charge P (T*P*32) δ
          (err u (T*128) (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ))
          (err u (T*P*32) (upperW b W) (select U z) (view (P*H) Y))) := by
  have hkl : T*P*32 ≤ P*(T*128) := by
    rw [Nat.mul_comm T P, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [s.before_eq ha z U u T hy.bound]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let X := err u (T*128) (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ)
  let E (p) := 𝔼 c, err u (T*P*32) (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c)
  refine le_trans (b := 𝔼 p ∈ primes P, charge P (T*P*32) δ X (E p)) ?_ ?_
  · exact expect_le_expect (fun _ hp => s.prime_one_err ha a z U hy hr hc hkl hl hp)
  rw [charge_avg _ s.band, expect_const s.band]
  exact charge_mono le_rfl (s.insert_prime ha hu a z hy hr hc hkl hl)

end Setting
end Chowla.Rows
end
end
