import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C019Sample
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C021Gram
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C024Ladder

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Waves.Scheme
/-! # A family of waves on integer arguments -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

/-- The uncut orbits are closed under positive integral affine restriction. -/
structure Source where
  tests : Set (ℤ → ℂ)
  zero : (0 : ℤ → ℂ) ∈ tests
  bound {a} : a ∈ tests → ∀ n, ‖a n‖ ≤ 1
  affine {a} (u : ℤ) (p : ℕ) : 0 < p → a ∈ tests →
    (fun n => a (u+p*n)) ∈ tests

namespace Source

variable (A : Source)

/-- Include unit phases and every interval cut. -/
def Piece (a : ℤ → ℂ) : Prop :=
  ∃ w ∈ A.tests, ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ I : Set ℤ, I.OrdConnected ∧
    ∀ n, a n = if n ∈ I then c * w n else 0

theorem mem_piece {A : Source} {a : ℤ → ℂ} (ha : a ∈ A.tests) : A.Piece a :=
  ⟨a, ha, 1, norm_one, Set.univ, Set.ordConnected_univ, fun n => by simp⟩

theorem Piece.phase {A : Source} {a : ℤ → ℂ} (h : A.Piece a)
    {z : ℂ} (hz : ‖z‖ = 1) : A.Piece fun n => z * a n := by
  obtain ⟨w,hw,c,hc,I,hI,h⟩ := h
  refine ⟨w,hw,z*c,by rw [norm_mul,hz,hc,one_mul],I,hI,fun n => ?_⟩
  dsimp only
  rw [h, mul_ite, mul_zero, mul_assoc]

def integer : IntegerWaves where
  atoms := {a | A.Piece a}
  zero := mem_piece A.zero
  neg := by
    intro a ha
    change A.Piece (fun n => -a n)
    simpa using Piece.phase ha (z := -1) (by simp)
  affine := by
    rintro a u p hp ⟨w,hw,c,hc,I,hI,h⟩
    have hm : Monotone (fun n : ℤ => u + p*n) := by
      intro x y hxy
      exact add_le_add_right (mul_le_mul_of_nonneg_left hxy (Int.natCast_nonneg p)) _
    exact ⟨_, A.affine u p hp hw,c,hc,_,hI.preimage_mono hm,fun n => h _⟩
  restrict := by
    rintro a l u ⟨w,hw,c,hc,I,hI,h⟩
    refine ⟨w,hw,c,hc, Set.Ioc l u ∩ I, Set.ordConnected_Ioc.inter hI,fun n => ?_⟩
    dsimp only
    rw [h, Set.mem_inter_iff, Set.mem_Ioc]
    split_ifs <;> grind
  bound := by
    rintro a ⟨w,hw,c,hc,I,hI,h⟩ n
    rw [h]
    split
    · rw [norm_mul, hc, one_mul]
      exact A.bound hw n
    simp

def system : Waves := A.integer.toWaves

theorem relative : Relative A.system := A.integer.relative

theorem mem_system {a : ℤ → ℂ} (ha : A.Piece a) :
    (fun n : ℕ => a n) ∈ A.system.atoms := ⟨a,ha,rfl⟩

theorem plant {a : ℤ → ℂ} (ha : a ∈ A.tests)
    {c : ℂ} (hc : ‖c‖ = 1) (x H : ℕ) :
    Raise.plant x H (fun i : ℕ => c * a i) ∈ A.system.atoms :=
  A.relative.plant_mem _ _ (A.mem_system ((mem_piece ha).phase hc))

end Source
end Chowla.Wave
end
end

-- Chowla.Waves.Moving
/-! # Averaging over the start of a block -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

variable {W : Waves} {H X : ℕ} {a : Word}

private theorem scaled_sum {ι : Type*} (s : Finset ι) (F : ι → Word)
    (h : ∀ i ∈ s, F i ∈ W.atoms) : W.Scaled s.card (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Waves.Scaled.zero W 0)
  | @insert x s hx ih =>
    rw [sum_insert hx, card_insert_of_notMem hx, Nat.cast_succ, add_comm (s.card:ℝ)]
    exact (Waves.Scaled.atom (h x (mem_insert_self ..))).add
      (ih fun i hi => h _ (mem_insert_of_mem hi)) zero_le_one (Nat.cast_nonneg _)

def bunch (S : Finset ℕ) (H : ℕ) (w : ℕ → Word) : Word :=
  ∑ x ∈ S, plant x H (w x)

theorem bunch_apply (S : Finset ℕ) (H : ℕ) (w : ℕ → Word) (n : ℕ) :
    bunch S H w n = ∑ x ∈ S, plant x H (w x) n := by
  simp [bunch, Finset.sum_apply]

/-- At most 2H starts can affect an aligned H-block. -/
theorem aligned_bunch (S : Finset ℕ) (H : ℕ) (w : ℕ → Word)
    (hw : ∀ x ∈ S, plant x H (w x) ∈ W.atoms) :
    W.Aligned H (2 * (H:ℝ)) (bunch S H w) where
  nonneg := by positivity
  at_zero := by simp [bunch_apply,plant]
  read i := by
    let T := S ∩ Ico (i*H-H) ((i+1)*H)
    have hT : T.card ≤ 2*H := by
      apply (card_le_card (inter_subset_right (s₁ := S) (s₂ := Ico (i*H-H) ((i+1)*H)))).trans
      rw [Nat.card_Ico, Nat.add_mul,one_mul]
      omega
    have hsub : T ⊆ S := inter_subset_left
    have he : cut (i*H) ((i+1)*H) (bunch S H w) =
        cut (i*H) ((i+1)*H) (bunch T H w) := by
      funext n
      unfold cut
      split
      · rename_i hn
        rw [bunch_apply, bunch_apply]
        symm
        refine sum_subset hsub fun x hx hx' => ?_
        simp only [T, mem_inter, hx, true_and, mem_Ico] at hx'
        exact ite_eq_right (by omega : ¬ (x < n ∧ n ≤ x+H))
      rfl
    rw [he]
    exact ((scaled_sum T (fun x => plant x H (w x))
      (fun x hx => hw x (hsub hx))).restrict _ _).mono (by positivity) (by exact_mod_cast hT)

/-- The arithmetic weight m is a sum of terminal interval cutoffs. -/
def timesIndex (N : ℕ) (a : Word) : Word := ∑ k ∈ range N, cut k N a

theorem timesIndex_apply {n N : ℕ} (hn : n ≤ N) (a : Word) :
    timesIndex N a n = n * a n := by
  rw [timesIndex, Finset.sum_apply]
  simp only [cut,hn,and_true,← sum_filter]
  have hf : (range N).filter (fun k => k < n) = range n := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [hf, sum_const, card_range, nsmul_eq_mul]

theorem timesIndex_zero {n N : ℕ} (hn : N < n) (a : Word) :
    timesIndex N a n = 0 := by
  simp [timesIndex, Finset.sum_apply, cut, not_le.mpr hn]

theorem aligned_timesIndex (N : ℕ) {K : ℝ} (h : W.Aligned H K a) :
    W.Aligned H (N*K) (timesIndex N a) := by
  simpa only [timesIndex, sum_const, card_range, nsmul_eq_mul] using
    (Waves.Aligned.sum (range N) (w := fun _ => K) (v := fun k => cut k N a)
      (fun k _ => h.cut_mem k _))

theorem ip_timesIndex (N : ℕ) (f a : Word) : ip f (timesIndex N a) =
    ∑ n ∈ Ioc 0 N, f n * conj (a n) := by
  rw [ip, tsum_eq_sum (s := Ioc 0 N)]
  · apply sum_congr rfl
    intro n hn
    obtain ⟨hn, hN⟩ := mem_Ioc.mp hn
    rw [timesIndex_apply hN, map_mul, map_natCast]
    have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  intro n hn
  by_cases h : n = 0
  · simp [h]
  rw [mem_Ioc] at hn
  simp [timesIndex_zero (by omega : N < n)]

theorem ip_bunch {N : ℕ} (S : Finset ℕ) (H : ℕ) (w : ℕ → Word)
    (hs : ∀ x ∈ S, x + H ≤ N) (f : Word) :
    ip f (timesIndex N (bunch S H w)) =
      ∑ x ∈ S, ∑ i : Fin H, f (x+i.val+1) * conj (w x i.val) := by
  simp only [ip_timesIndex, bunch_apply, map_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_subset (show Ioc x (x+H) ⊆ Ioc 0 N from Ioc_subset_Ioc (Nat.zero_le x) (hs x hx))]
  · symm
    refine sum_bij (fun i _ => x+i.val+1) ?_ ?_ ?_ ?_
    · intro i _
      rw [mem_Ioc]
      omega
    · intro i _ j _ hij
      exact Fin.ext (by omega)
    · intro n hn
      rw [mem_Ioc] at hn
      exact ⟨⟨n-x-1, by omega⟩, mem_univ _, by dsimp; omega⟩
    · intro i _
      simp [plant, show x+i.val+1 ≤ x+H by omega, show x+i.val+1-x-1 = i.val by omega]
  · intro n _ hn
    rw [mem_Ioc] at hn
    simp [plant,hn]

theorem moving_to_best (S : Finset ℕ) (hX : H ≤ X) (hH : 0 < H)
    (hs : ∀ x ∈ S, X ≤ x ∧ x < 2*X+1)
    (w : ℕ → Word) (hw : ∀ x ∈ S, plant x H (w x) ∈ W.atoms) (f : Word) :
    (∑ x ∈ S, ∑ i : Fin H, f (x+i.val+1) * conj (w x i.val)).re ≤
      6 * (X:ℝ) * H * best W f (3*X/2) H 1 := by
  let a := timesIndex (3*X) (bunch S H w)
  have ha : W.Aligned H (↑(3*X:ℕ) * (2 * (H:ℝ))) a :=
    aligned_timesIndex _ (aligned_bunch _ _ _ hw)
  have hwin : InWindow (3*(X:ℝ)/2) 1 a := by
    intro n hn
    have hN : n ≤ 3*X := le_of_not_gt fun h => hn (timesIndex_zero h _)
    have hlow : X < n := by
      by_contra! h
      apply hn
      rw [show a = timesIndex (3*X) (bunch S H w) from rfl, timesIndex_apply hN, bunch_apply]
      refine mul_eq_zero_of_right _ ?_
      apply sum_eq_zero
      intro x hx
      have := (hs x hx).1
      exact ite_eq_right (by omega : ¬ (x < n ∧ n ≤ x+H))
    rw [Real.rpow_one]
    have h1 : (X:ℝ) < n := by exact_mod_cast hlow
    have h2 : (n:ℝ) ≤ 3*X := by exact_mod_cast hN
    constructor <;> linarith
  have h := ip_le_cost_mul_best (f := f) hH hwin ha
  dsimp [a] at h
  rw [ip_bunch _ _ _ (fun x hx => by have := hs x hx; omega)] at h
  push_cast at h
  linarith only [h]

end Chowla.Wave
end
end

-- Chowla.Waves.Prefix
/-! # From aligned harmonic tests to ordinary maximal means -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law

theorem prefix_of_upper_half (g : ℕ → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, 2*X ≤ M → M ≤ 2*X+1 →
      (∑ x ∈ Ico X M, g x) ≤ K*X) :
    ∃ B : ℝ, ∀ M : ℕ, (∑ x ∈ range M, g x) ≤ B + K*M := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨∑ i ∈ range (2*N), |g i|, fun M => ?_⟩
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hm : M ≤ 2*N
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact (sum_le_sum fun i _ => le_abs_self _).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun _ _ _ => abs_nonneg _))
    let X := M/2
    have h1 := ih X (by unfold X; omega)
    have h2 := hN X (by unfold X; omega) M (by unfold X; omega) (by unfold X; omega)
    have h3 : 2*(X:ℝ) ≤ M := by exact_mod_cast (show 2*X ≤ M by unfold X; omega)
    rw [← sum_range_add_sum_Ico g (show X ≤ M by unfold X; omega)]
    linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 hk]

theorem I_of_upper_half (u : Cut) (b : ℕ) (G : ℕ → ℝ) (hG : Bdd (fun _ n => G n))
    {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, 2*X ≤ M → M ≤ 2*X+1 →
      (∑ x ∈ Ico X M, G (x+1)) ≤ K*X) :
    Law.I u b (fun _ n => G n) ≤ K*b := by
  obtain ⟨B,hB⟩ := prefix_of_upper_half (fun x => G (x+1)) hk h
  have hlim := ((tendsto_const_div_atTop_nhds_zero_nat B).mono_left u.large).add_const (K*b)
  rw [zero_add] at hlim
  refine le_of_tendsto_of_tendsto (tendsto_I u b hG) hlim ?_
  filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hx
  simp only [raw]
  refine (div_le_div_of_nonneg_right (hB (b*X)) (Nat.cast_nonneg X)).trans ?_
  push_cast
  have : 0 < (X:ℝ) := by exact_mod_cast hx
  field_simp
  exact le_of_eq (by ring)

/-- The arithmetic weight used at the detection scale. -/
def weighted (P : ℕ) : Word := fun n => ↑(markMean P 0 n * L n)

def scores {D : Type*} [Fintype D] [Nonempty D] (P : ℕ)
    (U : D → ℤ → ℂ) : ℕ → ℝ :=
  waveMax (fun d i => conj (U d (i:Fin P).val)) (markMean P) (fun _ n => L n) 0

variable {D : Type*} [Fintype D] [Nonempty D] {A : Source} {P : ℕ} {U : D → ℤ → ℂ}

theorem scores_realized (hU : ∀ d, U d ∈ A.tests) (x : ℕ) (P : ℕ) :
    ∃ w : Word, plant x P w ∈ A.system.atoms ∧
      ∑ i : Fin P, weighted P (x+i.val+1)*conj (w i.val) = (scores P U (x+1) : ℂ) := by
  let W : D → Fin P → ℂ := fun d i => conj (U d i.val)
  let a : Fin P → ℝ := waveWord (markMean P) (fun _ n => L n) 0 (x+1)
  let d := waveIndex W a
  let z := waveSum (W d) a
  refine ⟨_, A.plant (hU d) (c := conj (alignPhase z)) (by simp) x P, ?_⟩
  change _ = (‖z‖:ℂ)
  rw [← alignPhase_mul z]
  conv_rhs => arg 2; unfold z waveSum
  rw [Finset.mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  dsimp only [weighted, W, a, waveWord]
  rw [show x + i.val + 1 = x + 1 + i.val by omega, map_mul, starRingEnd_self_apply]
  ring

theorem scores_bdd (U : D → ℤ → ℂ) (P : ℕ) :
    Bdd fun _ n => scores P U n := by
  exact Bdd.waveMax (reads_markMean P).bdd unit_L.bdd (fun d (i:Fin P) => conj (U d i.val))

theorem scores_bound (hU : ∀ d, U d ∈ A.tests) (hP : 0 < P)
    (u : Cut) (b : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (hb : ∀ᶠ Z in atTop, best A.system (weighted P) Z P 1 ≤ ε) :
    Law.I u b (fun _ n => scores P U n) ≤ 6*ε*P*b := by
  refine I_of_upper_half _ _ _ (scores_bdd U P) (by positivity) ?_
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 hb
  choose w hw hval using (fun x => scores_realized hU x P)
  filter_upwards [eventually_ge_atTop P, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop Z)] with X hX hX'
  intro M h1 h2
  have hs : ∀ x ∈ Ico X M, X ≤ x ∧ x < 2*X+1 := by
    intro x hx
    exact ⟨(mem_Ico.mp hx).1, (mem_Ico.mp hx).2.trans_le h2⟩
  have h := moving_to_best (Ico X M) hX hP hs w (fun x _ => hw x) (weighted P)
  simp only [hval, ← Complex.ofReal_sum, Complex.ofReal_re] at h
  have hp : 0 ≤ (X:ℝ) := by positivity
  refine h.trans ((mul_le_mul_of_nonneg_left
    (hZ _ (by linarith : Z ≤ 3*(X:ℝ)/2)) (by positivity)).trans ?_)
  exact le_of_eq (by ring)

/-- Vanishing uniformly over lengths tending to infinity, after the time limit. -/
def MarkedDecay (A : Source) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℕ in atTop,
    ∀ᶠ Z : ℝ in atTop, best A.system (weighted P) Z P 1 ≤ ε

theorem MarkedDecay.maximal (h : MarkedDecay A) (u : Cut) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ P : ℕ in atTop,
    ∀ (d : ℕ) (U : Fin (d+1) → ℤ → ℂ), (∀ i, U i ∈ A.tests) →
      Law.I u (2*P) (fun _ n => scores P U n) ≤ η * P^2 := by
  filter_upwards [h (η/12) (by positivity), eventually_gt_atTop 0] with P hp hP
  intro d V hV
  refine (scores_bound hV hP u (2*P) (by positivity) hp).trans ?_
  push_cast
  exact le_of_eq (by ring)

end Chowla.Wave
end
end

-- Chowla.Waves.Energy
/-! # Controlling the weighted pairing by the unweighted energy -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Band Ladder

variable {H : ℕ} {S : Finset ℕ} {a : Word}

theorem primes_prime (p : ℕ) (hp : p ∈ primes H) : p.Prime := (mem_primes.mp hp).2

theorem divisor_mass (hs : Window S 256) (H : ℕ) :
    ∑ n ∈ S, markMean H 0 n / (n:ℝ) ≤ 9 := by
  simp only [markMean, expect_eq_sum_div_card]
  by_cases h : (primes H).Nonempty
  · have hc : 0 < ((primes H).card:ℝ) := by exact_mod_cast h.card_pos
    simp_rw [div_right_comm _ ((primes H).card:ℝ), ← sum_div]
    rw [div_le_iff₀ hc]
    simp_rw [sum_div]
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => (9:ℝ)) fun p hp => ?_).trans (by simp [mul_comm])
    have h₀ := (primes_prime _ hp).pos
    have hp' : 0 < (p:ℝ) := by exact_mod_cast h₀
    have h₁ := mul_le_mul_of_nonneg_left (window_multiples (j:=8) hs h₀) hp'.le
    rw [mul_div_cancel₀ _ hp'.ne',mul_sum] at h₁
    norm_num at h₁
    simpa [Erase.mark, ← mul_div_assoc, mul_ite] using h₁
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem mark_mean_le (h : (primes H).Nonempty) (n : ℕ) :
    markMean H 0 n ≤ 2 * mark (primes H) n := by
  have hc : 0 < ((primes H).card:ℝ) := by exact_mod_cast h.card_pos
  have hm := mass_pos primes_prime h
  have h₀ : (H:ℝ) * mass (primes H) ≤ (primes H).card := by
    rw [mass, mul_sum]
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun p hp => ?_).trans (by simp)
    have hp' : 0 < (p:ℝ) := by exact_mod_cast (primes_prime _ hp).pos
    rw [← mul_div_assoc,mul_one,div_le_one hp']
    exact_mod_cast (mem_primes.mp hp).1.1
  rw [markMean, expect_eq_sum_div_card, mark, div_le_iff₀ hc,
    ← mul_assoc, mul_sum, sum_mul]
  refine sum_le_sum fun p hp => ?_
  by_cases hd : p ∣ n
  · rw [Erase.mark, ite_eq_left hd, ite_eq_left hd, mul_one]
    have hu : (p:ℝ) ≤ 2 * H := by exact_mod_cast (mem_primes.mp hp).1.2.le
    refine hu.trans ?_
    field_simp
    linarith
  simp [Erase.mark,hd]

/-- The nonnegative weight has uniformly bounded first moment. -/
theorem weighted_cs (hs : Window S 256) (ha : ∀ n, n ∉ S → a n = 0) (H : ℕ) :
    ‖ip (weighted H) a‖^2 ≤
      9 * ∑ n ∈ S, markMean H 0 n * ‖a n‖^2 / (n:ℝ) := by
  have he : ip (weighted H) a = ∑ n ∈ S, (weighted H) n * conj (a n) / (n:ℂ) :=
    tsum_eq_sum fun n hn => by simp [ha n hn]
  rw [he]
  have hn (n) : 0 ≤ markMean H 0 n := markMean_nonneg _ _ _
  have hp n : 0 ≤ markMean H 0 n * ‖a n‖^2 / (n:ℝ) :=
    div_nonneg (mul_nonneg (hn n) (sq_nonneg _)) (Nat.cast_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun n _ => div_nonneg (hn n) (Nat.cast_nonneg n))
    (fun n _ => hp n) ?_).trans
    (mul_le_mul_of_nonneg_right (divisor_mass hs H) (sum_nonneg (fun n _ => hp n)))
  intro n _
  rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_conj,weighted,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn n)]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_L n) (hn n)) (norm_nonneg (a n))
  refine (pow_le_pow_left₀ (by have := hn n; positivity)
    (div_le_div_of_nonneg_right h (Nat.cast_nonneg n)) 2).trans (le_of_eq ?_)
  ring

def primeError (H : ℕ) : Word := fun n => (Gram.gap (primes H) n : ℂ)

theorem energy_change (ha : ∀ n, n ∉ S → a n = 0) (H : ℕ) :
    ∑ n ∈ S, mark (primes H) n * ‖a n‖^2 / (n:ℝ) =
      size a ^ 2 + (ip (primeError H) (Gram.product a a)).re := by
  rw [size_eq_sum ha, ip, tsum_eq_sum (s := S) (fun n hn => by
    simp [Gram.product,ha n hn]),Complex.re_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [term,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,Gram.product,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.conj_ofReal,primeError,
    ← Complex.ofReal_mul,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re]
  unfold Gram.gap
  ring

theorem weighted_norm {δ : ℝ} (hd : 0 < δ)
    (hs : Supported a 256) (hp : (primes H).Nonempty)
    (hsmall : ‖ip (primeError H) (Gram.product a a)‖ ≤ (δ/200)^2) :
    (ip (weighted H) a).re ≤ 10 * size a + δ/24 := by
  obtain ⟨s,h,ha⟩ := hs
  have hn := weighted_cs h ha H
  have hu : (∑ n ∈ s, markMean H 0 n * ‖a n‖^2 / (n:ℝ)) ≤
      2 * (∑ n ∈ s, mark (primes H) n * ‖a n‖^2 / (n:ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun n _ => ?_
    rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mark_mean_le hp n) (sq_nonneg _)) (Nat.cast_nonneg _)
  rw [energy_change ha] at hu
  have h₁ := (Complex.re_le_norm _).trans hsmall
  refine (Complex.re_le_norm _).trans ?_
  have h₂ := size_nonneg a
  nlinarith only [hn,hu,h₁,h₂,hd,mul_nonneg hd.le h₂,sq_nonneg (size a)]

end Chowla.Wave
end
end

-- Chowla.Gram.LawWeight
/-! # The outer mark in the ordinary-law problem

It uses an unweighted average of prime kernels, not the reciprocal-mass
normalization used in the auxiliary bands. Its first moment is exactly
one, and its diagonal variance costs at most twice the lower endpoint
divided by the number of primes.
-/

noncomputable section
noncomputable section
open Finset Function
open scoped BigOperators ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos dvd_modulus)
open Levels Levels.Band Levels.Harmonic
open Law (primes markMean markMean_nonneg mem_primes)

variable {H p q : ℕ}

def oldPeriod (H : ℕ) := modulus (primes H)

def oldBound (H : ℕ) : ℝ := 1 + 2*(H:ℝ)/(primes H).card

lemma old_prime (H p : ℕ) (hp : p ∈ primes H) : p.Prime := (mem_primes.mp hp).2

lemma old_pos (H : ℕ) : 0 < oldPeriod H := modulus_pos (old_prime H)

lemma old_periodic (H : ℕ) : Periodic (markMean H 0) (oldPeriod H) := by
  intro z
  simp only [markMean,expect_eq_sum_div_card]
  congr 1
  exact sum_congr rfl fun p h => by simp [Erase.mark, oldPeriod, ← Nat.dvd_add_iff_left (dvd_modulus h)]

lemma mark_as_hit (p z : ℕ) : Erase.mark p z = p * hit p z := by
  simp only [Erase.mark,hit]
  split <;> simp

lemma pm_kernel (hp : 0 < p) : periodMean p (Erase.mark p) = 1 := by
  have he : Erase.mark p = fun z => p * hit p z := funext (mark_as_hit p)
  rw [he,pm_mul,pm_hit hp,mul_one_div,div_self (by positivity)]

lemma kernel_periodic (p : ℕ) : Periodic (Erase.mark p) p := by
  intro n
  simp [Erase.mark]

lemma old_mean (hs : (primes H).Nonempty) : periodMean (oldPeriod H) (markMean H 0) = 1 := by
  have hc : 0 < (primes H).card := card_pos.mpr hs
  have hh (p : ℕ) (h : p ∈ primes H) : periodMean (oldPeriod H) (Erase.mark p) = 1 :=
    (pm_multiple (old_pos H) (dvd_modulus h) (kernel_periodic p)).trans
      (pm_kernel (old_prime H p h).pos)
  have he : markMean H 0 = fun z => (∑ p ∈ primes H, Erase.mark p z) *
      ((primes H).card:ℝ)⁻¹ := by
    funext z
    simp only [markMean,expect_eq_sum_div_card,div_eq_mul_inv]
  rw [he,pm_mul',pm_sum _ _ Erase.mark, sum_congr rfl hh, sum_const, nsmul_eq_mul,
    mul_one, mul_inv_cancel₀ (by positivity)]

private lemma old_pair (h : p ∈ primes H) (k : q ∈ primes H) :
    periodMean (oldPeriod H) (fun z => Erase.mark p z * Erase.mark q z) ≤
      1 + (if p = q then 2*(H:ℝ) else 0) := by
  have hp := old_prime H p h
  have hq := old_prime H q k
  by_cases he : p = q
  · subst q
    have heq : (fun z => Erase.mark p z * Erase.mark p z) =
        fun z => (p:ℝ) * Erase.mark p z := by
      funext z
      simp only [Erase.mark]
      split <;> simp
    rw [heq,pm_mul,pm_multiple (old_pos H) (dvd_modulus h) (kernel_periodic p),
      pm_kernel hp.pos,ite_eq_left rfl]
    have he : (p:ℝ) < 2*H := by exact_mod_cast (mem_primes.mp h).1.2
    linarith
  · have hc := (Nat.coprime_primes hp hq).mpr he
    have hd := hc.mul_dvd_of_dvd_of_dvd (dvd_modulus h) (dvd_modulus k)
    have hh : Periodic (fun z => Erase.mark p z * Erase.mark q z) (p*q) := by
      intro z
      simp only [Erase.mark, ← Nat.dvd_add_iff_left (dvd_mul_right p q),
        ← Nat.dvd_add_iff_left (dvd_mul_left q p)]
    rw [pm_multiple (old_pos H) hd hh, pm_independent hp.pos hq.pos hc
      (kernel_periodic p) (kernel_periodic q), pm_kernel hp.pos, pm_kernel hq.pos,
      ite_eq_right he,add_zero,one_mul]

lemma old_second (hs : (primes H).Nonempty) :
    periodMean (oldPeriod H) (fun z => markMean H 0 z ^ 2) ≤ oldBound H := by
  have hc : 0 < (primes H).card := card_pos.mpr hs
  have he (z : ℕ) : markMean H 0 z ^ 2 =
      (∑ p ∈ primes H, ∑ q ∈ primes H, Erase.mark p z * Erase.mark q z) *
        (((primes H).card:ℝ)⁻¹)^2 := by
    rw [markMean,expect_eq_sum_div_card, div_eq_mul_inv, mul_pow,sq (∑ _ ∈ _, _),sum_mul_sum]
  simp_rw [he]
  rw [pm_mul',pm_sum _ _ (fun p z => ∑ q ∈ primes H, Erase.mark p z * Erase.mark q z)]
  calc
    _ ≤ (∑ p ∈ primes H, ∑ q ∈ primes H, ((1:ℝ) +
        (if p = q then 2*(H:ℝ) else 0))) * (((primes H).card:ℝ)⁻¹)^2 := by
      refine mul_le_mul_of_nonneg_right (sum_le_sum fun p h => ?_) (sq_nonneg _)
      rw [pm_sum _ _ (fun q z => Erase.mark p z * Erase.mark q z)]
      exact sum_le_sum fun q k => old_pair h k
    _ = (((primes H).card:ℝ)^2 + (primes H).card * (2*(H:ℝ))) *
        (((primes H).card:ℝ)⁻¹)^2 := by
      simp only [sum_add_distrib]
      congr 2
      · simp [sq]
      · rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun p h => by simp [h]
    _ = _ := by unfold oldBound; field_simp

lemma old_harmonic {S : Finset ℕ} (hw : Window S 256) (hs : (primes H).Nonempty) :
    ∑ n ∈ S, markMean H 0 n / (n:ℝ) ≤ 9 := by
  have hc : 0 < (primes H).card := card_pos.mpr hs
  have h (p : ℕ) (hp : p ∈ primes H) :
      ∑ n ∈ S, Erase.mark p n / (n:ℝ) ≤ 9 := by
    have hpp := (old_prime H p hp).pos
    have hh := Ladder.window_multiples (j := 8) hw hpp
    have he : (∑ n ∈ S, Erase.mark p n / (n:ℝ)) =
        (p:ℝ) * ∑ n ∈ S, (if p ∣ n then (1:ℝ) else 0) / (n:ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun n _ => by rw [mark_as_hit,hit,mul_div_assoc]
    rw [he]
    refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq ?_
    rw [mul_div_cancel₀ _ (by positivity)]
    norm_num
  have he (n : ℕ) : markMean H 0 n / (n:ℝ) =
      (∑ p ∈ primes H, Erase.mark p n / (n:ℝ)) / (primes H).card := by
    rw [markMean,expect_eq_sum_div_card,div_right_comm,sum_div]
  simp_rw [he]
  rw [← sum_div,sum_comm,div_le_iff₀ (by positivity)]
  exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

end Chowla.Gram
end
end

-- Chowla.Gram.WeightedProduct
/-! # Weighted off-diagonal estimates on the shorter-prime scale

The old mark can stay in the Gram pairing. Its second moment is used
only for clipping. Keep the covering mesh separate from the entropy
parameter so the mesh may improve arbitrarily slowly.
-/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic
open Law (primes markMean markMean_nonneg)

variable {H h : ℕ} {P Q : Finset ℕ} {R ρ r : ℝ} {W : Waves} {d : ℕ}

/-- Product of the second centered mark and the old weight. -/
def oldGap (H : ℕ) (Q : Finset ℕ) (z : ℕ) := gap Q z * markMean H 0 z

lemma oldGap_periodic (H : ℕ) (Q : Finset ℕ) :
    Periodic (oldGap H Q) (modulus Q * oldPeriod H) := by
  have h₁ : Periodic (gap Q) (modulus Q * oldPeriod H) := by
    simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using (gap_periodic Q).nsmul (oldPeriod H)
  have h₂ : Periodic (markMean H 0) (modulus Q * oldPeriod H) := by
    simpa only [nsmul_eq_mul,Nat.cast_id] using (old_periodic H).nsmul (modulus Q)
  exact fun z => congrArg₂ (· * ·) (h₁ z) (h₂ z)

lemma oldGap_abs (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hH : (primes H).Nonempty) (hd : Disjoint Q (primes H)) :
    periodMean (modulus Q * oldPeriod H) (fun y => |oldGap H Q y|) ≤ 2 := by
  have he : (fun y => |oldGap H Q y|) = (fun y => |gap Q y| * markMean H 0 y) := by
    funext y
    rw [oldGap,abs_mul,abs_of_nonneg (markMean_nonneg H 0 _)]
  have hf : Periodic (fun y => |gap Q y|) (modulus Q) :=
    fun y => congrArg abs (gap_periodic Q y)
  rw [he,pm_independent (modulus_pos hq) (old_pos H)
    (coprime_moduli hq (old_prime H) hd) hf (old_periodic H),old_mean hH,mul_one]
  exact pm_gap_abs hq hs

lemma oldGap_sq (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hH : (primes H).Nonempty) (hd : Disjoint Q (primes H)) :
    periodMean (modulus Q * oldPeriod H) (fun y => (oldGap H Q y)^2) ≤
      oldBound H / mass Q := by
  have hf : Periodic (fun y => gap Q y ^ 2) (modulus Q) :=
    fun y => congrArg (· ^ 2) (gap_periodic Q y)
  have hg : Periodic (fun y => markMean H 0 y ^ 2) (oldPeriod H) :=
    fun y => congrArg (· ^ 2) (old_periodic H y)
  simp only [oldGap,mul_pow]
  rw [pm_independent (modulus_pos hq) (old_pos H)
    (coprime_moduli hq (old_prime H) hd) hf hg]
  exact (mul_le_mul (pm_gap_sq hq hs) (old_second hH)
    (pm_nonneg fun _ => sq_nonneg _) (by have := mass_pos hq hs; positivity)).trans_eq (by ring)

/-- Weighted diagonal, using the old mark just once. -/
lemma oldGap_diagonal (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hH : (primes H).Nonempty) (hd : Disjoint Q (primes H)) :
    periodMean (modulus Q * oldPeriod H) (fun y => gap Q y ^ 2 * markMean H 0 y) ≤
      1 / mass Q := by
  have hf : Periodic (fun y => gap Q y ^ 2) (modulus Q) :=
    fun y => congrArg (· ^ 2) (gap_periodic Q y)
  rw [pm_independent (modulus_pos hq) (old_pos H)
    (coprime_moduli hq (old_prime H) hd) hf (old_periodic H), old_mean hH, mul_one]
  exact pm_gap_sq hq hs

/-- The mesh may be fixed first and R subsequently taken as large as needed. -/
def LooseNet (W : Waves) (h : ℕ) (R ρ : ℝ) : Prop :=
  ∃ D : Finset Word, Net W h D ρ ∧ Real.log (4 * (D.card:ℝ)^2) ≤ R

lemma loose_price (hr : 1 ≤ R) (hd : Real.log (4 * (d:ℝ)) ≤ R) :
    blockPrice d (1/R^8) (2*ρ) (R^2) (R^2) 2 R ≤ 8/R + 8*ρ := by
  have h : 0 < R := zero_lt_one.trans_le hr
  unfold blockPrice rowPrice
  calc
    _ ≤ 2*R/R^2 + 4*R^2*(1/R^8)*(R^2)^2 + 2*(2*ρ*2 + R/R^2) := by gcongr
    _ = 4/R + 4/R^2 + 8*ρ := by field_simp; ring
    _ ≤ 8/R + 8*ρ := by
      gcongr
      field_simp
      linarith

lemma old_mass_le (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hm : oldBound H / mass Q ≤ R) : (mass Q)⁻¹ ≤ R := by
  have hh : 1 ≤ oldBound H := le_add_of_nonneg_right (by positivity)
  rw [← one_div]
  exact (div_le_div_of_nonneg_right hh (mass_pos hq hs).le).trans hm

theorem weighted_envelope (hn : LooseNet W h R ρ) (hh : 0 < h) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : oldBound H / mass P ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/(h:ℝ) ≤ 1/R^9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : oldBound H / mass Q ≤ R) (hd : Disjoint P Q)
    (hH : (primes H).Nonempty) (hd₁ : Disjoint P (primes H)) (hd₂ : Disjoint Q (primes H)) :
    HasEnvelope (products W) h (fun n => ((gap P n * oldGap H Q n:ℝ):ℂ))
      (modulus P * (modulus Q * oldPeriod H)) (8/R + 8*ρ) := by
  obtain ⟨D,hD,hcard⟩ := hn
  obtain ⟨E,he,hn'⟩ := hD.products
  have hpos : 0 < E.card := card_pos.mpr hn'.nonempty
  have hc : Real.log (4 * (E.card:ℝ)) ≤ R :=
    (Real.log_le_log (by positivity : (0:ℝ) < 4*E.card)
      (mul_le_mul_of_nonneg_left (show (E.card:ℝ) ≤ (D.card:ℝ)^2 by exact_mod_cast he)
        (by norm_num))).trans hcard
  have h : 0 < R := zero_lt_one.trans_le hr
  have ht : R^2 * (1/R^8 * R^2) ≤ 1 := by
    rw [show R^2 * (1/R^8 * R^2) = 1/R^4 by field_simp]
    exact div_le_self zero_le_one (one_le_pow₀ hr)
  exact (independent_envelope hn' hh hp hs (Nat.mul_pos (modulus_pos hq) (old_pos H))
    ((coprime_moduli hp hq hd).mul_right (coprime_moduli hp (old_prime H) hd₁))
    (oldGap_periodic H Q) (by positivity) (scale_row hr hp (old_mass_le hp hs hm) hl)
    (by positivity) (by positivity) ht (oldGap_abs hq hs' hH hd₂)
    ((oldGap_sq hq hs' hH hd₂).trans hm')).mono (loose_price hr hc)

end Chowla.Gram
end
end

-- Chowla.Gram.WeightedPair
/-! # The old mark as a density in the harmonic pairing -/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic
open Law (primes markMean markMean_nonneg)

variable {H h q : ℕ} {P Q : Finset ℕ} {X R ρ : ℝ} {W : Waves}
  {a b : Word}

lemma periodic_harmonic {g : ℕ → ℝ} (hq : 0 < q) (hx : (q:ℝ) ≤ X)
    (hg : Periodic g q) (hn : ∀ z, 0 ≤ g z) :
    (∑ n ∈ window X, harmonicWeight n * g n) ≤ 512 * periodMean q g := by
  have hh : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hX : 0 < X := by linarith
  have hsub : window X ⊆ range (⌈X*16⌉₊+1) := by
    intro n h
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Iic.mp (mem_filter.mp h).1))
  have hbound (n : ℕ) (h : n ∈ window X) : harmonicWeight n ≤ 16 / X := by
    have hn' := (window_bound hX).positive n h
    rw [harmonicWeight, ← one_div, div_le_div_iff₀ (by positivity) hX]
    linarith only [(mem_window.mp h).1]
  have hlen : (↑(⌈X*16⌉₊+1):ℝ)+q ≤ 32*X := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ X*16 by positivity)]
  calc
    _ ≤ ∑ n ∈ window X, 16 / X * g n :=
      sum_le_sum fun n h => mul_le_mul_of_nonneg_right (hbound n h) (hn n)
    _ ≤ ∑ n ∈ range (⌈X*16⌉₊+1), 16 / X * g n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => mul_nonneg (by positivity) (hn n))
    _ ≤ 16 / X * (32*X * periodMean q g) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((range_bound hq hg hn _).trans (mul_le_mul_of_nonneg_right hlen (pm_nonneg hn)))
        (by positivity)
    _ = _ := by field_simp; ring

def weightedMeasure (H n : ℕ) : ℝ := harmonicWeight n * markMean H 0 n

lemma weighted_nonneg (H n : ℕ) : 0 ≤ weightedMeasure H n :=
  mul_nonneg (harmonic_nonneg _) (markMean_nonneg H 0 n)

def signs : Word := fun n => (L n : ℂ)

/-- The paired vector has uniformly bounded norm even for a very
small reciprocal mass of the old band. -/
lemma signs_energy (hX : 0 < X) (hH : (primes H).Nonempty) :
    ∑ n ∈ window X, weightedMeasure H n * ‖signs n‖^2 ≤ 100 := by
  apply le_trans _ (le_trans (old_harmonic (window_bound hX) hH) (by norm_num))
  refine sum_le_sum fun n _ => ?_
  have hu : ‖signs n‖ ≤ 1 := by
    rw [signs,Complex.norm_real,Real.norm_eq_abs]
    exact Law.abs_L n
  apply (mul_le_of_le_one_right (weighted_nonneg H n)
    (pow_le_one₀ (norm_nonneg _) hu)).trans
  rw [weightedMeasure,harmonicWeight,← div_eq_inv_mul]

lemma weighted_pair (H : ℕ) (X : ℝ) (a : Word) :
    pair (window X) (weightedMeasure H) signs a =
      pair (window X) harmonicWeight (Wave.weighted H) a := by
  refine sum_congr rfl fun n _ => ?_
  simp only [signs, Wave.weighted, weightedMeasure,Complex.ofReal_mul]
  ring

lemma weighted_pair_two (H : ℕ) (P Q : Finset ℕ) (ha : InWindow X 4 a) :
    pair (window X) (weightedMeasure H) (timesGap P a) (timesGap Q b) =
      ip (fun n => ((gap P n * oldGap H Q n : ℝ):ℂ)) (product a b) := by
  rw [ip, tsum_eq_sum (s := window X) (fun n hn => by simp [product,on_window ha n hn])]
  refine sum_congr rfl fun n _ => ?_
  simp only [timesGap,weightedMeasure,harmonicWeight,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,product,oldGap]
  ring

lemma weighted_diagonal {w : ℝ} (hh : 0 < h) (hH : (primes H).Nonempty)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) (hd : Disjoint P (primes H))
    (hl : ((modulus P * oldPeriod H:ℕ):ℝ) ≤ X) (hw : w ≤ mass P)
    (ha : W.Aligned h 1 a) :
    w * ‖pair (window X) (weightedMeasure H) (timesGap P a) (timesGap P a)‖ ≤ 768 := by
  have hm := mass_pos hp hs
  let g (z : ℕ) := gap P z ^ 2 * markMean H 0 z
  have hper : Periodic g (modulus P * oldPeriod H) := by
    have h₁ : Periodic (gap P) (modulus P * oldPeriod H) := by
      simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using (gap_periodic P).nsmul (oldPeriod H)
    have h₂ : Periodic (markMean H 0) (modulus P * oldPeriod H) := by
      simpa only [nsmul_eq_mul,Nat.cast_id] using (old_periodic H).nsmul (modulus P)
    intro z
    simp only [g,h₁ z,h₂ z]
  have hsum := periodic_harmonic (Nat.mul_pos (modulus_pos hp) (old_pos H)) hl hper
    (fun z => mul_nonneg (sq_nonneg _) (markMean_nonneg H 0 z))
  apply le_trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  rw [norm_pair_self (fun n _ => weighted_nonneg H n)]
  have hh' (n : ℕ) : weightedMeasure H n * ‖timesGap P a n‖^2 ≤ harmonicWeight n * g n := by
    rw [timesGap,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (ha.bound hh n)))
      (weighted_nonneg H n)).trans
    unfold weightedMeasure g
    exact le_of_eq (by ring)
  calc
    _ ≤ mass P * (512 * periodMean (modulus P * oldPeriod H) g) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum (fun n _ => hh' n)).trans hsum) hm.le
    _ ≤ mass P * (512 * (1 / mass P)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (oldGap_diagonal hp hs hH hd) (by norm_num)) hm.le
    _ = 512 := by field_simp
    _ ≤ 768 := by norm_num

/-- Off-diagonal cost with a free approximation mesh. -/
def weightedPrice (R ρ : ℝ) : ℝ := 3072 * (8/R + 8*ρ)

lemma weighted_off (hn : LooseNet W (3*h) R ρ) (hh : 0 < h) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : oldBound H / mass P ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/((3*h:ℕ):ℝ) ≤ 1/R^9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : oldBound H / mass Q ≤ R) (hd : Disjoint P Q)
    (hH : (primes H).Nonempty) (hd₁ : Disjoint P (primes H)) (hd₂ : Disjoint Q (primes H))
    (hqX : ((modulus P * (modulus Q * oldPeriod H):ℕ):ℝ) ≤ X/32) (hX : 64*(h:ℝ) ≤ X)
    (h₁ : InWindow X 4 a) (ha : W.Aligned h 1 a) (hb : W.Aligned h 1 b) :
    ‖pair (window X) (weightedMeasure H) (timesGap P a) (timesGap Q b)‖ ≤
      weightedPrice R ρ := by
  rw [weighted_pair_two _ _ _ h₁]
  exact (weighted_envelope hn (by positivity) hr hp hs hm hl hq hs' hm' hd hH hd₁ hd₂).aligned
    hh (Nat.mul_pos (modulus_pos hp) (Nat.mul_pos (modulus_pos hq) (old_pos H))) hqX hX
    (product_window h₁ b) (product_aligned ha hb)

end Chowla.Gram
end
end

-- Chowla.Gram.Weighted
/-! # Simultaneous removal with the old prime weight in place

The reciprocal-mass condition includes the second moment of the old
mark. All periods are held fixed before passing to large centers.
-/

noncomputable section
noncomputable section
open Finset Function Filter

namespace Chowla.Gram
open Erase (modulus)
open Levels Levels.Band Levels.Harmonic
open Law (primes mem_primes)

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {P Q : ι → Finset ℕ}
  {W : Waves} {X Y R ρ ε : ℝ} {h k H : ℕ}

/-- Size hypotheses in the short-prime regime. -/
structure Auxiliary (s : Finset ι) (P : ι → Finset ℕ) (H : ℕ) (R : ℝ) : Prop where
  reciprocal : ∀ i ∈ s, oldBound H / mass (P i) ≤ R
  lower : ∀ i ∈ s, ∀ p ∈ P i, 3*R^9 ≤ (p:ℝ)
  upper : ∀ i ∈ s, ∀ p ∈ P i, p < H

/-- Covering hypotheses at the two lengths. -/
structure WeightedWindows (W : Waves) (H h k : ℕ) (R ρ : ℝ) : Prop where
  scale : 1 ≤ R
  length : 3*R^9 ≤ H
  first : H ≤ h
  second : H ≤ k
  net : LooseNet W (3*h) R ρ
  net' : LooseNet W (3*k) R ρ

lemma Auxiliary.separate (hp : Auxiliary s P H R) (i : ι) (hi : i ∈ s) :
    Disjoint (P i) (primes H) :=
  disjoint_left.mpr fun p h h' => (hp.upper i hi p h).not_ge (mem_primes.mp h').1.1

lemma Auxiliary.rows (hp : Auxiliary s P H R) (hr : 1 ≤ R)
    (hl : 3*R^9 ≤ H) (hh : H ≤ h) (i : ι) (hi : i ∈ s) :
    ∀ p ∈ P i, 2/(p:ℝ)+1/((3*h:ℕ):ℝ) ≤ 1/R^9 := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hpos : 0 < 3*R^9 := by positivity
  have hu : 3*R^9 ≤ ((3*h:ℕ):ℝ) := hl.trans (by exact_mod_cast (show H ≤ 3*h by omega))
  intro p hm
  apply (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hpos
    (hp.lower i hi p hm)) (one_div_le_one_div_of_le hpos hu)).trans
  exact le_of_eq (by field_simp; ring)

def Room (s : Finset ι) (P : ι → Finset ℕ) (H : ℕ) (X : ℝ) : Prop :=
  (∀ i ∈ s, ((modulus (P i) * oldPeriod H:ℕ):ℝ) ≤ X) ∧
  ∀ i ∈ s, ∀ j ∈ s,
    ((modulus (P i) * (modulus (P j) * oldPeriod H):ℕ):ℝ) ≤ X/32

lemma Room.mono (ha : Room s P H X) (h : X ≤ Y) : Room s P H Y :=
  ⟨fun i hi => (ha.1 i hi).trans h,
    fun i hi j hj => (ha.2 i hi j hj).trans (div_le_div_of_nonneg_right h (by norm_num))⟩

lemma eventually_room (s : Finset ι) (P : ι → Finset ℕ) (H : ℕ) :
    ∀ᶠ X : ℝ in atTop, Room s P H X := by
  unfold Room
  apply Eventually.and
  · exact (eventually_all_finset s).mpr fun i _ => eventually_ge_atTop _
  · refine (eventually_all_finset s).mpr fun i _ =>
      (eventually_all_finset s).mpr fun j _ => ?_
    filter_upwards [eventually_ge_atTop
      (((modulus (P i) * (modulus (P j) * oldPeriod H):ℕ):ℝ) * 32)] with X h
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<32)).mpr h

lemma weighted_control (hw : ∀ i ∈ s, 0 ≤ w i) (hp : Bands s P w)
    (hc : Auxiliary s P H R) (hr : 1 ≤ R) (hl : 3*R^9 ≤ H) (hh : H ≤ h)
    (hn : LooseNet W (3*h) R ρ) (hH : (primes H).Nonempty)
    (hx : 64*(h:ℝ) ≤ X) (hroom : Room s P H X) :
    Control s w ε (100 * (768 + weightedPrice R ρ * ∑ i ∈ s, w i))
      (fun i => Removes W (Wave.weighted H) (P i) X h ε) := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hh' : 0 < h := by
    have hH' : 0 < H := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 3*R^9) hl)
    exact hH'.trans_le hh
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hρ : 0 ≤ ρ := by obtain ⟨_,hnet,_⟩ := hn; exact hnet.nonneg
  have hδ : 0 ≤ weightedPrice R ρ := by unfold weightedPrice; positivity
  refine control_of_pair (Valid := fun i => Valid W (P i) X h) hw hδ
    (by norm_num) (by norm_num) (fun n _ => weighted_nonneg H n) (signs_energy hX hH) ?_ ?_ ?_
  · rintro i hi _ ⟨a,_,ha,rfl⟩
    exact weighted_diagonal hh' hH (hp.prime i hi) (hp.nonempty i hi) (hc.separate i hi)
      (hroom.1 i hi) (hp.weight i hi) ha
  · rintro i hi j hj hne _ _ ⟨a,wa,ha,rfl⟩ ⟨b,_,hb,rfl⟩
    exact weighted_off hn hh' hr (hp.prime i hi) (hp.nonempty i hi) (hc.reciprocal i hi)
      (hc.rows hr hl hh i hi) (hp.prime j hj) (hp.nonempty j hj) (hc.reciprocal j hj)
      (hp.disjoint hi hj hne) hH (hc.separate i hi) (hc.separate j hj)
      (hroom.2 i hi j hj) hx wa ha hb
  · intro i _
    obtain ⟨a,ha,hb⟩ := witness W (P i) X ε h (Wave.weighted H)
    exact ⟨a,ha,by rw [weighted_pair]; exact hb⟩

/-- Four simultaneous weighted removals for every sufficiently large
first center and all second centers at least as large. -/
theorem weightedFour (hw : ∀ i ∈ s, 0 ≤ w i) (he : 0 ≤ ε)
    (hp : Bands s P w) (hq : Bands s Q w)
    (hc : WeightedWindows W H h k R ρ) (hH : (primes H).Nonempty)
    (hl : Auxiliary s P H R) (hl' : Auxiliary s Q H R)
    (hb : 4 * (100 * (768 + weightedPrice R ρ * ∑ i ∈ s, w i)) < (∑ i ∈ s, w i) * ε^2) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X ≤ Y → ∃ i ∈ s,
      Removes W (Wave.weighted H) (P i) X h ε ∧
      Removes W (Wave.weighted H) (Q i) X h ε ∧
      Removes W (Wave.weighted H) (P i) Y k ε ∧
      Removes W (Wave.weighted H) (Q i) Y k ε := by
  filter_upwards [eventually_room s P H, eventually_room s Q H,
    eventually_ge_atTop (64*(h:ℝ)), eventually_ge_atTop (64*(k:ℝ))] with X hpX hqX hh hk
  intro Y hXY
  exact select_four hw he
    (weighted_control hw hp hl hc.scale hc.length hc.first hc.net hH hh hpX)
    (weighted_control hw hq hl' hc.scale hc.length hc.first hc.net hH hh hqX)
    (weighted_control hw hp hl hc.scale hc.length hc.second hc.net' hH
      (hk.trans hXY) (hpX.mono hXY))
    (weighted_control hw hq hl' hc.scale hc.length hc.second hc.net' hH
      (hk.trans hXY) (hqX.mono hXY)) hb

/-- A convenient sufficient condition on the total available mass and
the two tunable error parameters. -/
lemma weighted_budget {S : ℝ} (hS : 0 < S) (h₁ : 10^6 < S*ε^2)
    (h₂ : 10^8/R ≤ ε^2) (h₃ : 10^8*ρ ≤ ε^2) :
    4 * (100 * (768 + weightedPrice R ρ * S)) < S * ε^2 := by
  unfold weightedPrice
  have ha := mul_le_mul_of_nonneg_left h₂ hS.le
  have hb := mul_le_mul_of_nonneg_left h₃ hS.le
  simp only [div_eq_mul_inv] at ha ⊢
  linarith only [ha,hb,h₁]

end Chowla.Gram
end
end

-- Chowla.Gram.Choice
/-! # The selected prime bands for the weighted change of length -/

noncomputable section
noncomputable section
open Filter Finset

namespace Chowla.Gram
open Levels Levels.Band Levels.Harmonic Ladder
open Law (primes)
open Raise (Relative AtomNet)

/-- At each fixed mesh the logarithmic covering number grows at most
like some power of the logarithm of the block length. -/
structure PolyNet (W : Waves) : Prop where
  relative : Relative W
  cover : ∀ η : ℝ, 0 < η → ∃ A : ℕ,
    ∀ᶠ h : ℕ in atTop, AtomNet W h η (Real.log h ^ A)

/-- Selected bands for changing lengths from H to B*H through a
common upper length (C*B)*H. -/
structure Choice (W : Waves) (B H : ℕ) (X δ : ℝ) (L : ℕ) (κ : ℝ)
    (C : ℕ) (P Q : Finset ℕ) : Prop where
  base : 2 ≤ C
  large : Real.log H ^ L ≤ (C:ℝ)
  small : (↑(2*(C*B)):ℝ) ≤ (H:ℝ)^(1/100:ℝ)
  prime : ∀ p ∈ P, Nat.Prime p
  prime' : ∀ q ∈ Q, Nat.Prime q
  nonempty : P.Nonempty
  nonempty' : Q.Nonempty
  separate : Disjoint P Q
  range : ∀ p ∈ P, C*B < p ∧ (p:ℝ) < (↑(C*B):ℝ) * (2:ℝ)^(width δ)
  range' : ∀ q ∈ Q, C < q ∧ (q:ℝ) < (C:ℝ) * (2:ℝ)^(width δ)
  coprime : ∀ p ∈ P, p.Coprime ((C*B)*H)
  coprime' : ∀ q ∈ Q, q.Coprime ((C*B)*H)
  dense : ((primes (C*B)).card:ℝ) ≤ κ * P.card
  cap : ∀ p ∈ P, weight P p * (primes (C*B)).card ≤ κ
  count : (↑(C*B):ℝ) ≤ 8 * Real.log (↑(C*B):ℝ) * (primes (C*B)).card
  remove : Removes W (Wave.weighted H) P X H (goal δ)
  cross₁ : Removes W (Wave.weighted H) Q X H (goal δ)
  cross₂ : Removes W (Wave.weighted H) P ((B:ℝ)*X) (B*H) (goal δ)
  remove' : Removes W (Wave.weighted H) Q ((B:ℝ)*X) (B*H) (goal δ)

variable {W : Waves} {h : ℕ} {η R A : ℝ}

/-- The relative atom dictionary supplies the moving product dictionary. -/
lemma loose_of_atom (hw : Relative W) (hn : AtomNet W h η A) (hη : 0 ≤ η)
    (hR : Real.log 4 + 2*A ≤ R) : LooseNet W h R η := by
  obtain ⟨D,hd,hcard,hm,hclose⟩ := hn
  have hD : 0 < D.card := card_pos.mpr hd
  refine ⟨D, ⟨hd,hη,fun d hd v _ => W.bound (hm d hd) v,?_⟩,?_⟩
  · intro z a ha
    obtain ⟨d,hd,hc⟩ := hclose _ (hw.read_mem z ha)
    refine ⟨d,hd,fun v hv => ?_⟩
    rw [norm_sub_rev]
    exact hc v (mem_range.mp hv)
  · rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,Nat.cast_ofNat]
    linarith

lemma small_of_atom (hw : Relative W) (hn : AtomNet W h η A) (hη : 0 ≤ η)
    (hR : Real.log 4 + 2*A ≤ R) (he : η ≤ 1/R) : SmallNet W h R := by
  obtain ⟨D,hd,hc⟩ := loose_of_atom hw hn hη hR
  exact ⟨D,η,hd,he,hc⟩

end Chowla.Gram
end
end

-- Chowla.Waves.Short
/-! # Estimating the square of a lowered test -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Band Ladder

variable {H h : ℕ} {S P : Finset ℕ} {W : Waves} {a : Word} {X Y k δ : ℝ}

theorem lowered_center (hp : ∀ p ∈ P, p ≤ H) (hH : 0 < H)
    (hX : H * Y ≤ X) (ha : InWindow X 4 a) (hs : Supported (U P a) 256) :
    ∃ y, Y ≤ y ∧ InWindow y 4 (U P a) := by
  by_cases h : ∃ n, U P a n ≠ 0
  · let m := Nat.find h
    have hm : U P a m ≠ 0 := Nat.find_spec h
    obtain ⟨s,hw,hs⟩ := hs
    have mem (n) (hn : U P a n ≠ 0) : n ∈ s := by
      by_contra h'
      exact hn (hs n h')
    refine ⟨16 * (m:ℝ), ?_, ?_⟩
    · have h₁ : ∃ p ∈ P, a (p*m) ≠ 0 := by
        by_contra! hf
        exact hm (sum_eq_zero fun p hp => by rw [hf p hp, smul_zero])
      obtain ⟨p,hp',hv⟩ := h₁
      have hl := (ha _ hv).1
      norm_num at hl
      have hpH : (p:ℝ) ≤ H := by exact_mod_cast hp p hp'
      apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ) by positivity)
      linarith only [hX,hl,mul_le_mul_of_nonneg_right hpH (Nat.cast_nonneg (α := ℝ) m)]

    · intro n hn
      have hlow : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n from Nat.find_min' h hn)
      have hu : (n:ℝ) ≤ 256*m := by exact_mod_cast hw.ratio n (mem n hn) m (mem m hm)
      norm_num
      constructor <;> linarith
  · push Not at h
    exact ⟨Y, le_rfl, fun n hn => False.elim (hn (h n))⟩

theorem scale_product (a : Word) (k : ℝ) :
    Gram.product (k • a) (k • a) = (k^2) • Gram.product a a := by
  funext n
  simp only [Gram.product, Pi.smul_apply, Complex.real_smul, map_mul,Complex.conj_ofReal,
    Complex.ofReal_pow]
  ring

variable {R ρ : ℝ}

theorem prime_envelope (hR : 1 ≤ R) (hnet : Gram.LooseNet W (3*h) R ρ)
    (hh : 3*R^9 ≤ h) (hl : h ≤ H) (hp : (primes H).Nonempty)
    (hm : (mass (primes H))⁻¹ ≤ R) :
    Gram.HasEnvelope (Gram.products W) (3*h) (primeError H)
      (Erase.modulus (primes H)) (8/R + 8*ρ) := by
  obtain ⟨D,hD,hcard⟩ := hnet
  obtain ⟨E,he,hn⟩ := hD.products
  have hepos : 0 < E.card := card_pos.mpr hn.nonempty
  have hc : Real.log (4 * (E.card:ℝ)) ≤ R :=
    (Real.log_le_log (by positivity : (0:ℝ) < 4*E.card)
      (mul_le_mul_of_nonneg_left (show (E.card:ℝ) ≤ (D.card:ℝ)^2 by exact_mod_cast he)
        (by norm_num))).trans hcard
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have ht : R^2 * (1/R^8 * R^2) ≤ 1 := by
    rw [show R^2 * (1/R^8 * R^2) = 1/R^4 by field_simp]
    exact div_le_self zero_le_one (one_le_pow₀ hR)

  have hpos : 0 < h := by
    have hw : 0 < (h:ℝ) := lt_of_lt_of_le (by positivity) hh
    exact_mod_cast hw
  have hs := Gram.scale_row hR primes_prime hm
    (Gram.scale_large hR hh (fun p h => hl.trans (mem_primes.mp h).1.1))
  have h := (Gram.independent_envelope hn (by positivity) primes_prime hp
    (q := 1) (b := fun _ => 1) (by decide) (Nat.coprime_one_right _)
    (fun _ => rfl) (by positivity) hs (by positivity) (by positivity) ht
    (B := 2) (C := R) (by norm_num [Erase.periodMean]) (by simpa [Erase.periodMean] using hR)).mono
    (Gram.loose_price hR hc)
  simp only [mul_one] at h
  exact h

theorem weighted_energy (hR : 1 ≤ R) (hnet : Gram.LooseNet W (3*h) R ρ)
    (hh : 3*R^9 ≤ h) (hl : h ≤ H) (hp : (primes H).Nonempty)
    (hm : (mass (primes H))⁻¹ ≤ R) (hk : 0 < k)
    (hY : 64 * (h:ℝ) ≤ Y) (hq : 32 * (Erase.modulus (primes H):ℝ) ≤ Y)
    (ha : InWindow Y 4 a) (hw : W.Aligned h k a) :
    ‖ip (primeError H) (Gram.product a a)‖ ≤ k^2 * (3072 * (8/R + 8*ρ)) := by
  have he := prime_envelope hR hnet hh hl hp hm
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hr : 0 < h := by
    have : 0 < (h:ℝ) := lt_of_lt_of_le (by positivity) hh
    exact_mod_cast this
  have hunit := hw.scale (inv_nonneg.mpr hk.le)
  rw [inv_mul_cancel₀ hk.ne'] at hunit
  have hu := he.aligned hr (Erase.modulus_pos primes_prime) (by linarith) hY
    (Gram.product_window (ha.scale k⁻¹) _) (Gram.product_aligned hunit hunit)
  rw [scale_product,ip_real_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),inv_pow] at hu
  exact (inv_mul_le_iff₀ (by positivity : 0 < k^2)).mp hu

/-- These bounds involve the outer weight at H. The inner band P can be
chosen after the short length and the two lower centers are fixed. -/
structure ShortData (W : Waves) (H h : ℕ) (δ R ρ : ℝ) : Prop where
  delta : 0 < δ
  one : 1 ≤ R
  mesh_pos : 0 ≤ ρ
  mesh : Gram.LooseNet W (3*h) R ρ
  length : 3*R^9 ≤ h
  le : h ≤ H
  nonempty : (primes H).Nonempty
  inverse : (mass (primes H))⁻¹ ≤ R
  cost : (2*Real.exp (Real.sqrt (z δ)))^2 * (3072*(8/R + 8*ρ)) ≤ (δ/200)^2

theorem ShortData.bound (D : ShortData W H h δ R ρ) (hp : ∀ p ∈ P, p.Prime)
    (hne : P.Nonempty) (hs : ∀ p ∈ P, p*h ≤ H) (hX : H * Y ≤ X)
    (hY : 64 * (h:ℝ) ≤ Y) (hq : 32 * (Erase.modulus (primes H):ℝ) ≤ Y) :
    ∀ {a : Word} {k : ℝ}, 1 ≤ k → k ≤ Real.exp (Real.sqrt (z δ)) →
      InWindow X 4 a → W.Aligned H k a → Supported (U P a) 256 →
      (ip (weighted H) (U P a)).re ≤ 10 * size (U P a) + δ/24 := by
  intro a k hk hk' ha hc hu
  have hρ := D.mesh_pos
  have hr := D.one
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hh : 0 < h := by
    have : 0 < (h:ℝ) := lt_of_lt_of_le (by positivity) D.length
    exact_mod_cast this

  have hH := hh.trans_le D.le
  have hp' : ∀ p ∈ P, p ≤ H :=
    fun p h => (Nat.le_mul_of_pos_right p hh).trans (hs p h)
  obtain ⟨y,hy,hv⟩ := lowered_center hp' hH hX ha hu
  have hlow := hc.lower_two hH (fun p _ => weight_nonneg P p) (sum_weight hp hne)
    (fun p h => ⟨(hp p h).pos,hs p h⟩)
  rw [lowerAverage_band] at hlow
  have hk₀ := zero_lt_one.trans_le hk
  have he := weighted_energy D.one D.mesh D.length D.le D.nonempty D.inverse
    (show 0 < 2*k by positivity) (hY.trans hy) (hq.trans hy) hv hlow
  refine weighted_norm D.delta hu D.nonempty (he.trans (le_trans ?_ D.cost))
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hk' (by norm_num)) 2)
    (by positivity)

end Chowla.Wave
end
end

-- Chowla.Waves.Scales
/-! # The short length below the detection scale -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Band Ladder
open Real (log)

def root (H : ℕ) := (H:ℝ)^(1/100:ℝ)

def short (H : ℕ) := ⌊(root H)^20⌋₊

theorem root_tendsto : Tendsto root atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp tendsto_natCast_atTop_atTop

theorem root_pow (H : ℕ) : root H ^ 100 = (H:ℝ) := by
  rw [root,← Real.rpow_mul_natCast (Nat.cast_nonneg H)]
  norm_num

theorem root_log (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, 100*(log H)^A ≤ root H := by
  have h := (isLittleO_log_rpow_rpow_atTop (A:ℝ)
    (by norm_num : (0:ℝ) < 1/100)).def (by norm_num : (0:ℝ) < 1/100)
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually h] with H hH h'
  have hp : 0 ≤ log H := Real.log_nonneg (by exact_mod_cast hH)
  change ‖log H ^ (A:ℝ)‖ ≤ (1:ℝ)/100 * ‖root H‖ at h'
  have hr : 0 ≤ root H := by unfold root; positivity
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hr] at h'
  linarith

variable {W : Waves} {H : ℕ} {δ : ℝ}

theorem short_le (h : 4 ≤ root H) : root H * short H ≤ H := by
  have hr : 1 ≤ root H := by linarith
  have hp := zero_le_one.trans hr
  calc
    _ ≤ root H * (root H ^ 20) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hp
    _ = root H ^ 21 := (pow_succ' ..).symm
    _ ≤ root H ^ 100 := pow_le_pow_right₀ hr (by decide)
    _ = _ := root_pow H

theorem short_ge (h : 4 ≤ root H) : 3*root H^9 ≤ short H := by
  have hr : 1 ≤ root H := by linarith
  have hu : root H^10 ≤ root H^20 := pow_le_pow_right₀ hr (by decide)
  have h₁ := Nat.lt_floor_add_one (root H ^ 20)
  rw [pow_succ] at hu
  unfold short
  nlinarith only [hu,h₁,one_le_pow₀ (n:=9) hr,
    mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans hr) 9)]

theorem short_thrice_le (h : 4 ≤ root H) : 3*short H ≤ H := by
  have hl := (mul_le_mul_of_nonneg_right (show 3 ≤ root H by linarith)
    (Nat.cast_nonneg (α:=ℝ) (short H))).trans (short_le h)
  exact_mod_cast hl

theorem root_mass :
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ (mass (primes H))⁻¹ ≤ root H := by
  filter_upwards [Sieve.eventually_prime_count,root_log 1,eventually_ge_atTop 2]
    with H hcount hs hh
  have hH : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hl : 0 < log H := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hp : (primes H).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hcount
    simp at hcount
    omega
  have hm := mass_pos primes_prime hp
  have hb : ((primes H).card:ℝ) ≤ 2*H*mass (primes H) := by
    rw [mass, mul_sum]
    calc
      _ = ∑ _ ∈ primes H, (1:ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun p h => ?_
        have hv : 0 < (p:ℝ) := by exact_mod_cast (primes_prime _ h).pos
        rw [← mul_div_assoc,mul_one,one_le_div hv]
        exact_mod_cast (mem_primes.mp h).1.2.le

  refine ⟨hp, ?_⟩
  have h₀ := hcount.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [pow_one] at hs
  refine (show (mass (primes H))⁻¹ ≤ 16 * log H from ?_).trans (by linarith)
  rw [inv_le_iff_one_le_mul₀ hm]
  apply le_of_mul_le_mul_left _ hH
  linarith only [h₀]

theorem atom_short {ρ A : ℝ} (hr : 4 ≤ root H) (hw : AtomNet W H ρ A) :
    AtomNet W (3*short H) ρ A := by
  obtain ⟨D,hn,hd,hm,hc⟩ := hw
  refine ⟨D,hn,hd,hm,fun a ha => ?_⟩
  obtain ⟨d,h,h'⟩ := hc a ha
  exact ⟨d,h,fun i hi => h' i (hi.trans_le (short_thrice_le hr))⟩

theorem short_eventually (hnet : Gram.PolyNet W) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∃ ρ, ShortData W H (short H) δ (root H) ρ := by
  let K := 2 * Real.exp (Real.sqrt (z δ))
  let ρ := (δ/200)^2 / (K^2 * (3072 * 16))
  have hk : 0 < K := by unfold K; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨A,hA⟩ := hnet.cover ρ hρ
  filter_upwards [root_tendsto.eventually_ge_atTop 4,
    root_tendsto.eventually_ge_atTop (2*log 4),
    root_tendsto.eventually_ge_atTop (1/ρ),hA,root_log A,root_mass]
    with H hr h₁ h₂ h₃ h₄ h₅

  have hl := short_thrice_le hr
  have hn := Gram.loose_of_atom hnet.relative (atom_short hr h₃)
    hρ.le (by linarith : log 4+2*log H^A ≤ root H)
  refine ⟨ρ, hd,by linarith,hρ.le,hn, short_ge hr, by omega,h₅.1,h₅.2,?_⟩
  have hpos : 0 < root H := by linarith
  have hi : 8/root H ≤ 8*ρ := by
    rw [div_le_iff₀ hpos]
    linarith only [(div_le_iff₀ hρ).mp h₂]
  change K^2 * (3072*(8/root H + 8*ρ)) ≤ _
  calc
    _ ≤ K^2 * (3072*(8*ρ + 8*ρ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add_left hi _) (by norm_num)) (sq_nonneg _)
    _ = (δ/200)^2 := by unfold ρ; field_simp; ring

end Chowla.Wave
end
end

-- Chowla.Waves.Exit
/-! # Removing the original band at the longer length -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Band Ladder

variable {H h B : ℕ} {W : Waves} {a : Word} {X Y r δ : ℝ}

theorem weighted_sign {p : ℕ} (hp : p.Prime) (h : p < H) (n : ℕ) :
    weighted H (p*n) = -weighted H n := by
  have he : markMean H 0 (p*n) = markMean H 0 n := by
    simp only [markMean,expect_eq_sum_div_card]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨⟨hh,_⟩,hpr⟩ := mem_primes.mp hq
    have hd : ¬ q ∣ p := fun hh' => by have := Nat.le_of_dvd hp.pos hh'; omega
    simp [Erase.mark,hpr.dvd_mul,hd]
  rw [weighted, weighted, he,L_mul_prime hp]
  simp

lemma singleton_mark {p : ℕ} (_hp : p.Prime) (n : ℕ) :
    mark {p} n = Erase.mark p n := by
  by_cases h : p ∣ n <;> simp [mark,mass,Erase.mark,h, Finset.filter_singleton]

theorem weighted_average (H : ℕ) (ha : Function.HasFiniteSupport a) :
    (ip (weighted H) a).re = 𝔼 p ∈ primes H, (ip plain (U {p} a)).re := by
  let f : ℕ → Word := fun p n => plain n * (Erase.mark p n : ℂ)
  have he (p) (hp : p ∈ primes H) : ip (f p) a = ip plain (U {p} a) := by
    have hh : ∀ t ∈ ({p}:Finset ℕ), t.Prime := by simpa using primes_prime p hp
    have hf : ∀ t ∈ ({p}:Finset ℕ), ∀ n, plain (t*n) = -plain n := by
      intro t ht n
      simp [plain,L_mul_prime (hh t ht)]
    rw [← ip_mark hh ha hf]
    simp only [f,singleton_mark (primes_prime _ hp)]
  let S := (show (Function.support a).Finite from ha).toFinset
  have eq (g : Word) : (ip g a).re = ∑ n ∈ S, (g n * conj (a n) / (n:ℂ)).re := by
    rw [ip,tsum_eq_sum (s:=S) (fun n hn => ?_),Complex.re_sum]
    have he : a n = 0 := by simpa [S] using hn
    simp [he]
  rw [expect_eq_sum_div_card, ← sum_congr (s₂ := primes H) rfl
    (fun p hp => congrArg Complex.re (he p hp)),eq]
  simp_rw [eq]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun n _ => ?_
  simp only [weighted, markMean, expect_eq_sum_div_card, f,plain,
    Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.div_natCast_re,
    zero_mul,mul_zero,sub_zero,add_zero]
  simp only [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  ring

theorem exit_single (hH : 0 < H) (hh : 0 < h) (hb : 2*h ≤ B) (hy : 0 < Y)
    (ha : InWindow Y 2 a) (hc : W.Aligned (B*H) 1 a) (p) (hp : p ∈ primes H) :
    (ip plain (U {p} a)).re ≤ 2 * best W plain (Y/H) h 3 := by
  obtain ⟨⟨h₁,h₂⟩,hpr⟩ := mem_primes.mp hp
  have hf : ∀ t ∈ ({p}:Finset ℕ), t.Prime := by simpa
  have hr : ∀ t ∈ ({p}:Finset ℕ), Y ≤ (t:ℝ) * (Y/H) ∧
      (t:ℝ) * (Y/H) ≤ Y * (2:ℝ)^(1:ℝ) := by
    intro t ht
    obtain rfl := (mem_singleton.mp ht).symm
    have h₁' : (H:ℝ) ≤ p := by exact_mod_cast h₁
    have h₂' : (p:ℝ) ≤ 2*H := by exact_mod_cast h₂.le
    rw [Real.rpow_one]
    constructor <;> field_simp <;> nlinarith
  have hw := ha.lower hf hr (by positivity) (by norm_num)
  have hlB : 0 < B := by omega
  have hlen : 0 < B*H := by positivity
  have hb' : ∀ t ∈ ({p}:Finset ℕ), 0 < t ∧ t*h ≤ B*H := by
    intro t ht
    rw [mem_singleton] at ht
    subst t
    exact ⟨hpr.pos,calc
      p*h ≤ 2*H*h := Nat.mul_le_mul_right h h₂.le
      _ = 2*h*H := by ring
      _ ≤ B*H := Nat.mul_le_mul_right H hb⟩

  have hlow := hc.lower_two hlen (fun p _ => weight_nonneg _ _)
    (sum_weight hf (singleton_nonempty _)) hb'
  rw [lowerAverage_band,mul_one] at hlow
  rw [show (2:ℝ)+1 = 3 by norm_num] at hw
  exact ip_le_cost_mul_best hh hw hlow

theorem exit_bound (hH : 0 < H) (hh : 0 < h) (hb : 2*h ≤ B) (hy : 0 < Y)
    (hp : (primes H).Nonempty) (hr : r ≤ 2) :
    best W (weighted H) Y (B*H) r ≤ 2 * best W plain (Y/H) h 3 := by
  apply best_le
  intro a ha hc
  rw [weighted_average H ha.finite]
  exact expect_le hp (fun p hp => exit_single hH hh hb hy (ha.mono hy hr) hc p hp)

/-- Only one sufficiently good unweighted length is needed at each tolerance. -/
def PlainDecay (A : Source) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, 0 < h ∧
    ∀ᶠ Z : ℝ in atTop, best A.system plain Z h 3 ≤ ε

/-- The weighted raising step at any fixed length ratio. -/
def Change (A : Source) : Prop :=
  ∀ δ : ℝ, Small δ → ∀ B : ℕ, 2 ≤ B →
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ ∀ᶠ X : ℝ in atTop,
      δ ≤ best A.system (weighted H) X H 1 →
        goal δ ≤ best A.system (weighted H) (B*X) (B*H) (target 1 δ)

theorem marked_of_plain {A : Source} (h : PlainDecay A) (hc : Change A) :
    MarkedDecay A := by
  intro ε hε
  let δ : ℝ := min ε (1/1000)
  have hd : Small δ := ⟨by unfold δ; positivity,min_le_right ..⟩
  have hg := goal_pos δ
  obtain ⟨n,hn,hn'⟩ := h (goal δ/4) (by positivity)
  let B := 2*n
  have hb : 2 ≤ B := by unfold B; omega
  filter_upwards [hc δ hd B hb, eventually_gt_atTop 0] with H hH hH'
  have hb' : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have ht : Tendsto (fun X : ℝ => B*X/H) atTop atTop :=
    (tendsto_id.const_mul_atTop hb').atTop_div_const (by positivity)

  filter_upwards [hH.2, ht.eventually hn', eventually_gt_atTop 0] with X hx hx' hx₀
  by_contra! hf
  have hin := hx ((min_le_left ..).trans hf.le)
  have hle := exit_bound (W := A.system) hH' hn (B := B) (le_refl (2*n))
    (show 0 < (B:ℝ)*X by positivity) hH.1
    (show target 1 δ ≤ 2 by unfold target; linarith [hd.square_small])
  change best A.system plain (B*X/H) n 3 ≤ _ at hx'
  linarith

end Chowla.Wave
end
end

-- Chowla.Direct.Codes
/-! # Finite indexing of a family of polynomial orbits

Each family has one fixed observable. Combining finitely many families
retains a logarithmic entropy bound, with constants depending on the
chosen families. The zero word is added separately.
-/

noncomputable section

open Finset Real
open scoped BigOperators Classical

namespace Chowla.Direct

/-- Logarithmic size parameter for the label sets. -/
noncomputable def size (h : ℕ) (η : ℝ) := 1 + log h + log (1 / η)

lemma one_le_size {h : ℕ} {η : ℝ} (hh : 2 ≤ h) (hη : 0 < η) (hη1 : η ≤ 1) :
    1 ≤ size h η := by
  have h1 : 1 ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  have h2 : 1 ≤ 1 / η := (le_div_iff₀ hη).mpr (by simpa)
  unfold size
  linarith [log_nonneg h1, log_nonneg h2]

/-- A label determines all values on an initial interval to the stated
accuracy. Labels need not be populated. -/
def LogCodes {X : Type*} (v : X → ℤ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ n : ℕ, log n ≤ C * size h η ∧
      ∃ label : X → Fin n, ∀ x y, label x = label y →
        ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η

/-- A collection of orbits with one common observable. -/
structure Family where
  Param : Type
  word : Param → ℤ → ℂ
  bounded : ∀ x t, ‖word x t‖ ≤ 1
  affine : ∀ x (u : ℤ) (p : ℕ), 0 < p →
    ∃ y, ∀ n, word y n = word x (u + p * n)

namespace Family

variable {ι : Type*} (W : ι → Family)

abbrev Index := Option (Σ i, (W i).Param)

def value : Index W → ℤ → ℂ
  | none => 0
  | some ⟨i,x⟩ => (W i).word x

def source : Wave.Source where
  tests := Set.range (value W)
  zero := ⟨none, rfl⟩
  bound := by
    rintro _ ⟨_ | ⟨i,x⟩, rfl⟩ t
    · simp [value]
    · exact (W i).bounded x t
  affine := by
    rintro _ u p hp ⟨_ | ⟨i,x⟩, rfl⟩
    · exact ⟨none, rfl⟩
    · obtain ⟨y,hy⟩ := (W i).affine x u p hp
      exact ⟨some ⟨i,y⟩, funext hy⟩

lemma mem_source (i : ι) (x : (W i).Param) :
    (W i).word x ∈ (source W).tests := ⟨some ⟨i,x⟩, rfl⟩

theorem logCodes [Fintype ι] (hc : ∀ i, LogCodes (W i).word) :
    LogCodes (value W) := by
  choose C hC hlabels using hc
  let B := ∑ i, C i
  let K := (Fintype.card ι : ℝ) + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hB : 0 ≤ B := sum_nonneg fun i _ => (hC i).le
  refine ⟨B + K, by linarith, ?_⟩
  intro h hh η hη hη1
  let R := size h η
  have hR : 1 ≤ R := one_le_size hh hη hη1
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  choose n hn tag htag using fun i => hlabels i h hh η hη hη1
  let Y := Option (Σ i, Fin (n i))
  let f : Index W → Y
    | none => none
    | some ⟨i,x⟩ => some ⟨i, tag i x⟩
  refine ⟨Fintype.card Y, ?_, (Fintype.equivFin Y) ∘ f, ?_⟩
  · apply (log_le_iff_le_exp (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card Y)).mpr
    have hbound (i : ι) : (n i : ℝ) ≤ exp (B * R) := by
      apply le_exp_of_log_le
      exact (hn i).trans (mul_le_mul_of_nonneg_right
        (single_le_sum (f := C) (fun j _ => (hC j).le) (mem_univ i)) hR0)
    have h1 : 1 ≤ exp (B * R) := one_le_exp_iff.mpr (mul_nonneg hB hR0)
    have hK' : K ≤ exp (K * R) :=
      (le_mul_of_one_le_right (by linarith) hR).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    calc
      _ = (∑ i, (n i : ℝ)) + 1 := by simp [Y, Fintype.card_sigma]
      _ ≤ (∑ _i : ι, exp (B * R)) + exp (B * R) :=
        (add_le_add) (sum_le_sum fun i _ => hbound i) h1
      _ = exp (B * R) * K := by simp [K]; ring
      _ ≤ exp (B * R) * exp (K * R) := mul_le_mul_of_nonneg_left hK' (exp_pos _).le
      _ = _ := by rw [← exp_add, ← add_mul]
  · intro x y hxy t ht
    have he : f x = f y := (Fintype.equivFin Y).injective hxy
    rcases x with _ | ⟨i,x⟩ <;> rcases y with _ | ⟨j,y⟩
    · simpa only [value, sub_self, norm_zero] using hη.le
    · cases he
    · cases he
    · have hsig : (⟨i,tag i x⟩ : Σ i, Fin (n i)) = ⟨j,tag j y⟩ := Option.some.inj he
      obtain ⟨rfl,hxy'⟩ := Sigma.mk.inj hsig
      exact htag i x y (eq_of_heq hxy') t ht

end Family
end Chowla.Direct
end

-- Chowla.Direct.Observable
/-! # Freezing a bounded equicontinuous family

At each fixed tolerance we retain actual observables from a compact
model. This keeps all their Lipschitz and pointwise bounds.
-/

noncomputable section

open Finset
open scoped Classical

namespace Chowla.Direct

/-- One representative of every occupied label, allowing an empty domain. -/
theorem finite_representatives {X Y : Type*} [Fintype Y] (label : X → Y) :
    ∃ D : Finset X, D.card ≤ Fintype.card Y ∧ ∀ x, ∃ z ∈ D, label z = label x := by
  choose f hf using fun y : Set.range label => y.property
  refine ⟨univ.image f, ?_, fun x => ?_⟩
  · exact card_image_le.trans (by
      rw [card_univ]
      exact Fintype.card_subtype_le _)
  · exact ⟨f ⟨_,x,rfl⟩, mem_image_of_mem _ (mem_univ _), hf ⟨_,x,rfl⟩⟩

/-- The closed unit disk admits a finite labeling with mesh η/2. -/
theorem disk_labels {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ 9 / η ∧
      ∃ label : {z : ℂ // ‖z‖ ≤ 1} → Fin n × Fin n,
        ∀ x y, label x = label y → ‖x.val - y.val‖ ≤ η / 2 := by
  let r := η / 4
  have hr : 0 < r := by unfold r; positivity
  let n := ⌊2 / r⌋₊ + 1
  have hn : (n : ℝ) ≤ 9 / η := by
    dsimp only [n]
    rw [Nat.cast_add, Nat.cast_one]
    refine (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ 2 / r)) 1).trans ?_
    unfold r
    field_simp
    linarith
  let f (x : ℝ) (hx : |x| ≤ 1) : Fin n :=
    ⟨⌊(x + 1) / r⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) hr.le))⟩
  have hstep (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (he : f x hx = f y hy) :
      |x - y| ≤ r := by
    have hb (z : ℝ) (hz : |z| ≤ 1) :
        (f z hz : ℝ) * r ≤ z + 1 ∧ z + 1 < ((f z hz : ℝ) + 1) * r :=
      ⟨(le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (by linarith [(abs_le.mp hz).1]) hr.le)),
        (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)⟩
    have h₁ := hb x hx
    have h₂ := hb y hy
    rw [he] at h₁
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let tag (z : {z : ℂ // ‖z‖ ≤ 1}) :=
    (f z.val.re ((Complex.abs_re_le_norm _).trans z.property),
      f z.val.im ((Complex.abs_im_le_norm _).trans z.property))
  refine ⟨n, Nat.succ_pos _, hn, tag, ?_⟩
  intro x y he
  have h₁ := hstep x.val.re y.val.re
    ((Complex.abs_re_le_norm _).trans x.property) ((Complex.abs_re_le_norm _).trans y.property) (congrArg Prod.fst he)
  have h₂ := hstep x.val.im y.val.im
    ((Complex.abs_im_le_norm _).trans x.property) ((Complex.abs_im_le_norm _).trans y.property) (congrArg Prod.snd he)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  exact (add_le_add h₁ h₂).trans_eq (by unfold r; ring)

/-- A fixed finite family suffices at any fixed positive tolerance. -/
theorem finite_observables {X A : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (F : A → X → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hunit : ∀ a x, ‖F a x‖ ≤ 1)
    (hlip : ∀ a x y, ‖F a x - F a y‖ ≤ K * dist x y)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ D : Finset A, ∀ a, ∃ b ∈ D, ∀ x, ‖F a x - F b x‖ ≤ η := by
  let r := η / (4 * (K + 1))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨S,_,hfin,hcov⟩ := finite_cover_balls_of_compact (X := X) isCompact_univ hr
  let : Fintype S := hfin.fintype
  obtain ⟨n,_,_,lab,hlabel⟩ := disk_labels hη hη1
  let tag (a : A) (y : S) := lab ⟨F a y.val, hunit a y.val⟩
  obtain ⟨D,_,hD⟩ := finite_representatives tag
  refine ⟨D, fun a => ?_⟩
  obtain ⟨b,hb,he⟩ := hD a
  refine ⟨b,hb,fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
  have ht : ∀ i, ‖F i x - F i y‖ ≤ η / 4 := by
    intro i
    refine (hlip i x y).trans ?_
    have hdist : dist x y < η / (4 * (K + 1)) := Metric.mem_ball.mp hxy
    have hh := (lt_div_iff₀ (by positivity : 0 < 4 * (K + 1))).mp hdist
    linarith [dist_nonneg (x := x) (y := y)]
  have hh : ‖F a y - F b y‖ ≤ η / 2 :=
    hlabel ⟨_,hunit a y⟩ ⟨_,hunit b y⟩ (congrFun he.symm ⟨y,hy⟩)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F a y) _).trans
  have hlast := norm_sub_le_norm_sub_add_norm_sub (F a y) (F b y) (F b x)
  rw [norm_sub_rev (F b y)] at hlast
  linarith [ht a, ht b]

end Chowla.Direct
end
