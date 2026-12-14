import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order
import Mathlib.Topology.Sequences
import Conjectures.Erdos.E66DyadicPrefixStitching
import Conjectures.Erdos.E66DyadicRowAssembly
import Conjectures.Erdos.E66LogarithmicProfileConvolution
import Conjectures.Erdos.E66MixedMeanPrefixVariation

/- Dyadic masks and the comparison profile -/
noncomputable section
open Finset
namespace E66Horizon
open scoped Classical

def P (A : Set ℕ) (a : ℕ) : ℝ := if a ∈ A then 1 else 0
def s (N : ℕ) : ℝ := Real.sqrt (Real.log (N : ℝ) / N)
def W (r : ℝ) (a : ℕ) : ℝ := r * s a
def cell (N m b : ℕ) : ℕ := (b - N) * m / N
def d (q : ℕ) (C : ℕ → Finset ℕ) (i : ℕ) : ℝ := ((C i).card : ℝ) / q
def below (N : ℕ) (f : ℕ → ℝ) (a : ℕ) : ℝ := if a < N then f a else 0
def block (N : ℕ) (f : ℕ → ℝ) (a : ℕ) : ℝ := if N ≤ a ∧ a < 2*N then f a else 0
def conv (n : ℕ) (f g : ℕ → ℝ) : ℝ := ∑ a ∈ range (n+1), f a * g (n-a)
def mixed (A : Set ℕ) (r : ℝ) (N n : ℕ) : ℝ :=
  conv n (below N (P A)) (block N (P A)) - conv n (below N (W r)) (block N (W r))
def same (A : Set ℕ) (r : ℝ) (N n : ℕ) : ℝ :=
  conv n (block N (P A)) (block N (P A)) - conv n (block N (W r)) (block N (W r))
structure Mask (A : Set ℕ) (r e : ℝ) (N : ℕ) where
  m : ℕ
  q : ℕ
  C : ℕ → Finset ℕ
  hm : 1 ≤ m
  hq : 1 ≤ q
  size : (m : ℝ)^2 * (q : ℝ) ≤ e * (N : ℝ)
  sub : ∀ i : ℕ, i < m → C i ⊆ range q
  mem : ∀ b ∈ Ico N (2*N), (b ∈ A ↔ b % q ∈ C (cell N m b)) ∧
      |d q C (cell N m b) - W r b| ≤ e * s N
  cyc : ∀ i k z : ℕ, i < m → k < m → z < q →
      |(((C i).filter (fun x => (z + q - x) % q ∈ C k)).card : ℝ) -
         (q : ℝ) * d q C i * d q C k| ≤ e * (q : ℝ) * Real.log (N : ℝ) / (N : ℝ)
  row : ∀ n ∈ Ico N (3*N),
      |∑ b ∈ Ico N (min (2*N) (n+1)),
        if n - b < N ∧ n - b ∈ A then P A b - d q C (cell N m b)
        else 0| ≤ e * Real.log (N : ℝ)
end E66Horizon
end

/- Elementary bounds on a dyadic block -/
open Finset
noncomputable section
namespace E66Horizon

theorem s_nonneg (a : ℕ) : 0 ≤ s a := Real.sqrt_nonneg _

theorem sq_s (a : ℕ) : s a ^ 2 = Real.log (a : ℝ) / a := by
  unfold s
  apply Real.sq_sqrt
  rcases a with _ | a
  · simp
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos a)) (by positivity)

theorem s_anti {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) : s b ≤ s a := by
  have h₁ : Real.exp 1 ≤ (a : ℝ) := by
    have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
    linarith [Real.exp_one_lt_d9]
  have h₂ : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  exact Real.sqrt_le_sqrt (Real.log_div_self_antitoneOn
    (Set.mem_Ici.mpr h₁) (Set.mem_Ici.mpr (h₁.trans h₂)) h₂)

theorem cell_lt {N m b : ℕ} (hm : 1 ≤ m) (hb : b ∈ Ico N (2*N)) : cell N m b < m := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hb
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < N)).mpr
    (by rw [mul_comm m N]; exact Nat.mul_lt_mul_of_pos_right (by omega) hm)
end E66Horizon
end

/- Extraction of a compatible infinite history -/
noncomputable section
namespace E66Horizon
open Finset Filter
open scoped Topology Classical
theorem mask_congr {A B : Set ℕ} {r e : ℝ} {N : ℕ}
    (h : ∀ x < 2*N, x ∈ A ↔ x ∈ B) (M : Mask A r e N) :
    Nonempty (Mask B r e N) := by
  refine ⟨⟨M.m,M.q,M.C,M.hm,M.hq,M.size,M.sub,?_,M.cyc,?_⟩⟩
  · intro b hb
    rw [← h _ (mem_Ico.mp hb).2]
    exact M.mem b hb
  · intro n hn
    refine le_trans (le_of_eq (congrArg abs (Finset.sum_congr rfl ?_))) (M.row n hn)
    intro b hb
    have hb' : b < 2*N := (lt_min_iff.mp (mem_Ico.mp hb).2).1
    by_cases hnb : n-b < N
    · simp only [P, h b hb', h (n-b) (by omega)]
    · simp [hnb]

theorem extract_history {j₀ : ℕ} {ε : ℕ → ℝ} {r : ℝ}
    (h : ∀ J : ℕ, j₀ ≤ J → ∃ B : Set ℕ,
      ∀ j : ℕ, j₀ ≤ j → j ≤ J → Nonempty (Mask B r (ε j) (2^j))) :
    ∃ A : Set ℕ, ∀ j : ℕ, j₀ ≤ j → Nonempty (Mask A r (ε j) (2^j)) := by
  choose B hB using fun J : ℕ => h (j₀ + J) (Nat.le_add_right _ _)
  let f (J x : ℕ) : Bool := decide (x ∈ B J)
  obtain ⟨g, φ, hφ, hfg⟩ := CompactSpace.tendsto_subseq f
  refine ⟨{x | g x = true}, ?_⟩
  intro j hj
  have hcoord (x : ℕ) : ∀ᶠ i in atTop, f (φ i) x = g x := by
    have t : Tendsto (fun i => f (φ i) x) atTop (𝓝 (g x)) := (tendsto_pi_nhds.mp hfg x)
    exact t.eventually (isOpen_discrete {g x} |>.eventually_mem (Set.mem_singleton _))
  have hc : ∀ᶠ i in atTop, ∀ x ∈ range (2 * 2^j), f (φ i) x = g x :=
    (eventually_all_finset _).mpr (fun x _ => hcoord x)
  obtain ⟨i, hi, hji⟩ := (hc.and (eventually_ge_atTop j)).exists
  obtain ⟨M⟩ := hB (φ i) j hj (hji.trans ((show i ≤ φ i from hφ.id_le i).trans (Nat.le_add_left _ _)))
  apply mask_congr _ M
  intro x hx
  change x ∈ B (φ i) ↔ g x = true
  rw [← hi x (mem_range.mpr hx)]
  simp [f]

end E66Horizon
end

/- Counting residues on a consecutive set -/
section
namespace E66Horizon

open Finset

theorem periodic (q : ℕ) (hq : 1 ≤ q) (C : Finset ℕ) (hC : C ⊆ Finset.range q)
    (S : Finset ℕ) (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ t : ℕ, a ≤ t → t ≤ b → t ∈ S) :
    |(∑ a ∈ S, if a % q ∈ C then (1 : ℝ) else 0) -
      (S.card : ℝ) * ((C.card : ℝ) / q)| ≤ (C.card : ℝ) := by
  let f : ℕ → ℝ := fun a => if a % q ∈ C then 1 else 0
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hf (a : ℕ) : 0 ≤ f a := by unfold f; split <;> norm_num
  have hd : (0 : ℝ) ≤ (C.card : ℝ) / q := by positivity
  have hscale : (q : ℝ) * ((C.card : ℝ) / q) = C.card :=
    mul_div_cancel₀ _ hq'.ne'
  have hfull (l : ℕ) : (∑ a ∈ Ico l (l + q), f a) = C.card := by
    have hp : Function.Periodic (fun a : ℕ => a % q ∈ C) q := by
      intro a
      simp only [Nat.add_mod_right]
    have hr : (range q).filter (fun a => a % q ∈ C) = C := by
      ext a
      rw [mem_filter]
      constructor
      · rintro ⟨ha, he⟩
        rwa [Nat.mod_eq_of_lt (mem_range.mp ha)] at he
      · intro ha
        exact ⟨hC ha, by rwa [Nat.mod_eq_of_lt (mem_range.mp (hC ha))]⟩
    unfold f
    rw [sum_boole, Nat.filter_Ico_card_eq_of_periodic l q _ hp,
      Nat.count_eq_card_filter_range, hr]
  have hint (l n : ℕ) : |(∑ a ∈ Ico l (l + n), f a) -
      (n : ℝ) * ((C.card : ℝ) / q)| ≤ (C.card : ℝ) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h : n < q
      · have hs : (∑ a ∈ Ico l (l + n), f a) ≤ (C.card : ℝ) :=
          (sum_le_sum_of_subset_of_nonneg
            (Ico_subset_Ico_right (Nat.add_le_add_left h.le l))
            (fun a _ _ => hf a)).trans (hfull l).le
        have hp : (0 : ℝ) ≤ ∑ a ∈ Ico l (l + n), f a :=
          sum_nonneg fun a _ => hf a
        have hn : (n : ℝ) ≤ q := by exact_mod_cast h.le
        have hb := (mul_le_mul_of_nonneg_right hn hd).trans hscale.le
        have ha := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hn : q ≤ n := le_of_not_gt h
        have hadd : l + (n - q) + q = l + n := by omega
        have he := hfull (l + (n - q))
        rw [hadd] at he
        rw [← sum_Ico_consecutive f (show l ≤ l + (n - q) by omega)
          (show l + (n - q) ≤ l + n by omega), he]
        have hi := ih (n - q) (by omega)
        rw [Nat.cast_sub hn, sub_mul, hscale] at hi
        rw [show (∑ a ∈ Ico l (l + (n - q)), f a) + (C.card : ℝ) -
            (n : ℝ) * ((C.card : ℝ) / q) =
            (∑ a ∈ Ico l (l + (n - q)), f a) -
            ((n : ℝ) * ((C.card : ℝ) / q) - C.card) by ring]
        exact hi
  rcases S.eq_empty_or_nonempty with he | hs
  · subst S
    simp
  let l := S.min' hs
  let u := S.max' hs
  have hl : l ∈ S := min'_mem S hs
  have hu : u ∈ S := max'_mem S hs
  have hlu : l ≤ u := min'_le S u hu
  have he : S = Ico l (l + (u + 1 - l)) := by
    ext a
    rw [mem_Ico]
    constructor
    · intro ha
      have h1 : l ≤ a := min'_le S a ha
      have h2 : a ≤ u := le_max' S a ha
      omega
    · rintro ⟨ha, hb⟩
      exact hS l hl u hu a ha (by omega)
  rw [he, Nat.card_Ico, Nat.add_sub_cancel_left]
  exact hint l (u + 1 - l)

end E66Horizon
end

/- Discrepancy within one block -/
noncomputable section
open Finset
namespace E66Horizon

private theorem prefix_cell_mono (N m : ℕ) : Monotone (cell N m) := by
  intro a b hab
  exact Nat.div_le_div_right (Nat.mul_le_mul_right m (Nat.sub_le_sub_right hab N))

private theorem prefix_cell_bound {A : Set ℕ} {r e : ℝ} {N x : ℕ}
    (M : Mask A r e N) (hr : 0 < r) (he1 : e ≤ 1) (hN : 4 ≤ N)
    (hx' : x ≤ 2*N) (i : ℕ) (hi : i ∈ range M.m) :
    |∑ a ∈ (Ico N x).filter (fun a => cell N M.m a = i),
        (P A a - d M.q M.C (cell N M.m a))| ≤ (M.q : ℝ) * ((r+1) * s N) := by
  let S := (Ico N x).filter (fun a => cell N M.m a = i)
  have hsN := s_nonneg N
  have hsub : Ico N x ⊆ Ico N (2*N) := Ico_subset_Ico_right hx'
  have hconv : ∀ a ∈ S, ∀ b ∈ S, ∀ t : ℕ, a ≤ t → t ≤ b → t ∈ S := by
    intro a ha b hb t hat htb
    obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp ha1).1.trans hat,
      htb.trans_lt (mem_Ico.mp hb1).2⟩, le_antisymm ?_ ?_⟩
    · exact (prefix_cell_mono N M.m htb).trans hb2.le
    · exact ha2.ge.trans (prefix_cell_mono N M.m hat)
  have hsum : (∑ a ∈ S, (P A a - d M.q M.C (cell N M.m a))) =
      (∑ a ∈ S, if a % M.q ∈ M.C i then (1 : ℝ) else 0) -
      (S.card : ℝ) * d M.q M.C i := by
    calc
      _ = ∑ a ∈ S, ((if a % M.q ∈ M.C i then (1 : ℝ) else 0) - d M.q M.C i) := by
        apply sum_congr rfl
        intro a ha
        obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
        have ha3 := (M.mem a (hsub ha1)).1
        rw [ha2] at ha3
        simp only [P, ha2, ha3]
      _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  change |∑ a ∈ S, (P A a - d M.q M.C (cell N M.m a))| ≤ _
  rcases S.eq_empty_or_nonempty with hempty | ⟨b,hb⟩
  · rw [hempty, sum_empty, abs_zero]
    positivity
  rw [hsum]
  refine (periodic M.q M.hq (M.C i) (M.sub i (mem_range.mp hi)) S hconv).trans ?_
  obtain ⟨hb1, hb2⟩ := mem_filter.mp hb
  have hdev := (abs_le.mp (M.mem b (hsub hb1)).2).2
  rw [hb2, W] at hdev
  have hmono := mul_le_mul_of_nonneg_left (s_anti hN (mem_Ico.mp hb1).1) hr.le
  have hsmall := mul_le_mul_of_nonneg_right he1 hsN
  have hd : d M.q M.C i ≤ (r+1)*s N := by linarith
  have hq : (0 : ℝ) < M.q := by exact_mod_cast (show 0 < M.q from M.hq)
  calc
    ((M.C i).card : ℝ) = (M.q : ℝ) * d M.q M.C i :=
      (mul_div_cancel₀ _ hq.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hd hq.le

theorem prefix_bound {A : Set ℕ} {r e : ℝ} {N x : ℕ}
    (M : Mask A r e N) (hr : 0 < r) (he : 0 < e) (he1 : e ≤ 1)
    (hN : 4 ≤ N) (hx : N ≤ x) (hx' : x ≤ 2*N) :
    |∑ a ∈ Ico N x, (P A a - W r a)| ≤ (r+2) * e * ((N : ℝ) * s N) := by
  have hs := s_nonneg N
  have hsub : Ico N x ⊆ Ico N (2*N) := Ico_subset_Ico_right hx'
  have hmap : ∀ a ∈ Ico N x, cell N M.m a ∈ range M.m :=
    fun a ha => mem_range.mpr (cell_lt M.hm (hsub ha))
  have hm : (1 : ℝ) ≤ M.m := by exact_mod_cast M.hm
  have hmq : (M.m : ℝ) * M.q ≤ e * N :=
    (mul_le_mul_of_nonneg_right (show (M.m : ℝ) ≤ (M.m : ℝ)^2 by nlinarith)
      (Nat.cast_nonneg M.q)).trans M.size
  let err := fun a => P A a - d M.q M.C (cell N M.m a)
  let bias := fun a => d M.q M.C (cell N M.m a) - W r a
  have herr : |∑ a ∈ Ico N x, err a| ≤ (r+1)*e*((N : ℝ)*s N) := by
    rw [← sum_fiberwise_of_maps_to hmap err]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range M.m, (M.q : ℝ) * ((r+1)*s N) :=
        sum_le_sum (fun i hi => prefix_cell_bound M hr he1 hN hx' i hi)
      _ = ((M.m : ℝ) * M.q) * ((r+1)*s N) := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]
      _ ≤ (e*(N : ℝ)) * ((r+1)*s N) := mul_le_mul_of_nonneg_right hmq (by positivity)
      _ = _ := by ring
  have hbias : |∑ a ∈ Ico N x, bias a| ≤ e*((N : ℝ)*s N) := by
    have hcard : ((Ico N x).card : ℝ) ≤ N := by
      rw [Nat.card_Ico]
      exact_mod_cast (show x - N ≤ N by omega)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _a ∈ Ico N x, e * s N :=
        sum_le_sum (fun a ha => (M.mem a (hsub ha)).2)
      _ = ((Ico N x).card : ℝ) * (e*s N) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (e*s N) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have hsplit : (∑ a ∈ Ico N x, (P A a - W r a)) =
      (∑ a ∈ Ico N x, err a) + ∑ a ∈ Ico N x, bias a := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    dsimp [err, bias]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add herr hbias).trans_eq (by ring))

end E66Horizon
end

/- Passing from blocks to initial intervals -/
noncomputable section
open Finset Filter
open scoped Topology
namespace E66Horizon

private theorem stitch_scale (j : ℕ) (hj : 1 ≤ j) :
    (((2^j : ℕ) : ℝ) * s (2^j) ≤ Real.sqrt ((2 : ℝ)^j * ((j : ℝ)+1))) ∧
    (Real.sqrt ((2 : ℝ)^j * ((j : ℝ)+1)) ≤ 2 * (((2^j : ℕ) : ℝ) * s (2^j))) := by
  have hp : (0 : ℝ) < ((2^j : ℕ) : ℝ) := by positivity
  have ha : 0 ≤ ((2^j : ℕ) : ℝ) * s (2^j) :=
    mul_nonneg hp.le (s_nonneg _)
  have hb : 0 ≤ Real.sqrt ((2 : ℝ)^j * ((j : ℝ)+1)) := Real.sqrt_nonneg _
  have hsa : (((2^j : ℕ) : ℝ) * s (2^j)) ^ 2 =
      (2 : ℝ)^j * ((j : ℝ) * Real.log 2) := by
    rw [mul_pow, sq_s, pow_two, mul_assoc, mul_div_cancel₀ _ hp.ne']
    push_cast
    rw [Real.log_pow]
  have hsb : Real.sqrt ((2 : ℝ)^j * ((j : ℝ)+1)) ^ 2 =
      (2 : ℝ)^j * ((j : ℝ)+1) := Real.sq_sqrt (by positivity)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hlo : (j : ℝ) * Real.log 2 ≤ (j : ℝ) + 1 := by
    nlinarith [Real.log_two_lt_d9]
  have hhi : (j : ℝ) + 1 ≤ 4 * ((j : ℝ) * Real.log 2) := by
    nlinarith [Real.log_two_gt_d9]
  have hp' : (0 : ℝ) ≤ (2 : ℝ)^j := by positivity
  have hlo' := mul_le_mul_of_nonneg_left hlo hp'
  have hhi' := mul_le_mul_of_nonneg_left hhi hp'
  constructor
  · nlinarith only [ha, hb, hsa, hsb, hlo']
  · nlinarith only [ha, hb, hsa, hsb, hhi']

theorem prefix_small {A : Set ℕ} {r : ℝ} {ε : ℕ → ℝ} {j₀ : ℕ}
    (hr : 0 < r) (he : ∀ j, 0 < ε j) (ht : Tendsto ε atTop (𝓝 0))
    (h : ∀ j : ℕ, j₀ ≤ j → Nonempty (Mask A r (ε j) (2^j)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, ∀ x ≤ 2^j,
      |∑ a ∈ range x, (P A a - W r a)| ≤ δ * (((2^j : ℕ) : ℝ) * s (2^j)) := by
  let f := fun a => P A a - W r a
  let err := fun i => (r+2) * ε i
  have herr (i : ℕ) : 0 ≤ err i := mul_nonneg (by linarith) (he i).le
  have herrlim : Tendsto err atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (r+2)
  obtain ⟨I, hI⟩ := eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  have hlayer : ∃ i₀ : ℕ, ∀ (i x : ℕ), i₀ ≤ i → 2 ^ i ≤ x → x ≤ 2 ^ (i + 1) →
      |(Ico (2 ^ i) x).sum f| ≤ err i * Real.sqrt ((2 : ℝ) ^ i * ((i : ℝ) + 1)) := by
    refine ⟨max 2 (max j₀ I), ?_⟩
    intro i x hi hx hx'
    obtain ⟨M⟩ := h i (by omega)
    have he1 : ε i < 1 := hI i (by omega)
    have hp : 4 ≤ (2 : ℕ)^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ i by omega)
    rw [pow_succ, mul_comm] at hx'
    exact (prefix_bound M hr (he i) he1.le hp hx hx').trans
      (mul_le_mul_of_nonneg_left (stitch_scale i (by omega)).1 (herr i))
  obtain ⟨J, hJ⟩ := Conjectures.Erdos.E66DyadicPrefixStitching
    f err herr herrlim hlayer (δ / 2) (by positivity)
  filter_upwards [eventually_ge_atTop J, eventually_ge_atTop 1] with j hj hj1
  intro x hx
  refine (hJ j x hj hx).trans ?_
  exact (mul_le_mul_of_nonneg_left (stitch_scale j hj1).2
    (show (0 : ℝ) ≤ δ / 2 by positivity)).trans_eq (by ring)

end E66Horizon
end

/- Variation of the weight reflected along a row -/
section
open Finset

namespace E66Horizon

noncomputable def clipLayer (N : ℕ) (W : ℕ → ℝ) (y : ℤ) : ℝ :=
  if N ≤ y.toNat ∧ y.toNat < 2 * N then W y.toNat else 0

theorem variation_mixed {N n : ℕ} {W : ℕ → ℝ} {M : ℝ}
    (hN : 0 < N) (hM : 0 ≤ M)
    (hW0 : ∀ b : ℕ, N ≤ b → 0 ≤ W b)
    (hWM : ∀ b : ℕ, N ≤ b → W b ≤ M)
    (hWanti : ∀ b c : ℕ, N ≤ b → b ≤ c → W c ≤ W b) :
    (∑ a ∈ range N,
      |clipLayer N W ((n : ℤ) - a) -
        (if a + 1 < N then clipLayer N W ((n : ℤ) - a - 1) else 0)|) ≤ 2 * M := by
  let v := clipLayer N W
  let F : ℕ → ℝ := fun a => if a < N then v ((n : ℤ) - a) else 0
  let k := min (n - N) (N - 1)
  have hpos : ∀ a, 0 ≤ F a := by
    intro a
    dsimp only [F, v, clipLayer]
    split_ifs with _ h
    · exact hW0 _ h.1
    · exact le_rfl
    · exact le_rfl
  have hbound : ∀ a, F a ≤ M := by
    intro a
    dsimp only [F, v, clipLayer]
    split_ifs with _ h
    · exact hWM _ h.1
    · exact hM
    · exact hM
  have hstep (a : ℕ) (ha : a < N) (hak : a ≠ k) : F a ≤ F (a + 1) := by
    have hfa : F a = v ((n : ℤ) - a) := ite_eq_left ha
    rw [hfa]
    unfold v clipLayer
    split_ifs with h
    · have ha1 : a + 1 < N := by dsimp [k] at hak; omega
      have h' : N ≤ ((n : ℤ) - ↑(a+1 : ℕ)).toNat ∧
          ((n : ℤ) - ↑(a+1 : ℕ)).toNat < 2 * N := by dsimp [k] at hak; omega
      dsimp only [F, v, clipLayer]
      rw [ite_eq_left ha1, ite_eq_left h']
      exact hWanti _ _ h'.1 (by omega)
    · exact hpos _
  have hdom (a : ℕ) (ha : a ∈ range N) :
      |v ((n : ℤ) - a) - (if a + 1 < N then v ((n : ℤ) - a - 1) else 0)| ≤
        (F (a + 1) - F a) + (if a = k then 2 * M else 0) := by
    have hat := mem_range.mp ha
    have hfa : F a = v ((n : ℤ) - a) := ite_eq_left hat
    have hfa' : F (a + 1) =
        (if a + 1 < N then v ((n : ℤ) - a - 1) else 0) := by
      dsimp only [F]
      rw [show (n : ℤ) - ↑(a+1 : ℕ) = n - (a : ℤ) - 1 by omega]
    rw [← hfa, ← hfa']
    by_cases h : a = k
    · rw [ite_eq_left h, abs_le]
      constructor <;> linarith [hbound a, hpos (a+1)]
    · rw [ite_eq_right h, add_zero, abs_of_nonpos (sub_nonpos.mpr (hstep a hat h))]
      exact le_of_eq (neg_sub _ _)
  refine (Finset.sum_le_sum hdom).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_range_sub]
  have hk : k ∈ range N := mem_range.mpr (by dsimp [k]; omega)
  have hFN : F N = 0 := by simp [F]
  simp only [Finset.sum_ite_eq', hk, ite_true, hFN]
  linarith [hpos 0]

end E66Horizon
end

/- Pairs from different blocks -/
noncomputable section
open Finset
namespace E66Horizon
open scoped Classical

private theorem mixed_conv_range {N n : ℕ} (hn : N ≤ n) (f g : ℕ → ℝ) :
    conv n (below N f) (block N g) =
      ∑ a ∈ range N, f a * clipLayer N g ((n : ℤ) - a) := by
  unfold conv
  symm
  have hsub : range N ⊆ range (n + 1) := Finset.range_mono (by omega)
  refine Eq.trans (Finset.sum_congr rfl ?_) (Finset.sum_subset hsub ?_)
  · intro a ha
    have ha' := mem_range.mp ha
    simp [below, ha', block, clipLayer, show ((n : ℤ) - a).toNat = n - a by omega]
  · intro a _ ha
    simp [below, show ¬a < N from fun h => ha (mem_range.mpr h)]

private theorem mixed_conv_reverse {N n : ℕ} (A : Set ℕ) (g : ℕ → ℝ) :
    conv n (below N (P A)) (block N g) =
      ∑ b ∈ Ico N (min (2*N) (n+1)), if n-b < N ∧ n-b ∈ A then g b else 0 := by
  unfold conv
  rw [← Finset.sum_range_reflect (fun a => below N (P A) a * block N g (n-a)) (n+1)]
  simp only [Nat.add_sub_cancel]
  have hsub : Ico N (min (2*N) (n+1)) ⊆ range (n+1) := by
    intro b hb
    rw [mem_range]
    rw [mem_Ico] at hb
    omega
  symm
  refine Eq.trans (Finset.sum_congr rfl ?_) (Finset.sum_subset hsub ?_)
  · intro b hb
    rw [mem_Ico] at hb
    have hb1 : n - (n-b) = b := by omega
    have hb2 : N ≤ b ∧ b < 2*N := by omega
    rw [hb1, block, ite_eq_left hb2]
    by_cases h : n - b < N
    · by_cases h' : n-b ∈ A <;> simp [below, P, h, h']
    · simp [below, h]
  · intro b hb hb'
    rw [mem_range] at hb
    rw [mem_Ico] at hb'
    have hb1 : n - (n-b) = b := by omega
    have hb2 : ¬(N ≤ b ∧ b < 2*N) := by omega
    simp [hb1, block, hb2]

theorem mixed_bound {A : Set ℕ} {r e : ℝ} {N n : ℕ}
    (M : Mask A r e N) (hr : 0 < r) (he : 0 < e) (_he1 : e ≤ 1) (hN : 4 ≤ N)
    (hn : n ∈ Ico N (3*N)) (D : ℝ) (hD : 0 ≤ D)
    (hp : ∀ x ≤ N, |∑ a ∈ range x, (P A a - W r a)| ≤ D) :
    |mixed A r N n| ≤ e * Real.log (N : ℝ) + e * s N * (∑ a ∈ range N, P A a) +
      D * (6*r*s N) := by
  let B : ℕ → ℝ := fun b => d M.q M.C (cell N M.m b)
  have hlow := (mem_Ico.mp hn).1
  have h0 : 0 ≤ e * s N := mul_nonneg he.le (s_nonneg _)
  have hclip (y : ℤ) : |clipLayer N B y - clipLayer N (W r) y| ≤ e * s N := by
    by_cases hy : N ≤ y.toNat ∧ y.toNat < 2*N
    · simpa only [clipLayer, ite_eq_left hy, B] using (M.mem _ (mem_Ico.mpr hy)).2
    · simpa [clipLayer, hy] using h0
  have hWanti (b c : ℕ) (hb : N ≤ b) (hbc : b ≤ c) : W r c ≤ W r b :=
    mul_le_mul_of_nonneg_left (s_anti (hN.trans hb) hbc) hr.le
  have hv := variation_mixed (n := n) (N := N) (W := W r) (M := r * s N)
    (by omega) (mul_nonneg hr.le (s_nonneg _))
    (fun b _ => mul_nonneg hr.le (s_nonneg _)) (fun b hb => hWanti N b le_rfl hb) hWanti
  have hprefix := Conjectures.Erdos.E66MixedMeanPrefixVariation N (P A) (W r)
    (clipLayer N B) (clipLayer N (W r)) D (e*s N) hD h0 hp hclip (n : ℤ)
  have habs : (∑ a ∈ range N, |P A a|) = ∑ a ∈ range N, P A a := by
    refine sum_congr rfl ?_
    intro a _
    exact abs_of_nonneg (by unfold P; split <;> norm_num)
  have hmean :
      |conv n (below N (P A)) (block N B) - conv n (below N (W r)) (block N (W r))| ≤
        e * s N * (∑ a ∈ range N, P A a) + D * (6*r*s N) := by
    rw [mixed_conv_range hlow, mixed_conv_range hlow, ← Finset.sum_sub_distrib]
    refine hprefix.trans (add_le_add ?_ ?_)
    · rw [habs]
    · exact mul_le_mul_of_nonneg_left
        (hv.trans (by nlinarith [mul_nonneg hr.le (s_nonneg N)])) hD
  have hrow :
      |conv n (below N (P A)) (block N (P A)) - conv n (below N (P A)) (block N B)| ≤
        e * Real.log (N : ℝ) := by
    rw [mixed_conv_reverse, mixed_conv_reverse, ← Finset.sum_sub_distrib]
    refine le_trans (le_of_eq (congrArg abs (Finset.sum_congr rfl ?_))) (M.row n hn)
    intro b _
    split_ifs <;> simp [B]
  unfold mixed
  rw [add_assoc]
  exact (abs_sub_le _ (conv n (below N (P A)) (block N B)) _).trans (add_le_add hrow hmean)

end E66Horizon
end

/- Pairs from a common block -/
noncomputable section
open Finset
namespace E66Horizon
open scoped Classical

def sameDomain (N n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun a => a ∈ Ico N (2*N) ∧ n-a ∈ Ico N (2*N)

def samePiece (N m n i k : ℕ) : Finset ℕ :=
  ((sameDomain N n).filter fun a => cell N m a = i).filter fun a => cell N m (n-a) = k

lemma samePiece_mem {N m n i k a : ℕ} :
    a ∈ samePiece N m n i k ↔
    a ≤ n ∧ a ∈ Ico N (2*N) ∧ n-a ∈ Ico N (2*N) ∧
      cell N m a = i ∧ cell N m (n-a) = k := by
  simp only [samePiece, sameDomain, mem_filter, mem_range, Nat.lt_succ_iff, and_assoc]

lemma samePiece_interval (N m n i k : ℕ) :
    ∀ a ∈ samePiece N m n i k, ∀ b ∈ samePiece N m n i k,
      ∀ t : ℕ, a ≤ t → t ≤ b → t ∈ samePiece N m n i k := by
  intro a ha b hb t hat htb
  have hmono : Monotone (cell N m) := by
    intro x y hxy
    exact Nat.div_le_div_right (Nat.mul_le_mul_right m (Nat.sub_le_sub_right hxy N))
  obtain ⟨han,ha1,ha2,hai,hak⟩ := samePiece_mem.mp ha
  obtain ⟨hbn,hb1,hb2,hbi,hbk⟩ := samePiece_mem.mp hb
  simp only [mem_Ico] at ha1 ha2 hb1 hb2
  refine samePiece_mem.mpr ⟨by omega, mem_Ico.mpr (by omega), mem_Ico.mpr (by omega), ?_, ?_⟩
  · exact le_antisymm ((hmono htb).trans_eq hbi) (hai.symm.le.trans (hmono hat))
  · exact le_antisymm ((hmono (Nat.sub_le_sub_left hat n)).trans_eq hak)
      (hbk.symm.le.trans (hmono (Nat.sub_le_sub_left htb n)))

lemma sameSplit (N m n : ℕ) (hm : 1 ≤ m) (f : ℕ → ℝ) :
    (∑ i ∈ range m, ∑ k ∈ range m, ∑ a ∈ samePiece N m n i k, f a) =
      ∑ a ∈ sameDomain N n, f a := by
  have hi : ∀ a ∈ sameDomain N n, cell N m a ∈ range m := by
    intro a ha
    exact mem_range.mpr (cell_lt hm (mem_filter.mp ha).2.1)
  rw [← sum_fiberwise_of_maps_to hi f]
  refine sum_congr rfl fun i _ => ?_
  apply sum_fiberwise_of_maps_to (g := fun a => cell N m (n-a))
  intro a ha
  exact mem_range.mpr (cell_lt hm (mem_filter.mp (mem_filter.mp ha).1).2.2)

lemma same_count (A : Set ℕ) (r : ℝ) (N n : ℕ) :
    same A r N n =
      ∑ a ∈ sameDomain N n, (P A a * P A (n-a) - W r a * W r (n-a)) := by
  unfold same conv sameDomain
  rw [← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : N ≤ a ∧ a < 2*N
  · by_cases hb : N ≤ n-a ∧ n-a < 2*N <;> simp [block, mem_Ico, ha, hb]
  · simp [block, mem_Ico, ha]

lemma same_mod {a n q : ℕ} (ha : a ≤ n) (hq : 1 ≤ q) :
    (n-a) % q = (n % q + q - a % q) % q := by
  have h : a % q ≤ n % q + q := (Nat.mod_lt _ hq).le.trans (Nat.le_add_left _ _)
  apply Nat.ModEq.add_right_cancel (Nat.mod_modEq a q).symm
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel h]
  show n % q = (n % q + q) % q
  rw [Nat.add_mod_right, Nat.mod_mod]

lemma same_prod {u v x y z e r : ℝ} (hz : 0 ≤ z) (hr : 0 < r)
    (hu : |u| ≤ (r+1)*z) (hy : |y| ≤ (r+1)*z)
    (hx : |u-x| ≤ e*z) (hv : |v-y| ≤ e*z) (he : 0 < e) :
    |u*v-x*y| ≤ 2*(r+1)^2*e*z^2 := by
  have hr' : r+1 ≤ (r+1)^2 := by nlinarith
  calc
    |u*v-x*y| = |u*(v-y)+(u-x)*y| := by ring_nf
    _ ≤ |u*(v-y)|+|(u-x)*y| := abs_add_le _ _
    _ ≤ (r+1)*z*(e*z)+(e*z)*((r+1)*z) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hu hv (abs_nonneg _) (by positivity))
        (mul_le_mul hx hy (abs_nonneg _) (by positivity))
    _ = 2*(r+1)*e*z^2 := by ring
    _ ≤ 2*(r+1)^2*e*z^2 := by gcongr

lemma same_W_bounds {A : Set ℕ} {r e : ℝ} {N a : ℕ} (M : Mask A r e N)
    (hr : 0 < r) (he1 : e ≤ 1) (hN : 4 ≤ N) (ha : a ∈ Ico N (2*N)) :
    |W r a| ≤ r * s N ∧ |d M.q M.C (cell N M.m a)| ≤ (r+1)*s N := by
  have hs := s_nonneg N
  have hw : |W r a| ≤ r * s N := by
    unfold W
    rw [abs_of_nonneg (mul_nonneg hr.le (s_nonneg a))]
    exact mul_le_mul_of_nonneg_left (s_anti hN (mem_Ico.mp ha).1) hr.le
  refine ⟨hw, ?_⟩
  have hd := (M.mem a ha).2
  have ht := abs_sub_le (d M.q M.C (cell N M.m a)) (W r a) 0
  rw [sub_zero, sub_zero] at ht
  linarith [mul_le_mul_of_nonneg_right he1 hs]

def sameResidues (q : ℕ) (C : ℕ → Finset ℕ) (n i k : ℕ) : Finset ℕ :=
  (C i).filter fun x => (n % q + q - x) % q ∈ C k

lemma same_cyclic {A : Set ℕ} {r e : ℝ} {N n i k : ℕ} (M : Mask A r e N)
    (hi : i < M.m) (hk : k < M.m) :
    |((sameResidues M.q M.C n i k).card : ℝ) / M.q - d M.q M.C i * d M.q M.C k|
      ≤ e * s N ^ 2 := by
  have hq : (0:ℝ) < M.q := by exact_mod_cast (show 0 < M.q from M.hq)
  have hz := M.cyc i k (n % M.q) hi hk (Nat.mod_lt n M.hq)
  unfold sameResidues
  rw [div_sub' hq.ne', abs_div, abs_of_pos hq, div_le_iff₀ hq, sq_s]
  rw [show e * (Real.log (N:ℝ) / N) * M.q =
      e * M.q * Real.log (N:ℝ) / N by ring]
  rw [← mul_assoc]
  exact hz

lemma same_boolean {A : Set ℕ} {r e : ℝ} {N n i k a : ℕ} (M : Mask A r e N)
    (ha : a ∈ samePiece N M.m n i k) :
    P A a * P A (n-a) =
      if a % M.q ∈ sameResidues M.q M.C n i k then (1:ℝ) else 0 := by
  obtain ⟨han,ha1,ha2,hai,hak⟩ := samePiece_mem.mp ha
  have h₁ := (M.mem a ha1).1
  have h₂ := (M.mem (n-a) ha2).1
  rw [hai] at h₁
  rw [hak, same_mod han M.hq] at h₂
  simp only [P, sameResidues, mem_filter, ← h₁, ← h₂]
  by_cases hA : a ∈ A <;> by_cases hB : n-a ∈ A <;> simp [hA, hB]

lemma same_piece_bound {A : Set ℕ} {r e : ℝ} {N n i k : ℕ} (M : Mask A r e N)
    (hr : 0 < r) (he : 0 < e) (he1 : e ≤ 1) (hN : 4 ≤ N)
    (hi : i < M.m) (hk : k < M.m) :
    |∑ a ∈ samePiece N M.m n i k, (P A a * P A (n-a) - W r a * W r (n-a))| ≤
      2 * (r+1)^2 * M.q * s N ^ 2 +
      ∑ _a ∈ samePiece N M.m n i k, (3 * (r+1)^2 * e * s N ^ 2) := by
  let S := samePiece N M.m n i k
  let C := sameResidues M.q M.C n i k
  let D := (C.card : ℝ) / M.q
  let B := (r+1)^2
  have hB : 1 ≤ B := by unfold B; nlinarith
  have hs := s_nonneg N
  have hq : (0:ℝ) < M.q := by exact_mod_cast (show 0 < M.q from M.hq)
  have hcyc : |D - d M.q M.C i * d M.q M.C k| ≤ e * s N ^ 2 :=
    same_cyclic M hi hk
  have hsize : ∀ a ∈ S, |d M.q M.C i| ≤ (r+1)*s N ∧ |d M.q M.C k| ≤ (r+1)*s N := by
    intro a ha
    obtain ⟨_,ha1,ha2,hai,hak⟩ := samePiece_mem.mp ha
    rw [← hai, ← hak]
    exact ⟨(same_W_bounds M hr he1 hN ha1).2, (same_W_bounds M hr he1 hN ha2).2⟩
  have hpt : ∀ a ∈ S, |D - W r a * W r (n-a)| ≤ 3 * B * e * s N ^ 2 := by
    intro a ha
    obtain ⟨_,ha1,ha2,hai,hak⟩ := samePiece_mem.mp ha
    have h₁ := (M.mem a ha1).2
    have h₂ := (M.mem (n-a) ha2).2
    rw [hai] at h₁
    rw [hak] at h₂
    have hy : |W r (n-a)| ≤ (r+1)*s N := (same_W_bounds M hr he1 hN ha2).1.trans
      (mul_le_mul_of_nonneg_right (by linarith : r ≤ r+1) hs)
    have hprod := same_prod hs hr (hsize a ha).1 hy h₁ h₂ he
    refine (abs_sub_le D (d M.q M.C i * d M.q M.C k) _).trans
      ((add_le_add hcyc hprod).trans ?_)
    have hh := mul_le_mul_of_nonneg_right hB (show 0 ≤ e * s N ^ 2 by positivity)
    change e * s N ^ 2 + 2 * B * e * s N ^ 2 ≤ _
    linarith
  rcases S.eq_empty_or_nonempty with h0 | ⟨a,ha⟩
  · change |∑ a ∈ S, _| ≤ _ + ∑ _a ∈ S, _
    rw [h0, sum_empty, abs_zero, sum_empty, add_zero]
    positivity
  have hcard : (C.card : ℝ) ≤ 2 * B * M.q * s N ^ 2 := by
    have hp : d M.q M.C i * d M.q M.C k ≤ B * s N ^ 2 := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      apply (mul_le_mul (hsize a ha).1 (hsize a ha).2 (abs_nonneg _) (by positivity)).trans_eq
      unfold B
      ring
    have hd : D ≤ 2 * B * s N ^ 2 := by
      have h1 := (abs_le.mp hcyc).2
      have h2 := mul_le_mul_of_nonneg_right (he1.trans hB) (sq_nonneg (s N))
      linarith
    exact ((div_le_iff₀ hq).mp hd).trans_eq (by ring)
  have hround : |(∑ a ∈ S, P A a * P A (n-a)) - ∑ _a ∈ S, D| ≤ (C.card : ℝ) := by
    have heq : (∑ a ∈ S, P A a * P A (n-a)) =
        ∑ a ∈ S, if a % M.q ∈ C then (1:ℝ) else 0 :=
      sum_congr rfl fun a ha => same_boolean M ha
    rw [heq, sum_const, nsmul_eq_mul]
    exact periodic M.q M.hq C ((filter_subset _ _).trans (M.sub i hi)) S
      (samePiece_interval N M.m n i k)
  have hmodel : |(∑ _a ∈ S, D) - ∑ a ∈ S, W r a * W r (n-a)| ≤
      ∑ _a ∈ S, (3 * B * e * s N ^ 2) := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hpt)
  rw [sum_sub_distrib]
  exact (abs_sub_le _ (∑ _a ∈ S, D) _).trans (add_le_add (hround.trans hcard) hmodel)

theorem same_bound {A : Set ℕ} {r e : ℝ} {N n : ℕ} (M : Mask A r e N)
    (hr : 0 < r) (he : 0 < e) (he1 : e ≤ 1) (hN : 4 ≤ N) :
    |same A r N n| ≤ (10 * (r+1)^2) * e * Real.log (N : ℝ) := by
  let F := fun a : ℕ => P A a * P A (n-a) - W r a * W r (n-a)
  let B := (r+1)^2
  let T := 2 * B * M.q * s N ^ 2
  let D := 3 * B * e * s N ^ 2
  have hN' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hB : 0 ≤ B := sq_nonneg _
  have hD : 0 ≤ D := by unfold D; positivity
  have hcard : ((sameDomain N n).card : ℝ) ≤ N := by
    have hsub : sameDomain N n ⊆ Ico N (2*N) := fun a ha => (mem_filter.mp ha).2.1
    have hh := card_le_card hsub
    rw [Nat.card_Ico] at hh
    exact_mod_cast (by omega : (sameDomain N n).card ≤ N)
  have hscale : (N:ℝ) * s N ^ 2 = Real.log (N:ℝ) := by
    rw [sq_s, mul_div_cancel₀ _ hN'.ne']
  have hsum : |same A r N n| ≤
      ∑ i ∈ range M.m, ∑ k ∈ range M.m, (T + ∑ _a ∈ samePiece N M.m n i k, D) := by
    rw [same_count]
    change |∑ a ∈ sameDomain N n, F a| ≤ _
    rw [← sameSplit N M.m n M.hm F]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i hi => ?_
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun k hk => same_piece_bound M hr he he1 hN (mem_range.mp hi) (mem_range.mp hk)
  have heq : (∑ i ∈ range M.m, ∑ k ∈ range M.m,
        (T + ∑ _a ∈ samePiece N M.m n i k, D)) =
      (M.m:ℝ)^2 * T + ((sameDomain N n).card : ℝ)*D := by
    simp_rw [sum_add_distrib]
    rw [sameSplit N M.m n M.hm (fun _ => D)]
    simp only [sum_const, card_range, nsmul_eq_mul]
    ring
  rw [heq] at hsum
  calc
    _ ≤ _ := hsum
    _ ≤ 2*B*((M.m:ℝ)^2 * M.q)*s N^2 + (N:ℝ)*D := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right hcard hD)
      unfold T
      exact le_of_eq (by ring)
    _ ≤ 2*B*(e*(N:ℝ))*s N^2 + (N:ℝ)*D := by
      have hm := M.size
      gcongr
    _ = 5*B*e*Real.log (N:ℝ) := by
      unfold D
      rw [← hscale]
      ring
    _ ≤ 10*(r+1)^2*e*Real.log (N:ℝ) := by
      have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      unfold B
      gcongr
      norm_num

end E66Horizon
end

/- Total weight before a block -/
noncomputable section
namespace E66Horizon
open Finset

lemma mass_sqrt_step (a : ℕ) (ha : 1 ≤ a) :
    (1:ℝ) / Real.sqrt a ≤
      2 * (Real.sqrt a - Real.sqrt ((a-1:ℕ):ℝ)) := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hpos : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by linarith)
  rw [Nat.cast_sub ha, Nat.cast_one, div_le_iff₀ hpos]
  have hx := Real.sq_sqrt (show (0:ℝ) ≤ a by positivity)
  have hy := Real.sq_sqrt (show (0:ℝ) ≤ (a:ℝ)-1 by linarith)
  nlinarith [sq_nonneg (Real.sqrt (a:ℝ) - Real.sqrt ((a:ℝ)-1))]

lemma mass_W_step {r : ℝ} {a N : ℕ} (hr : 0 < r) (ha : 1 ≤ a) (h : a ≤ N) :
    W r a ≤ (2*r*Real.sqrt (Real.log (N:ℝ))) *
      (Real.sqrt a - Real.sqrt ((a-1:ℕ):ℝ)) := by
  have hla : 0 ≤ Real.log (a:ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  have ha' : (0:ℝ) < a := by exact_mod_cast (show 0 < a from ha)
  have hlog := Real.sqrt_le_sqrt (Real.log_le_log ha' (by exact_mod_cast h : (a:ℝ) ≤ N))
  unfold W s
  rw [Real.sqrt_div hla]
  calc
    _ ≤ r * (Real.sqrt (Real.log (N:ℝ)) / Real.sqrt a) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog (Real.sqrt_nonneg _)) hr.le
    _ = r * Real.sqrt (Real.log (N:ℝ)) * (1 / Real.sqrt a) := by ring
    _ ≤ r * Real.sqrt (Real.log (N:ℝ)) *
        (2 * (Real.sqrt a - Real.sqrt ((a-1:ℕ):ℝ))) :=
      mul_le_mul_of_nonneg_left (mass_sqrt_step a ha) (by positivity)
    _ = _ := by ring

theorem W_mass {r : ℝ} {N : ℕ} (hr : 0 < r) (hN : 4 ≤ N) :
    (∑ a ∈ range N, W r a) ≤ 4 * r * ((N : ℝ) * s N) := by
  let c := 2*r*Real.sqrt (Real.log (N:ℝ))
  have hc : 0 ≤ c := by unfold c; positivity
  have hsum : ∀ t : ℕ, t ≤ N →
      (∑ a ∈ range t, W r a) ≤ c * Real.sqrt ((t-1:ℕ):ℝ) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [sum_range_succ, Nat.succ_sub_one]
      by_cases hz : t = 0
      · subst t
        simp [W, s]
      have hstep : W r t ≤ c * (Real.sqrt t - Real.sqrt ((t-1:ℕ):ℝ)) :=
        mass_W_step hr (by omega) (by omega)
      linarith [ih (by omega)]
  have hN' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N) : (1:ℝ) ≤ N)
  have hscale : (N:ℝ) * s N = Real.sqrt (Real.log (N:ℝ)) * Real.sqrt N := by
    unfold s
    rw [Real.sqrt_div hlog]
    have hp : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr hN'
    rw [← mul_div_assoc, div_eq_iff hp.ne', mul_assoc, ← sq, Real.sq_sqrt hN'.le, mul_comm]
  have hle : Real.sqrt ((N-1:ℕ):ℝ) ≤ Real.sqrt (N:ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le N 1)
  refine (hsum N le_rfl).trans ((mul_le_mul_of_nonneg_left hle hc).trans ?_)
  rw [hscale]
  unfold c
  have hpos : 0 ≤ r * Real.sqrt (Real.log (N:ℝ)) * Real.sqrt (N:ℝ) := by positivity
  linarith

theorem P_mass {A : Set ℕ} {r : ℝ} {N : ℕ} (hr : 0 < r) (hN : 4 ≤ N)
    (h : |∑ a ∈ range N, (P A a - W r a)| ≤ (N : ℝ) * s N) :
    (∑ a ∈ range N, P A a) ≤ (4*r+1) * ((N : ℝ) * s N) := by
  rw [sum_sub_distrib] at h
  linarith [(abs_le.mp h).2, W_mass hr hN]

end E66Horizon
end

/- The logarithmic main term and the representation function -/
section
open Finset
namespace E66Horizon
open scoped Classical

theorem profile_bound {r : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    |conv n (W r) (W r) - r^2 * Real.pi * Real.log (n : ℝ)| ≤ 18 * r^2 := by
  let gap : ℝ := Real.pi * Real.log (n : ℝ) - ∑ a ∈ Ico 1 n, s a * s (n-a)
  have hgap : 0 ≤ gap ∧ gap ≤ 18 :=
    Conjectures.Erdos.E66LogarithmicProfileConvolution n hn
  have hzero : s 0 = 0 := by simp [s]
  have hsubset : Ico 1 n ⊆ range (n+1) := by
    intro a ha
    rw [mem_Ico] at ha
    exact mem_range.mpr (by omega)
  have hsum : conv n (W r) (W r) = r^2 * ∑ a ∈ Ico 1 n, s a * s (n-a) := by
    unfold conv
    rw [Finset.mul_sum]
    symm
    refine Eq.trans (sum_congr rfl ?_) (sum_subset hsubset ?_)
    · intro a _
      unfold W
      ring
    · intro a ha ha'
      rw [mem_range] at ha
      rw [mem_Ico] at ha'
      have hend : a = 0 ∨ a = n := by omega
      rcases hend with h | h <;> simp [h, W, hzero]
  have hdiff : r^2 * Real.pi * Real.log (n : ℝ) - conv n (W r) (W r) = r^2 * gap := by
    rw [hsum]
    dsimp only [gap]
    ring
  rw [abs_sub_comm, hdiff, abs_of_nonneg (mul_nonneg (sq_nonneg r) hgap.1), mul_comm 18]
  exact mul_le_mul_of_nonneg_left hgap.2 (sq_nonneg _)

theorem count_eq (A : Set ℕ) (n : ℕ) :
    (((range (n+1)).filter (fun a => a ∈ A ∧ n-a ∈ A)).card : ℝ) = conv n (P A) (P A) := by
  rw [Finset.natCast_card_filter, conv]
  refine sum_congr rfl ?_
  intro a _
  by_cases ha : a ∈ A <;> by_cases hb : n-a ∈ A <;> simp [P, ha, hb]

end E66Horizon
end

/- Uniform bounds for the two kinds of rows -/
noncomputable section
namespace E66Horizon
open Finset Filter
open scoped Topology Classical

theorem layer {A : Set ℕ} {r e δ : ℝ} {N : ℕ} (M : Mask A r e N)
    (hr : 0 < r) (he : 0 < e) (hed : e ≤ δ) (hd : δ ≤ 1) (hN : 4 ≤ N)
    (hp : ∀ x ≤ N, |∑ a ∈ range x, (P A a - W r a)| ≤ δ * ((N : ℝ) * s N)) :
    (∀ n ∈ Ico N (3*N), |mixed A r N n| ≤ 10 * (r+1)^2 * δ * Real.log (N : ℝ)) ∧
     ∀ n : ℕ, |same A r N n| ≤ 10 * (r+1)^2 * δ * Real.log (N : ℝ) := by
  have hδ := he.trans_le hed
  have hs := s_nonneg N
  have h0 : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have ht : (N : ℝ) * s N ^ 2 = Real.log (N : ℝ) := by
    rw [sq_s, mul_div_cancel₀ _ h0.ne']
  constructor
  · intro n hn
    have hm := P_mass (A := A) hr hN ((hp N le_rfl).trans
      (mul_le_of_le_one_left (mul_nonneg h0.le hs) hd))
    refine (mixed_bound M hr he (hed.trans hd) hN hn _ (by positivity) hp).trans ?_
    calc
      _ ≤ e * Real.log (N : ℝ) + e * s N * ((4*r+1) * ((N : ℝ) * s N)) +
           δ * ((N : ℝ) * s N) * (6*r*s N) := by
        gcongr
      _ = (e * (4*r+2) + δ * (6*r)) * Real.log (N : ℝ) := by
        rw [← ht]
        ring
      _ ≤ (δ * (4*r+2) + δ * (6*r)) * Real.log (N : ℝ) := by gcongr
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hlog
        rw [← mul_add, mul_comm (10 * (r+1)^2)]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg r]) hδ.le
  · intro n
    exact (same_bound (n := n) M hr he (hed.trans hd) hN).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hed (by positivity)) hlog)

end E66Horizon
end

/- Reconstruction from two consecutive scales -/
noncomputable section
namespace E66Horizon
open Finset Filter

def Rows (A : Set ℕ) (r η : ℝ) (N : ℕ) : Prop :=
  (∀ n ∈ Ico N (3*N), |mixed A r N n| ≤ η * Real.log (N : ℝ)) ∧
  ∀ n : ℕ, |same A r N n| ≤ η * Real.log (N : ℝ)

lemma rows_bound {A : Set ℕ} {r η : ℝ} {m n : ℕ} (hη : 0 ≤ η)
    (hm : 0 < m) (hlo : 2 * m ≤ n) (hhi : n < 4 * m)
    (h₁ : Rows A r η m) (h₂ : Rows A r η (2*m)) :
    |conv n (P A) (P A) - conv n (W r) (W r)| ≤ 5 * η * Real.log (n : ℝ) := by
  have hasm : conv n (P A) (P A) - conv n (W r) (W r) =
      2 * mixed A r (2*m) n + same A r m n +
        (if n+1 < 3*m then 2 * mixed A r m n else 0) :=
    Conjectures.Erdos.E66DyadicRowAssembly (P A) (W r) m n hm hlo hhi
  have hlog (u : ℕ) (hu : 0 < u) (hun : u ≤ n) :
      η * Real.log (u:ℝ) ≤ η * Real.log (n:ℝ) :=
    mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast hun)) hη
  have hL := hlog m hm (by omega)
  have hM := hlog (2*m) (by omega) hlo
  have hfirst := (h₂.1 n (mem_Ico.mpr (by omega))).trans hM
  have hsecond := (h₁.2 n).trans hL
  have hlast : |if n+1 < 3*m then 2 * mixed A r m n else 0| ≤
      2 * (η * Real.log (n:ℝ)) := by
    split
    · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left ((h₁.1 n (mem_Ico.mpr (by omega))).trans hL)
        (by norm_num)
    · rw [abs_zero]
      exact mul_nonneg (by norm_num) ((abs_nonneg _).trans hsecond)
  have hp : |2 * mixed A r (2*m) n + same A r m n| ≤
      2 * (η * Real.log (n:ℝ)) + η * Real.log (n:ℝ) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact add_le_add (mul_le_mul_of_nonneg_left hfirst (by norm_num)) hsecond
  rw [hasm]
  exact (abs_add_le _ _).trans ((add_le_add hp hlast).trans_eq (by ring))

theorem assembly {A : Set ℕ} {r η : ℝ} (hη : 0 ≤ η)
    (h : ∀ᶠ j : ℕ in atTop, Rows A r η (2^j)) :
    ∀ᶠ n : ℕ in atTop, |conv n (P A) (P A) - conv n (W r) (W r)| ≤
      5 * η * Real.log (n : ℝ) := by
  obtain ⟨j₀, hj⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨2^(j₀+1), ?_⟩
  intro n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hlow : j₀ + 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  let j := Nat.log 2 n - 1
  have hj' : j₀ ≤ j := by unfold j; omega
  have heq : Nat.log 2 n = j + 1 := by unfold j; omega
  have hlo := Nat.pow_log_le_self 2 hn'.ne'
  have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < (2:ℕ)) n
  rw [heq, pow_succ] at hlo
  rw [heq, pow_succ, pow_succ] at hhi
  have h₁ := hj j hj'
  have h₂ := hj (j+1) (by omega)
  rw [pow_succ, Nat.mul_comm] at h₂
  exact rows_bound (m := 2^j) hη (by positivity) (by omega) (by omega) h₁ h₂

end E66Horizon
end

/- Removing the error after normalization -/
noncomputable section
namespace E66Horizon
open Finset Filter
open scoped Topology Classical

theorem comparison {A : Set ℕ} {r : ℝ} {ε : ℕ → ℝ} {j₀ : ℕ}
    (hr : 0 < r) (he : ∀ j, 0 < ε j) (ht : Tendsto ε atTop (𝓝 0))
    (h : ∀ j : ℕ, j₀ ≤ j → Nonempty (Mask A r (ε j) (2^j)))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      |conv n (P A) (P A) - conv n (W r) (W r)| ≤ η * Real.log (n : ℝ) := by
  let K := 10 * (r+1)^2
  have hk : 0 < K := by unfold K; positivity
  let δ := min 1 (η / (5*K))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hsmall : 5 * (K * δ) ≤ η := by
    rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 5*K)).mp (min_le_right _ _)
  have hall : ∀ᶠ j : ℕ in atTop, Rows A r (K * δ) (2^j) := by
    filter_upwards [prefix_small hr he ht h δ hδ, ht.eventually (gt_mem_nhds hδ),
      eventually_ge_atTop j₀, eventually_ge_atTop 2] with j hp he' hj hj₂
    have hn : 4 ≤ (2:ℕ)^j := by
      exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj₂
    obtain ⟨M⟩ := h j hj
    exact layer M hr (he j) (le_of_lt he') (min_le_left _ _) hn hp
  filter_upwards [assembly (mul_nonneg hk.le hδ.le) hall, eventually_ge_atTop 1] with n hh hn
  exact hh.trans (mul_le_mul_of_nonneg_right hsmall
    (Real.log_nonneg (by exact_mod_cast hn)))

theorem count_limit {A : Set ℕ} {r : ℝ}
    (hc : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      |conv n (P A) (P A) - conv n (W r) (W r)| ≤ η * Real.log (n : ℝ)) :
    Tendsto (fun n : ℕ => (((Finset.range (n + 1)).filter
        (fun a => a ∈ A ∧ n - a ∈ A)).card : ℝ) / Real.log (n : ℝ))
        atTop (𝓝 (r^2 * Real.pi)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := half_pos hε
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hc (ε / 2) he, eventually_ge_atTop 2,
      hlog.eventually (eventually_gt_atTop (18*r^2/(ε/2)))] with n h hn hlarge
  have hl : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hbudget : 18*r^2 < Real.log (n : ℝ) * (ε/2) := (div_lt_iff₀ he).mp hlarge
  rw [Real.dist_eq, count_eq, div_sub' hl.ne', mul_comm (Real.log (n : ℝ)) (r^2 * Real.pi), abs_div, abs_of_pos hl, div_lt_iff₀ hl]
  refine lt_of_le_of_lt (abs_sub_le _ (conv n (W r) (W r)) _) ?_
  have hb := profile_bound (r := r) hn
  linarith

end E66Horizon
end

theorem Conjectures.Erdos.E66MaskHorizonsLimit : (by
  classical
  exact
    let feasible := fun (r : ℝ) =>
      ∃ (j₀ : ℕ) (ε : ℕ → ℝ), 1 ≤ j₀ ∧ (∀ j, 0 < ε j) ∧
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ J : ℕ, j₀ ≤ J →
        ∃ A : Finset ℕ, A ⊆ Finset.range (2 ^ (J + 1)) ∧
        ∀ j : ℕ, j₀ ≤ j → j ≤ J →
          let N : ℕ := 2 ^ j
          let L := Real.log (N : ℝ)
          let W := fun a : ℕ => r * Real.sqrt (Real.log (a : ℝ) / (a : ℝ))
          ∃ (m q : ℕ) (C : ℕ → Finset ℕ),
          let cell := fun b : ℕ => (b - N) * m / N
          let d := fun i : ℕ => ((C i).card : ℝ) / (q : ℝ)
          1 ≤ m ∧ 1 ≤ q ∧ (m : ℝ) ^ 2 * (q : ℝ) ≤ ε j * (N : ℝ) ∧
          (∀ i : ℕ, i < m → C i ⊆ Finset.range q) ∧
          (∀ b ∈ Finset.Ico N (2 * N),
            (b ∈ A ↔ b % q ∈ C (cell b)) ∧
            |d (cell b) - W b| ≤ ε j * Real.sqrt (L / (N : ℝ))) ∧
          (∀ i k z : ℕ, i < m → k < m → z < q →
            |(((C i).filter (fun x => (z + q - x) % q ∈ C k)).card : ℝ) -
              (q : ℝ) * d i * d k| ≤ ε j * (q : ℝ) * L / (N : ℝ)) ∧
          (∀ n ∈ Finset.Ico N (3 * N),
            |∑ b ∈ Finset.Ico N (min (2 * N) (n + 1)),
              if n - b < N ∧ n - b ∈ A then
                (if b ∈ A then (1 : ℝ) else 0) - d (cell b)
              else 0| ≤ ε j * L)
    ∀ r : ℝ, 0 < r → feasible r →
      ∃ A : Set ℕ, r ^ 2 * Real.pi ≠ 0 ∧
        Filter.Tendsto
          (fun n : ℕ => (((Finset.range (n + 1)).filter
            (fun a => a ∈ A ∧ n - a ∈ A)).card : ℝ) / Real.log (n : ℝ))
          Filter.atTop (nhds (r ^ 2 * Real.pi))) := by
  classical
  intro feasible r hr hf
  obtain ⟨j₀, ε, _, he, ht, hJ⟩ := hf
  have hh : ∀ J : ℕ, j₀ ≤ J → ∃ B : Set ℕ,
      ∀ j : ℕ, j₀ ≤ j → j ≤ J → Nonempty (E66Horizon.Mask B r (ε j) (2^j)) := by
    intro J hJ₀
    obtain ⟨B, _, hB⟩ := hJ J hJ₀
    refine ⟨(B : Set ℕ), ?_⟩
    intro j hj hij
    obtain ⟨m, q, C, hm, hq, hsize, hsub, hmem, hcyc, hrow⟩ := hB j hj hij
    refine ⟨⟨m, q, C, hm, hq, hsize, hsub, hmem, hcyc, ?_⟩⟩
    intro n hn
    refine le_trans (le_of_eq (congrArg abs (Finset.sum_congr rfl ?_))) (hrow n hn)
    intro b hb
    simp only [E66Horizon.P, E66Horizon.d, E66Horizon.cell, Finset.mem_coe]
  obtain ⟨A, hA⟩ := E66Horizon.extract_history hh
  exact ⟨A, mul_ne_zero (pow_ne_zero _ hr.ne') Real.pi_pos.ne',
    E66Horizon.count_limit (E66Horizon.comparison hr he ht hA)⟩
