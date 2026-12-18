import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 全阶类对的弱 L1 尾界回接

对有限集 `s` 上的实值函数 `f`，按 `f` 从大到小枚举 `s` 为无重复列表 `l`。
对任意正值元素，利用弱 L1 条件可得第 `j` 大元素不超过 `M / (j + 1)`；
再结合调和数归纳界 `∑_{j < 2^k} 1 / (j + 1) ≤ 1 + k` 与壳层类对计数 `s.card ≤ N^2 ≤ 2^k`，
立即得出 `∑_{i ∈ s} f i ≤ (1 + k) * M`。
-/

namespace Conjectures.EhMomentFrontier.EhPairTailRecoveryAux

open Finset BigOperators

/-- 调和数在二幂截断上的归纳上界：`∑_{j < 2^k} 1 / (j + 1) ≤ 1 + k`。 -/
private theorem harmonic_pow_two_le (k : ℕ) :
    ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 + (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.range (2 ^ (k + 1)) =
        Finset.range (2 ^ k) ∪ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have hle : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
      omega
    have hdisj : Disjoint (Finset.range (2 ^ k)) (Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have := Finset.mem_range.mp hj1
      have := (Finset.mem_Ico.mp hj2).1
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ j ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ),
        (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 := by
      have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      have hle : ∑ j ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ),
            (1 : ℝ) / ((j : ℝ) + 1) ≤
          ∑ _j ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ),
            (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_ge : 2 ^ k ≤ j := (Finset.mem_Ico.mp hj).1
        apply one_div_le_one_div_of_le hpos
        have hcast : ((2 ^ k : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge
        linarith
      have hcard : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
        rw [Nat.card_Ico, Nat.pow_succ]
        omega
      rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div, div_self hpos.ne'] at hle
      exact hle
    push_cast
    linarith

/-- 任意有限集均可按实值函数 `f` 非增排列为一个无重复列表。 -/
private theorem exists_sorted_list {α : Type*} [DecidableEq α] (f : α → ℝ) :
    ∀ n : ℕ, ∀ s : Finset α, s.card = n →
      ∃ l : List α, l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ s) ∧ l.Pairwise (fun a b => f b ≤ f a) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    refine ⟨[], List.nodup_nil, ?_, List.Pairwise.nil⟩
    intro a
    simp [Finset.card_eq_zero.mp hs]
  | succ n ih =>
    intro s hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm, hmax⟩ := s.exists_max_image f hne
    have hcard' : (s.erase m).card = n := by
      rw [Finset.card_erase_of_mem hm, hs]
      omega
    obtain ⟨l, hnodup, hmem, hpair⟩ := ih (s.erase m) hcard'
    refine ⟨m :: l, ?_, ?_, ?_⟩
    · rw [List.nodup_cons]
      exact ⟨fun h => (Finset.mem_erase.mp ((hmem m).mp h)).1 rfl, hnodup⟩
    · intro a
      rw [List.mem_cons, hmem, Finset.mem_erase]
      by_cases ha : a = m
      · subst ha
        simp [hm]
      · simp [ha]
    · rw [List.pairwise_cons]
      exact ⟨fun b hb => hmax b (Finset.mem_of_mem_erase ((hmem b).mp hb)), hpair⟩

/-- 对任意有限集 `s`，若满足一致弱 L1 尾界且 `s.card ≤ 2^k`，则总和不超过 `(1 + k) * M`。 -/
private theorem sum_le_of_weak_tail {α : Type*} (s : Finset α) (f : α → ℝ) (M : ℝ) (hM : 0 < M)
    (htail : ∀ u : ℝ, 0 < u → u * ((s.filter (fun i => u ≤ f i)).card : ℝ) ≤ M)
    (k : ℕ) (hcard : s.card ≤ 2 ^ k) :
    (∑ i ∈ s, f i) ≤ (1 + (k : ℝ)) * M := by
  classical
  obtain ⟨l, hnodup, hmem, hsorted⟩ := exists_sorted_list f s.card s rfl
  have htoFinset : l.toFinset = s := by
    ext a
    rw [List.mem_toFinset, hmem]
  have hlen : l.length = s.card := by
    rw [← htoFinset, List.toFinset_card_of_nodup hnodup]
  have hsum_eq : (∑ i ∈ s, f i) = ∑ j : Fin l.length, f (l[j]) := by
    have h1 : (∑ i ∈ s, f i) = (l.map f).sum := by
      rw [← htoFinset, List.sum_toFinset _ hnodup]
    rw [h1]
    have h2 : l.map f = List.ofFn (fun j : Fin l.length => f (l[j])) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [h2, List.sum_ofFn]
  -- 对每个位置 `j`，证明 `f (l[j]) ≤ M / (j + 1)`。
  have hpt : ∀ j : Fin l.length, f (l[j]) ≤ M / ((j.1 : ℝ) + 1) := by
    intro j
    by_cases hpos : 0 < f (l[j])
    · let g : Fin (j.1 + 1) → α := fun t => l[t.1]'(Nat.lt_of_lt_of_le t.2 j.2)
      have hsub : Finset.univ.image g ⊆ s.filter (fun i => f (l[j]) ≤ f i) := by
        intro x hx
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
        have ht_le : t.1 ≤ j.1 := Nat.lt_succ_iff.mp t.2
        have ht_lt : t.1 < l.length := Nat.lt_of_lt_of_le t.2 j.2
        refine Finset.mem_filter.mpr ⟨(hmem _).mp (List.getElem_mem ht_lt), ?_⟩
        rcases eq_or_lt_of_le ht_le with heq | hlt
        · simp [g, heq]
        · exact List.pairwise_iff_getElem.mp hsorted t.1 j.1 ht_lt j.2 hlt
      have hinj : Function.Injective g := by
        intro a b hab
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
      have hcnt : j.1 + 1 ≤ (s.filter (fun i => f (l[j]) ≤ f i)).card := by
        calc
          j.1 + 1 = (Finset.univ : Finset (Fin (j.1 + 1))).card := by simp
          _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (s.filter (fun i => f (l[j]) ≤ f i)).card := Finset.card_le_card hsub
      have hweak := htail (f (l[j])) hpos
      have hcntR : (j.1 : ℝ) + 1 ≤ ((s.filter (fun i => f (l[j]) ≤ f i)).card : ℝ) := by
        exact_mod_cast hcnt
      rw [le_div_iff₀ (by positivity)]
      calc
        f (l[j]) * ((j.1 : ℝ) + 1)
            ≤ f (l[j]) * ((s.filter (fun i => f (l[j]) ≤ f i)).card : ℝ) :=
              mul_le_mul_of_nonneg_left hcntR hpos.le
        _ ≤ M := hweak
    · have hle0 : f (l[j]) ≤ 0 := le_of_not_gt hpos
      exact hle0.trans (by positivity)
  -- 逐项求和并放缩到 `2^k` 截断调和数。
  have hsum_le : ∑ j : Fin l.length, f (l[j]) ≤
      M * ∑ j ∈ Finset.range l.length, (1 : ℝ) / ((j : ℝ) + 1) := by
    calc
      ∑ j : Fin l.length, f (l[j])
          ≤ ∑ j : Fin l.length, M / ((j.1 : ℝ) + 1) := Finset.sum_le_sum fun j _ => hpt j
      _ = ∑ j ∈ Finset.range l.length, M / ((j : ℝ) + 1) :=
            Fin.sum_univ_eq_sum_range (fun j : ℕ => M / ((j : ℝ) + 1)) l.length
      _ = M * ∑ j ∈ Finset.range l.length, (1 : ℝ) / ((j : ℝ) + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
  have hmono : ∑ j ∈ Finset.range l.length, (1 : ℝ) / ((j : ℝ) + 1) ≤
      ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / ((j : ℝ) + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (hlen.symm ▸ hcard)) (fun _ _ _ => by positivity)
  rw [hsum_eq]
  calc
    ∑ j : Fin l.length, f (l[j])
        ≤ M * ∑ j ∈ Finset.range l.length, (1 : ℝ) / ((j : ℝ) + 1) := hsum_le
    _ ≤ M * ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / ((j : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hmono hM.le
    _ ≤ M * (1 + (k : ℝ)) := mul_le_mul_of_nonneg_left (harmonic_pow_two_le k) hM.le
    _ = (1 + (k : ℝ)) * M := by ring

/-- 壳层 `N/2 < q ≤ N` 与互素剩余类 `1 ≤ a ≤ max 1 q` 组成的类对总数不超过 `N²`。 -/
private theorem shell_pair_card_le (N : ℕ) :
    ((Finset.Ioc (N / 2) N).sigma
      (fun q => (Finset.Icc 1 (max 1 q)).filter (fun a => Nat.Coprime a q))).card ≤ N ^ 2 := by
  rw [Finset.card_sigma]
  have hterm : ∀ q ∈ Finset.Ioc (N / 2) N,
      ((Finset.Icc 1 (max 1 q)).filter (fun a => Nat.Coprime a q)).card ≤ N := by
    intro q hq
    obtain ⟨hq_lo, hq_hi⟩ := Finset.mem_Ioc.mp hq
    have hq1 : 1 ≤ q := by omega
    have hmax : max 1 q = q := max_eq_right hq1
    calc
      ((Finset.Icc 1 (max 1 q)).filter (fun a => Nat.Coprime a q)).card
          ≤ (Finset.Icc 1 (max 1 q)).card := Finset.card_filter_le _ _
      _ = q := by rw [hmax, Nat.card_Icc]; omega
      _ ≤ N := hq_hi
  calc
    ∑ q ∈ Finset.Ioc (N / 2) N,
        ((Finset.Icc 1 (max 1 q)).filter (fun a => Nat.Coprime a q)).card
        ≤ ∑ _q ∈ Finset.Ioc (N / 2) N, N := Finset.sum_le_sum hterm
    _ = (Finset.Ioc (N / 2) N).card * N := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ N * N := by
          apply Nat.mul_le_mul_right
          rw [Nat.card_Ioc]
          omega
    _ = N ^ 2 := by ring

end Conjectures.EhMomentFrontier.EhPairTailRecoveryAux

/-- 全阶类对的弱 L1 尾界回接定理。 -/
theorem Conjectures.EhMomentFrontier.EhPairTailRecovery : (by
  classical
  exact ∀ (N : ℕ) (f : (Σ _ : ℕ, ℕ) → ℝ) (M : ℝ), 0 < M →
    let G := fun q : ℕ => (Finset.Icc 1 (max 1 q)).filter (fun a => Nat.Coprime a q)
    let s := (Finset.Ioc (N/2) N).sigma G
    (∀ u : ℝ, 0 < u → u * ((s.filter (fun i => u ≤ f i)).card : ℝ) ≤ M) → ∀ k : ℕ, N^2 ≤ 2^k →
    (∑ i ∈ s, f i) ≤ (1+(k:ℝ))*M) := by
  intro N f M hM G s htail k hk
  exact Conjectures.EhMomentFrontier.EhPairTailRecoveryAux.sum_le_of_weak_tail s f M hM htail k
    ((Conjectures.EhMomentFrontier.EhPairTailRecoveryAux.shell_pair_card_le N).trans hk)
