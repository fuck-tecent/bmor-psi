import Mathlib

open Finset
namespace FourMass
noncomputable section

def idx (k : ℕ) := 4*(k+1)

def pick (r : ZMod 4) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod 4) = r then f n else 0

def cross (f : ℕ → ℝ) (N : ℕ) := ∑ n ∈ range (N+1),
  (pick 1 f n * pick (-1) f (N-n) + pick (-1) f n * pick 1 f (N-n))

def restricted (f : ℕ → ℝ) (N : ℕ) := ∑ n ∈ range (N+1),
  if N.Coprime n then f n * f (N-n) else 0

private theorem idx_inj : Function.Injective idx := by intro i j h; unfold idx at h; omega

private theorem distinct_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : (p+q).Coprime p := Nat.coprime_self_add_left.mpr
      ((Nat.coprime_primes hp hq).mpr hne).symm

private theorem pick_pair (i j : ZMod 4) (f : ℕ → ℝ) (n m : ℕ) :
    pick i f n * pick j f m = if (n.Prime ∧ (n:ZMod 4)=i) ∧ (m.Prime ∧ (m:ZMod 4)=j) then f n*f m else 0 := by
  unfold pick
  split_ifs <;> simp_all

theorem cross_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (N : ℕ) :
    cross f N ≤ restricted f N := by
  apply sum_le_sum
  intro n hn
  have hN : n + (N-n) = N := by have := mem_range.mp hn; omega
  have hne : (1:ZMod 4) ≠ -1 := by decide
  have hc {i j : ZMod 4} (hij : i ≠ j)
      (h : n.Prime ∧ (n:ZMod 4) = i) (k : (N-n).Prime ∧ ((N-n:ℕ):ZMod 4) = j) : N.Coprime n :=
    hN ▸ distinct_coprime h.1 k.1 (fun he => hij (h.2.symm.trans ((congrArg (fun t : ℕ => (t : ZMod 4)) he).trans k.2)))
  have hnon : 0 ≤ (if N.Coprime n then f n * f (N-n) else 0) := ite_nonneg (mul_nonneg (hf _) (hf _)) le_rfl
  rw [pick_pair,pick_pair]
  split_ifs with a b c b c c c
  all_goals first
    | exact (hne (a.1.2.symm.trans b.1.2)).elim
    | exact (c (hc hne a.1 a.2)).elim
    | exact (c (hc hne.symm b.1 b.2)).elim
    | simp [mul_nonneg (hf _) (hf _)]
  · exact (b (hc hne a.1 a.2)).elim
  · rename_i positive
    exact (c (hc hne.symm positive.1 positive.2)).elim

private theorem off (f : ℕ → ℝ) (N : ℕ) (h : N ∉ Set.range idx) : cross f N = 0 := by
  apply sum_eq_zero
  intro n hn
  have hN : n+(N-n)=N := by have := mem_range.mp hn; omega
  have hnot {i j : ZMod 4} (hz : i+j=0) (a : n.Prime ∧ (n:ZMod 4)=i)
      (b : (N-n).Prime ∧ ((N-n:ℕ):ZMod 4)=j) : False := by
    have hc : (N : ZMod 4) = 0 := by
      calc (N : ZMod 4) = (n : ZMod 4)+((N-n:ℕ):ZMod 4) := by rw [← Nat.cast_add, hN]
           _ = 0 := by rw [a.2,b.2,hz]
    have hd := (ZMod.natCast_eq_zero_iff N 4).mp hc
    apply h
    obtain ⟨k,hk⟩ := hd
    exact ⟨k-1, by unfold idx; have := a.1.pos; omega⟩
  rw [pick_pair,pick_pair]
  split_ifs with a b b
  all_goals first
    | exact (hnot (i:=1) (j:=-1) (by norm_num) a.1 a.2).elim
    | exact (hnot (i:=-1) (j:=1) (by norm_num) b.1 b.2).elim
    | exact add_zero _

theorem compare {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hs : Summable f) :
    Summable (fun k => restricted f (idx k)) ∧
    2*((∑' n, pick 1 f n)*(∑' n, pick (-1) f n)) ≤ ∑' k, restricted f (idx k) := by
  have hrestr : Summable (restricted f) := by
    apply Summable.of_nonneg_of_le _ _ (summable_sum_mul_range_of_summable_norm' hs.norm hs hs.norm hs)
    · intro N
      exact sum_nonneg (fun n _ => ite_nonneg (mul_nonneg (hf _) (hf _)) le_rfl)
    · intro N
      apply sum_le_sum
      intro n _
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hf _) (hf _)
  have hp (r : ZMod 4) : Summable (pick r f) := hs.of_nonneg_of_le
    (fun n => ite_nonneg (hf _) le_rfl) (fun n => by unfold pick; split_ifs <;> simp [hf])
  have hpair (r s : ZMod 4) := hasSum_sum_range_mul_of_summable_norm (hp r).norm (hp s).norm
  have hc : HasSum (cross f) (2*((∑' n, pick 1 f n)*(∑' n, pick (-1) f n))) := by
    change HasSum (fun N => cross f N) _
    simpa only [cross, sum_add_distrib, Pi.add_apply, two_mul, mul_comm (∑' n, pick (-1) f n)] using (hpair 1 (-1)).add (hpair (-1) 1)
  have hr := hrestr.comp_injective idx_inj
  refine ⟨hr, ?_⟩
  rw [← hc.tsum_eq, ← idx_inj.tsum_eq (f := cross f) (fun N hN => by_contra fun h => hN (off f N h))]
  exact (hc.summable.comp_injective idx_inj).tsum_le_tsum (fun k => cross_le hf _) hr

end
end FourMass
