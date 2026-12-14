import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.ReverseStrip
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.ReverseDefs

/-! Finite margins for the grid and disjoint accumulation of strip masses. -/

noncomputable section
namespace Wang2.Reverse

open Finset WangSieve Dyadic2k.RI Filter Topology

variable {N K d i : ℕ} {δ ε v : ℝ} {P : Finset ℕ} {X Y : ℕ → ℝ}

private lemma entry_budget {a b : ℝ} (hi : 0 < i) (hb : 0 ≤ b) (h : a ≠ 0 → i*a < b) :
    ∀ᶠ e : ℝ in 𝓝 0, a ≤ (1-e) / i * b := by
  by_cases ha : a = 0
  · filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1)] with e he
    rw [ha]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (show e < 1 from he).le)
      (Nat.cast_nonneg _)) hb
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  have hx : a < (1 - (0:ℝ))/i*b := by
    rw [sub_zero,div_mul_eq_mul_div,one_mul,lt_div_iff₀ hi',mul_comm]
    exact h ha
  have hc : Continuous (fun e : ℝ => (1-e)/i*b) := by fun_prop
  exact (hc.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ he => le_of_lt he

def fee (K : ℕ) (X : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j ≤ 3*K then 1 else X (j-K)

theorem Table.fee_nonneg (h : Table K X Y) (j : ℕ) : 0 ≤ fee K X j := by
  unfold fee
  split
  · norm_num
  · exact h.x0 _

structure Margin (K : ℕ) (X Y : ℕ → ℝ) (ε : ℝ) : Prop where
  lower : ∀ i ∈ Icc (2*K) (8*K), X i ≤ (1-ε)/i * ∑ j ∈ Ioc i (8*K), Y (j-K)
  upper : ∀ i ∈ Icc K (8*K), Y i ≤ (1-ε)/i * ∑ j ∈ Ioc i (8*K), fee K X j

theorem Table.margin (h : Table K X Y) : ∃ ε : ℝ, 0 < ε ∧ Margin K X Y ε := by
  have hk := h.hk
  have hl : ∀ᶠ e : ℝ in 𝓝 0, ∀ i ∈ Icc (2*K) (8*K),
      X i ≤ (1-e)/i * ∑ j ∈ Ioc i (8*K), Y (j-K) := by
    rw [eventually_all_finset]
    intro i hi
    have ht := mem_Icc.mp hi
    exact entry_budget (by omega) (sum_nonneg fun _ _ => h.y0 _) (h.xs i hi)
  have hu : ∀ᶠ e : ℝ in 𝓝 0, ∀ i ∈ Icc K (8*K),
      Y i ≤ (1-e)/i * ∑ j ∈ Ioc i (8*K), fee K X j := by
    rw [eventually_all_finset]
    intro i hi
    exact entry_budget (hk.trans_le (mem_Icc.mp hi).1)
      (sum_nonneg fun _ _ => h.fee_nonneg _) (h.ys i hi)
  obtain ⟨e,⟨he,hf⟩,hp⟩ := ((hl.and hu).filter_mono nhdsWithin_le_nhds
    |>.and (self_mem_nhdsWithin : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Set.Ioi 0)).exists
  exact ⟨e,hp,he,hf⟩

def StripLaw (N K : ℕ) (δ ε : ℝ) : Prop :=
  ∀ v : ℝ, δ ≤ v → ∀ i ∈ Icc K (8*K), ∀ j ∈ Ioc i (8*K),
    ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ 2 < p) →
    (∀ k ∈ Ioc i (8*K), strip N K k v ⊆ P) →
    (1-ε)/(i:ℝ)*rosserDensityProduct P ≤
      ∑ p ∈ strip N K j v, (1/((p:ℝ)-1))*rosserDensityProduct (P.filter (· < p))

theorem V_nonneg (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) : 0 ≤ rosserDensityProduct P :=
  prod_nonneg fun p hp => sub_nonneg.mpr (phiWeight_bounds (hP p hp).2).2

theorem Window.accumulate (w : Window N K i d δ v P) (hN : 1 < (N:ℝ)) (hδ : 0 < δ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) (hK : 0 < K)
    (hi : i ∈ Icc K (8*K)) (hw : StripLaw N K δ ε)
    {F G : ℕ → ℝ} {b : ℝ} (hF : ∀ p ∈ P, 0 ≤ F p) (hG : ∀ j, 0 ≤ G j)
    (hb : b ≤ (1-ε)/i * ∑ j ∈ Ioc i (8*K), G j)
    (h : ∀ j ∈ Ioc i (8*K), ∀ p ∈ strip N K j v,
      rosserDensityProduct (P.filter (· < p)) * G j ≤ F p) :
    rosserDensityProduct P * b ≤ ∑ p ∈ P, (1/((p:ℝ)-1)) * F p := by
  have hc {j : ℕ} (hj : j ∈ Ioc i (8*K)) := w.cover hN hδ (hK.trans_le (mem_Icc.mp hi).1) hj
  have hun : (Ioc i (8*K)).biUnion (fun j => strip N K j v) ⊆ P := by
    intro p hp
    obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp hp
    exact hc hj hpj
  have hn (p : ℕ) (hp : p ∈ P) : 0 ≤ 1/((p:ℝ)-1) :=
    (phiWeight_bounds (hP p hp).2).1
  refine le_trans (mul_le_mul_of_nonneg_left hb (V_nonneg hP)) ?_
  rw [← mul_assoc,mul_comm (rosserDensityProduct P),mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hun (fun p hp _ =>
    mul_nonneg (hn p hp) (hF p hp)))
  rw [sum_biUnion (strips_disjoint hN (hδ.le.trans (w.small hN)))]
  refine sum_le_sum fun j hj => ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (hw v (w.small hN) i hi j hj P hP (fun _ hk => hc hk)) (hG j)) ?_
  rw [sum_mul]
  apply sum_le_sum
  intro p hp
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h j hj p hp) (hn p (hc hj hp))

end Wang2.Reverse
