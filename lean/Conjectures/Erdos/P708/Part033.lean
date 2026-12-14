import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Conjectures.Erdos.P708.Part032

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- DensityPowers.lean
section
namespace Erdos708.ProductClock
open Finset Filter Topology
noncomputable section
namespace DensityTail
def box (N m : ℕ) := ((range (N+1)).filter Nat.Prime) ×ˢ (range m)
def power (u : ℕ × ℕ) := u.1^(u.2+1)
def powers (N m : ℕ) := (box N m).image power
def term (a : ℕ → ℝ) (n : ℕ) : ℝ := a n / (n * Real.log n)
variable {N m n p : ℕ} {a : ℕ → ℝ}
theorem mem_box {u : ℕ × ℕ} :
    u ∈ box N m ↔ u.1 ≤ N ∧ u.1.Prime ∧ u.2 < m := by
  simp [box,and_assoc]
theorem power_inj (N m : ℕ) : Set.InjOn power ↑(box N m) := by
  intro u hu v hv h
  have hp := (mem_box.mp hu).2.1
  have hq := (mem_box.mp hv).2.1
  unfold power at h
  have he := congrArg Nat.minFac h
  rw [hp.pow_minFac (Nat.succ_ne_zero _),hq.pow_minFac (Nat.succ_ne_zero _)] at he
  rw [he] at h
  exact Prod.ext he (Nat.succ.inj (Nat.pow_right_injective hq.two_le h))
theorem covers (hm : N ≤ m) (hn : n ≤ N) (hpow : IsPrimePow n) : n ∈ powers N m := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  change p^(i+1) ≤ N at hn
  have hl : p ≤ p^(i+1) := Nat.le_self_pow (by omega) p
  have hu : i+1 < p^(i+1) := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le _)
  exact mem_image.mpr ⟨(p,i),mem_box.mpr ⟨hl.trans hn,hp,by omega⟩,rfl⟩
theorem outside (hn : n ∈ powers N m) (hout : n ∉ Icc 1 N) :
    N < n ∧ n ≤ N^m ∧ ¬n.Prime := by
  obtain ⟨⟨p,i⟩,hu,rfl⟩ := mem_image.mp hn
  obtain ⟨hle,hp,hk⟩ := mem_box.mp hu
  change p ≤ N at hle
  change p.Prime at hp
  change i < m at hk
  change p^(i+1) ∉ Icc 1 N at hout
  rw [mem_Icc] at hout
  have hs : 0 < p^(i+1) := pow_pos hp.pos _
  refine ⟨by change N < p^(i+1);omega,
    (Nat.pow_le_pow_left hle _).trans (Nat.pow_le_pow_right (hp.pos.trans_le hle) hk),?_⟩
  intro h
  have he := (Nat.Prime.pow_eq_iff h).mp (rfl : p^(i+1) = p^(i+1))
  change p = p^(i+1) ∧ i+1 = 1 at he
  omega
variable (ha : ∀ n : ℕ, a n = if IsPrimePow n then Real.log (Nat.minFac n) else 0)
include ha
theorem nonneg (n : ℕ) : 0 ≤ a n := by
  rw [ha]
  split
  · rename_i hn
    exact (Real.log_pos (by exact_mod_cast (Nat.minFac_prime hn.ne_one).one_lt)).le
  · exact le_rfl
theorem nonneg_term {n : ℕ} (hn : 1 ≤ n) : 0 ≤ term a n :=
  div_nonneg (nonneg ha n) (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hn)))
theorem sum_eq (N m : ℕ) :
    ∑ n ∈ powers N m, term a n =
      ∑ p ∈ (range (N+1)).filter Nat.Prime, ∑ k ∈ range m, (1/(p:ℝ))^(k+1)/(k+1) := by
  rw [powers,sum_image (power_inj N m),box, sum_product]
  refine sum_congr rfl fun p hp ↦ sum_congr rfl fun k _ ↦ ?_
  have hp' := (mem_filter.mp hp).2
  have hpp : IsPrimePow (p^(k+1)) := (isPrimePow_nat_iff _).mpr ⟨p,k+1,hp',by omega,rfl⟩
  have hlog := Real.log_pos (by exact_mod_cast hp'.one_lt : (1:ℝ) < p)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp'.pos
  simp only [term,power,ha,ite_eq_left hpp,hp'.pow_minFac (Nat.succ_ne_zero _),Nat.cast_pow,
    Real.log_pow,Nat.cast_add,Nat.cast_one]
  rw [div_pow,one_pow]
  field_simp
end DensityTail
end
end Erdos708.ProductClock
end

-- DensityGap.lean
section
namespace Erdos708.ProductClock
open Finset Filter Topology
noncomputable section
namespace DensityTail
variable {N m n p : ℕ} {a : ℕ → ℝ}
variable (ha : ∀ n : ℕ, a n = if IsPrimePow n then Real.log (Nat.minFac n) else 0)
variable (hmass : ∀ M : ℕ, ∑ n ∈ (Ioc 250000 M).filter (fun n ↦ ¬n.Prime),
  a n / n ≤ 16/1000)
include ha hmass
theorem gap (hN : 250000 ≤ N) (hm : N ≤ m) :
    ∑ n ∈ powers N m, term a n - ∑ n ∈ Icc 1 N, term a n ∈
      Set.Icc (0:ℝ) ((16/1000)/Real.log N) := by
  let s := powers N m \ Icc 1 N
  have he : ∑ n ∈ powers N m, term a n - ∑ n ∈ Icc 1 N, term a n =
      ∑ n ∈ s, term a n := by
    have hfull : ∑ n ∈ powers N m ∩ Icc 1 N, term a n = ∑ n ∈ Icc 1 N, term a n := by
      refine sum_subset inter_subset_right fun n hn hnot ↦ ?_
      have hf : ¬IsPrimePow n := fun hp ↦ hnot (mem_inter.mpr
        ⟨covers hm (mem_Icc.mp hn).2 hp, hn⟩)
      simp [term,ha,hf]
    rw [←hfull,←sum_sdiff (inter_subset_left : powers N m ∩ Icc 1 N ⊆ powers N m)]
    have hs : powers N m \ (powers N m ∩ Icc 1 N) = s := by
      ext n
      simp [s]
    rw [hs,add_sub_cancel_right]
  rw [he]
  have hs : ∀ n ∈ s, N < n ∧ n ≤ N^m ∧ ¬ n.Prime := fun n hn ↦
    outside (mem_sdiff.mp hn).1 (mem_sdiff.mp hn).2
  constructor
  · exact sum_nonneg fun n hn ↦ nonneg_term ha (by have := (hs n hn).1;omega)
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  calc
    _ ≤ ∑ n ∈ s, (a n / n) / Real.log N := by
      apply sum_le_sum
      intro n hn
      have hx := (hs n hn).1
      rw [term,show a n / ((n:ℝ) * Real.log n) = a n / n / Real.log n by ring]
      exact div_le_div_of_nonneg_left (div_nonneg (nonneg ha n) (by positivity)) hl
        (Real.log_le_log (by positivity) (by exact_mod_cast hx.le))
    _ ≤ _ := by
      rw [show (∑ n ∈ s, a n / n / Real.log N) = (∑ n ∈ s, a n / n) / Real.log N by
        simp only [div_eq_mul_inv,sum_mul]]
      apply div_le_div_of_nonneg_right _ hl.le
      apply le_trans _ (hmass (N^m))
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨hl,hu,hp⟩ := hs n hn
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hN.trans_lt hl,hu⟩,hp⟩
      · exact fun n _ _ ↦ div_nonneg (nonneg ha n) (by positivity)
end DensityTail
end
end Erdos708.ProductClock
end

-- DensitySeries.lean
section
namespace Erdos708.ProductClock
open Finset Filter Topology
noncomputable section
namespace DensityTail
def Series : Prop := ∀ x : ℝ, |x| < 1 →
  HasSum (fun k : ℕ => x^(k+1)/(k+1)) (-Real.log (1-x))
theorem estimate (H : Series) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, a n = if IsPrimePow n then Real.log (Nat.minFac n) else 0)
    (hmass : ∀ M : ℕ, ∑ n ∈ (Ioc 250000 M).filter (fun n ↦ ¬n.Prime),
      a n / n ≤ 16/1000)
    {N : ℕ} (hN : 250000 ≤ N) :
    0 ≤ -Real.log (density N) - (∑ n ∈ Icc 1 N, a n / (n * Real.log n)) ∧
    -Real.log (density N) - (∑ n ∈ Icc 1 N, a n / (n * Real.log n)) ≤ (16/1000)/Real.log N := by
  have hx : ∀ p ∈ (range (N+1)).filter Nat.Prime, |1/(p:ℝ)| < 1 := by
    intro p hp
    have hp' : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    rw [abs_of_nonneg (by positivity)]
    exact (div_lt_iff₀ (by positivity : 0 < (p:ℝ))).mpr (by linarith)
  have hs : Tendsto (fun m ↦ ∑ n ∈ powers N m, term a n)
      atTop (𝓝 (-Real.log (density N))) := by
    rw [density_prod,Real.log_prod (fun p hp ↦ (sub_pos.mpr (abs_lt.mp (hx p hp)).2).ne'),
      ←sum_neg_distrib]
    simp only [sum_eq ha]
    exact tendsto_finsetSum _ fun p hp ↦ (H _ (hx p hp)).tendsto_sum_nat
  have ht := hs.sub_const (∑ n ∈ Icc 1 N, term a n)
  exact isClosed_Icc.mem_of_tendsto ht
    ((eventually_ge_atTop N).mono fun _ hm ↦ gap ha hmass hN hm)
end DensityTail
end
end Erdos708.ProductClock
end

-- DensityActual.lean
section
namespace Erdos708.ProductClock.DensityTail
open Finset
theorem actual_series : Series := fun _ h ↦ Real.hasSum_pow_div_log_of_abs_lt_one h
theorem actual {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, a n = if IsPrimePow n then Real.log (Nat.minFac n) else 0)
    {N : ℕ} (hN : 250000 ≤ N) :
    0 ≤ -Real.log (density N) - (∑ n ∈ Icc 1 N, a n / (n * Real.log n)) ∧
    -Real.log (density N) - (∑ n ∈ Icc 1 N, a n / (n * Real.log n)) ≤ (16/1000)/Real.log N :=
  estimate actual_series ha (PrimeTail.nonprime_mass ha) hN
end Erdos708.ProductClock.DensityTail
end

-- MomentNormalized.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels
noncomputable section
variable {a : ℕ → ℝ} {κ γ : ℝ}
theorem of_mertens (C : FloorCertificate Real.log γ) (H : Elementary a Real.log)
    (W : Weights a) (hk : 0 < κ) (hk' : Real.log κ = -γ) (hm : MertensLimit κ) :
    EulerData a κ γ := by
  have ht : Truncation a := fun _ hn ↦ DensityTail.actual W hn
  have hi := identify hk hk' hm ht
  refine ⟨W,hk,hk',ht,fun n hn ↦ Cancel.identified_error C H hi hn,?_,?_⟩
  · intro n hn
    have he := C.first_bound H (by exact_mod_cast hn : (250000:ℝ) ≤ n)
    unfold Signed
    linarith only [he]
  · intro n hn
    obtain ⟨hl,hu⟩ := (elementary_signed_bounds C H
      (by exact_mod_cast hn : (250000:ℝ) ≤ n)).2.1
    unfold Primitive
    exact ⟨by linarith only [hl],by linarith only [hu]⟩
end
end Erdos708.ProductClock.Moment
end
