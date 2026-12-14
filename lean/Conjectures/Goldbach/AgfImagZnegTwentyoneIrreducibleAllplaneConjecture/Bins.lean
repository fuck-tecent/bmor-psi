import Mathlib
import Conjectures.Goldbach.AgfImagZnegTwentyoneIrreducibleAllplaneConjecture.Labels

-- Adapted for the field of discriminant -84 from andrewli06, ed5f9ad1f, Bins.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred21.Sieve

open Mine41 Real SieveCertificate
variable {ι : Type*} {g : ι → ℝ}

def Minor (k D N : ℕ) (A : ℕ → ℝ) : Prop :=
  ∀ n ∈ Icc 1 N, 0 < A n →
    (n:ℝ)*A n < ∑ j ∈ Icc 1 (min n D), k*A (n-j)

theorem pmf_general {k D N : ℕ} {A : ℕ → ℝ}
    {S : ℝ → Finset ι} {K : ℝ → ι → ℕ} {δ : ℝ → ℝ}
    (ha : Minor k D N A)
    (hr : ∀ᶠ L in atTop, Regular g (S L))
    (hi : ∀ᶠ L in atTop, A 0 ≤ pmf g (S L) (K L) 0)
    (hp : ∀ j ∈ Icc 1 D,
        Tendsto (fun L => (j:ℝ)*(∑ i ∈ S L with K L i = j, g i)) atTop (𝓝 (k:ℝ)))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ᶠ L in atTop, ∀ i ∈ S L, 0 < K L i → g i ≤ δ L) :
    ∀ᶠ L in atTop, ∀ n ≤ N, A n ≤ pmf g (S L) (K L) n := by
  have h : ∀ n ≤ N, ∀ᶠ L in atTop, A n ≤ pmf g (S L) (K L) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases hz : n = 0
      · exact hz.symm ▸ hi
      by_cases hpos : 0 < A n
      · have ht : Tendsto (fun L => ∑ j ∈ Icc 1 (min n D),
              (j:ℝ) * (∑ i ∈ S L with K L i = j, g i) * (A (n-j) - δ L))
            atTop (𝓝 (∑ j ∈ Icc 1 (min n D), k*A (n-j))) := by
          apply tendsto_finsetSum
          intro j hj
          have hj' : j ∈ Icc 1 D := by
            obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
            exact mem_Icc.mpr ⟨h₁,(le_min_iff.mp h₂).2⟩
          simpa only [sub_zero] using (hp j hj').mul (hδ.const_sub (A (n-j)))
        have hpast : ∀ᶠ L in atTop, ∀ j ∈ range n, A j ≤ pmf g (S L) (K L) j :=
          (eventually_all_finset _).mpr fun j hj => ih j (mem_range.mp hj) (by
            have := mem_range.mp hj
            omega)
        filter_upwards [hr,hs,hpast,ht.eventually_const_lt
          (ha n (mem_Icc.mpr ⟨by omega,hn⟩) hpos)] with L hreg small past hlt
        have hl := pmf_lower hreg D A (n := n) (fun j hj => past j (mem_range.mpr hj)) small
        exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz) : 0 < (n:ℝ))).mp
          (hlt.le.trans hl)
      filter_upwards [hr] with L hreg
      exact (not_lt.mp hpos).trans (pmf_nonneg hreg _ _)
  simpa only [mem_range,Nat.lt_succ_iff] using
    (eventually_all_finset (range (N+1)) (p := fun n L => A n ≤ pmf g (S L) (K L) n)).mpr
      (fun n hn => h n (by simpa using hn))


end Irred21.Sieve
end

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred21.Sieve

open Mine41 Real SieveCertificate

variable {k : ℕ} {f : Idl → ℝ} {Z : ℕ → ℝ}
theorem first_mass (h : Dimension f k) (hz : Z 0 < exp (-(k:ℝ)*hsum 615)) :
    ∀ᶠ M in atTop, Z 0 ≤ pmf f (band 2 M) (label M) 0 := by
  have hl := h.log_limit (edge_pos 0) (edge_mono (Nat.zero_le 615))
  have he : log (edge 0) = -hsum 615 := by rw [edge,hsum_zero,zero_sub,log_exp]
  rw [edge_last,one_div,log_inv,he,neg_neg] at hl
  have ht := Real.continuous_exp.continuousAt.tendsto.comp hl.neg
  rw [← neg_mul] at ht
  filter_upwards [edge_large,ht.eventually_const_lt hz] with M hm hi
  rw [pmf_zero (h.regular le_rfl M),pos_set hm.1 hm.2]
  dsimp only [Function.comp_apply] at hi
  rw [one_mul,neg_neg,exp_log (h.regular hm.2 M).V_pos] at hi
  exact hi.le

theorem bin_mass (h : Dimension f k) (j : ℕ) (hj : j ∈ Icc 1 615) :
    Tendsto (fun M => (j:ℝ)*(∑ p ∈ band 2 M with label M p = j, f p))
      atTop (𝓝 (k:ℝ)) := by
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  cases j with
  | zero => omega
  | succ j =>
    have ht := (h.total (edge_pos j) (edge_mono (Nat.le_succ j))).const_mul ((j+1:ℕ):ℝ)
    rw [edge_ratio,log_exp,Nat.cast_add,Nat.cast_one,show
      ((j:ℝ)+1) * ((k:ℝ) * (1 / (j+1:ℝ))) = k by field_simp] at ht
    apply ht.congr'
    filter_upwards [edge_large] with M hm
    rw [succ_set hm.1 hm.2 hj₂,Nat.cast_succ]

theorem masses (h : Dimension f k) (hm : Minor k 615 4000 Z)
    (hz : Z 0 < exp (-(k:ℝ)*hsum 615)) :
    ∀ᶠ M in atTop, ∀ n ≤ 4000, Z n ≤ pmf f (band 2 M) (label M) n := by
  refine pmf_general hm (Eventually.of_forall (h.regular le_rfl)) (first_mass h hz) (bin_mass h)
    (shrink (edge_pos 0)) ?_
  filter_upwards [edge_large] with M hm p hp ha
  have hx : p ∈ band (edge 0 * M) M := by rw [← pos_set hm.1 hm.2]; exact mem_filter.mpr ⟨hp,ha⟩
  exact (h.bounds M p hp).2.trans (max_g hx)


def probLow (P : ℕ → ℕ) (n : ℕ) : ℝ := ((P (n+1):ℝ) - 1000000000000) / 10000000000000000
def deltaP (P : ℕ → ℕ) := stepMass P 10000000000000000

def Valid (f : Idl → ℝ) (P : ℕ → ℕ) : Prop :=
  ∀ᶠ M in atTop, ∀ n : ℕ, n ≤ 4000 → ∀ u : ℝ, ((n:ℝ)+39)*M ≤ 615*u →
    probLow P n ≤ cdf f ell (band 2 M) u

theorem valid (h : Dimension f k) {P : ℕ → ℕ} (h₀ : P 0 = 0)
    (ha : Minor k 615 4000 (deltaP P)) (hz : deltaP P 0 < exp (-(k:ℝ)*hsum 615)) :
    Valid f P := by
  filter_upwards [masses h ha hz,rent_total,eventually_gt_atTop (0:ℝ)] with M hm hr hp
  intro n hn u hu
  have hh : (∑ p ∈ band 2 M, f p * rent M p) ≤ 161/10 :=
    le_trans (sum_le_sum fun p hq => mul_le_mul_of_nonneg_right (h.bounds M p hq).2
      (rent_bounds hp hq).1) hr
  have hc := cdf_discrete (h.regular (le_refl 2) M)
    (fun p hq => ⟨(rent_bounds hp hq).1,(rent_bounds hp hq).2.1⟩)
    hh (by norm_num : (0:ℝ) < 615) hp.le (fun p hq => (rent_bounds hp hq).2.2) hu
  have he : probLow P n = (∑ i ∈ range (n+1), deltaP P i) - 1/10000 := by
    unfold deltaP probLow
    rw [sum_step,h₀]
    push_cast
    ring
  rw [he]
  exact le_trans (sub_le_sub_right (sum_le_sum fun i hi =>
    hm i ((Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hn)) _) hc

theorem valid_two : Valid g pTab := valid double_dim low_begin.1
  (by simpa only [Minor,Minorant,Nat.cast_ofNat,deltaP,A] using A_minorant)
  (by simpa only [Nat.cast_ofNat,neg_mul,deltaP,A] using start_lt)

end Irred21.Sieve
