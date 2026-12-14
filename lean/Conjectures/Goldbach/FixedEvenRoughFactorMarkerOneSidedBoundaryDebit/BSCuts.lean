import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BSRegion
open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace Marker
open PrimeSimplex Debit
variable {k d x n : ℕ} {b δ : ℝ} {A : Finset (Fin d)}

def test (A : Finset (Fin d)) (b : ℝ) (x : ℕ) (p : Fin d → ℕ) :=
  (∀ i, ν ≤ t x (p i)) ∧ ∑ i ∈ A, t x (p i) ≤ b

def window (A : Finset (Fin d)) (b : ℝ) (x : ℕ) :=
  (distinct (base d) x).filter (test A b x)

lemma log_low {a : ℝ} (ha : a < 1) :
    ∀ᶠ x : ℕ in atTop, ∀ n ∈ Ioc (x/2) x, a < t x n := by
  filter_upwards [eventually_ge_atTop 2,(logHalf.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (lt_mem_nhds ha)] with x hx hh n hn
  have he : (x:ℝ)/2 < n := by
    rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show x < n*2 by have := (mem_Ioc.mp hn).1;omega)
  exact lt_of_lt_of_le hh (div_le_div_of_nonneg_right (log_le_log (by positivity) he.le)
    (Real.log_natCast_nonneg _))

lemma t_le (hx : 2 ≤ x) (hn : n ∈ Ioc (x/2) x) (p : ℕ) : t x p ≤ t n p := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have h : 1 < n := by omega
  exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg _)
    (log_pos (by exact_mod_cast h))
    (log_le_log (by positivity) (Nat.cast_le.mpr hu))

lemma t_eq (hx : 2 ≤ x) (hn : n ∈ Ioc (x/2) x) (p : ℕ) : t x p = t n p * t x n := by
  have h : 1 < n := by have := (mem_Ioc.mp hn).1;omega
  have hl := log_pos (by exact_mod_cast h : (1:ℝ) < n)
  unfold t
  field_simp

lemma squeeze (A : Finset (Fin d)) (hb : 0 < b) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, distinct (face A (ν+δ) b) x ⊆ window A b x ∧
      window A b x ⊆ distinct (face A ν (b+δ)) x := by
  have hν := ν_pos
  filter_upwards [eventually_ge_atTop 2,log_low (show ν/(ν+δ) < 1 from
    (div_lt_one (by positivity)).mpr (by linarith)),log_low (show b/(b+δ) < 1 from
    (div_lt_one (by positivity)).mpr (by linarith))] with x hx h₁ h₂
  constructor
  · intro p hp
    obtain ⟨hp,hj⟩ := mem_filter.mp hp
    obtain ⟨hpr,hn,hf⟩ := mem_ordered.mp hp
    obtain ⟨hl,hh,hu⟩ := face_iff.mp hf
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_ordered.mpr ⟨hpr,hn,
      base_iff.mpr ⟨fun i => le_trans (le_add_of_nonneg_right hδ.le) (hl i),hh⟩⟩,hj⟩,?_,?_⟩
    · intro i
      rw [t_eq hx hn]
      have haux := (div_lt_iff₀ (by positivity)).mp (h₁ _ hn)
      exact (haux.le.trans_eq (mul_comm ..)).trans
        (mul_le_mul_of_nonneg_right (hl i) (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)))
    exact (sum_le_sum (fun i _ => t_le hx hn (p i))).trans hu
  intro p hp
  obtain ⟨hp,_,hu⟩ := mem_filter.mp hp
  obtain ⟨hp,hj⟩ := mem_filter.mp hp
  obtain ⟨hpr,hn,hf⟩ := mem_ordered.mp hp
  obtain ⟨hl,hh⟩ := base_iff.mp hf
  refine mem_filter.mpr ⟨mem_ordered.mpr ⟨hpr,hn,face_iff.mpr ⟨hl,hh,?_⟩⟩,hj⟩
  have ht := h₂ _ hn
  have htn := lt_trans (by positivity : 0 < b/(b+δ)) ht
  have haux := (div_lt_iff₀ (by positivity)).mp ht
  apply le_of_mul_le_mul_right _ htn
  rw [sum_mul]
  change ∑ i ∈ A, t (num p) (p i) * t x (num p) ≤ _
  rw [sum_congr (s₂:=A) rfl (fun i _ => (t_eq hx hn (p i)).symm)]
  exact hu.trans (haux.le.trans_eq (mul_comm ..))

lemma window_limit {A : Finset (Fin (k+1))} (hb : 0 < b) :
    Tendsto (fun x => units x (window A b x)) atTop (𝓝 (mass (face A ν b))) := by
  let r := fun n : ℕ => (1:ℝ)/(n+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < r n := by unfold r;positivity
  have hν := hr.const_add ν
  have hβ := hr.const_add b
  rw [add_zero] at hν hβ
  have hl := mass_tendsto A hν (tendsto_const_nhds (x:=b))
    (fun n => le_add_of_nonneg_right (hp n).le) (fun _ => le_rfl)
  have hu := mass_tendsto A (tendsto_const_nhds (x:=ν)) hβ
    (fun _ => le_rfl) (fun n => le_add_of_nonneg_right (hp n).le)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨n,hn⟩ := (hl.eventually (lt_mem_nhds ha)).exists
    have ht := (unique_limit (A:=A) (b:=b) (le_add_of_nonneg_right (hp n).le)).eventually
      (lt_mem_nhds hn)
    filter_upwards [eventually_ge_atTop 2,ht,squeeze A hb (hp n)] with x hx he hs
    exact he.trans_le (units_mono hx hs.1)
  intro a ha
  obtain ⟨n,hn⟩ := (hu.eventually (gt_mem_nhds ha)).exists
  have ht := (unique_limit (A:=A) (b:=b+r n) le_rfl).eventually (gt_mem_nhds hn)
  filter_upwards [eventually_ge_atTop 2,ht,squeeze A hb (hp n)] with x hx he hs
  exact (units_mono hx hs.2).trans_lt he

end Marker
end
