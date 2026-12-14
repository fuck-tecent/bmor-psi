import Conjectures.LonelyRunner.CoreForbiddenOverlap.Measure
import Conjectures.LonelyRunner.CoreForbiddenOverlap.Numeric
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.LinearCombination

open Set MeasureTheory
open scoped Classical BigOperators
noncomputable section
namespace CoreOverlap

def strip (N i : ℕ) : Set ℝ := Ioo ((i:ℝ)/N) (((i:ℝ)+1)/N)

theorem strip_iff {t : ℝ} {N i : ℕ} (hn : 0 < N) :
    t ∈ strip N i ↔ (i:ℝ) < t*N ∧ t*N < i + 1 := by
  have hn' : (0:ℝ) < N := by positivity
  simp only [strip, Set.mem_Ioo, div_lt_iff₀ hn', lt_div_iff₀ hn']

theorem strip_sub {N i : ℕ} (hn : 0 < N) (hi : i < N) :
    strip N i ⊆ Ioo (0:ℝ) 1 := by
  intro t ht
  have hn' : (0:ℝ) < N := by positivity
  have h : (i:ℝ) + 1 ≤ N := by exact_mod_cast hi
  exact ⟨lt_of_le_of_lt (by positivity : (0:ℝ) ≤ (i:ℝ)/N) ht.1,
    ht.2.trans_le ((div_le_iff₀ hn').mpr (by simpa using h))⟩

theorem strip_disjoint {N i j : ℕ} (hn : 0 < N) (hne : i ≠ j) :
    Disjoint (strip N i) (strip N j) := by
  apply Set.disjoint_left.mpr
  intro t hi hj
  obtain ⟨hi₁, hi₂⟩ := (strip_iff hn).mp hi
  obtain ⟨hj₁, hj₂⟩ := (strip_iff hn).mp hj
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith
  · have hh : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith

theorem grid_count {N : ℕ} (hn : 0 < N) (S : Set ℝ) (hS : S ⊆ Ioo (0:ℝ) 1)
    (p : ℕ → Prop) [DecidablePred p]
    (h : ∀ i < N, ∀ t ∈ strip N i, t ∈ S ↔ p i) :
    vol S * N = (((Finset.range N).filter p).card:ℝ) := by
  let T := (Finset.range N).filter p
  have hn' : (0:ℝ) < N := by positivity
  have hlt {i : ℕ} (hi : i ∈ T) : i < N :=
    Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hnull : ∀ᵐ t : ℝ ∂volume, t ∉ Set.range (fun i : ℕ => (i:ℝ)/N) := by
    rw [ae_iff]
    simp only [not_not]
    exact (Set.countable_range (fun i : ℕ => (i:ℝ)/N)).measure_zero volume
  have he : S =ᵐ[volume] ⋃ i ∈ T, strip N i := by
    filter_upwards [hnull] with t ht
    change t ∈ S ↔ t ∈ ⋃ i ∈ T, strip N i
    simp only [Set.mem_iUnion]
    constructor
    · intro hs
      obtain ⟨ht₀,ht₁⟩ := hS hs
      let i := ⌊t*(N:ℝ)⌋₊
      have hi : (i:ℝ) ≤ t*N := Nat.floor_le (by positivity)
      have hti : (i:ℝ) < t*N := hi.lt_of_ne fun e =>
        ht ⟨i,(div_eq_iff hn'.ne').mpr e⟩
      have hin : i < N := by
        have : (i:ℝ) < (N:ℝ) := hti.trans (by simpa using
          (mul_lt_mul_of_pos_right ht₁ hn'))
        exact_mod_cast this
      have hc : t ∈ strip N i :=
        (strip_iff hn).mpr ⟨hti,Nat.lt_floor_add_one _⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin,(h i hin t hc).mp hs⟩,hc⟩
    · rintro ⟨i,hi,ht'⟩
      exact (h i (hlt hi) t ht').mpr (Finset.mem_filter.mp hi).2
  have hd : Set.PairwiseDisjoint (↑T : Set ℕ) (strip N) :=
    fun _ _ _ _ hne => strip_disjoint hn hne
  have hs (i : ℕ) : volume.real (strip N i) = 1/N := by
    rw [strip, Real.volume_real_Ioo_of_le (by gcongr; linarith)]
    ring
  rw [vol, measureReal_congr he, measureReal_biUnion_finset hd
    (fun _ _ => measurableSet_Ioo) (fun i hi => smallVol (strip_sub hn (hlt hi)))]
  simp_rw [hs]
  rw [Finset.sum_const, nsmul_eq_mul]
  change (T.card : ℝ) * (1/N) * N = T.card
  field_simp

def slot (w : ℕ) (i : ℤ) : Prop :=
  ∃ k : ℤ, -(w:ℤ) ≤ i - 20*w*k ∧ i - 20*w*k < w

theorem slot_iff {w : ℕ} (hw : 0 < w) (i : ℤ) :
    slot w i ↔ (i + w) % (20*(w:ℤ)) < 2*w := by
  have hw' : (0:ℤ) < w := by exact_mod_cast hw
  constructor
  · rintro ⟨k,h₁,h₂⟩
    have haux : (i + w) % (20*(w:ℤ)) =
        (i + w - 20*w*k) % (20*(w:ℤ)) := by
      rw [Int.sub_mul_emod_self_left]
    rw [haux, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · intro h
    refine ⟨(i+w)/(20*(w:ℤ)), ?_⟩
    have h₁ := Int.emod_nonneg (i + w) (by omega : (20:ℤ)*w ≠ 0)
    have h₂ := Int.emod_add_mul_ediv (i + w) (20*(w:ℤ))
    constructor <;> omega

theorem slot_nat {w : ℕ} (hw : 0 < w) (i : ℕ) :
    slot w i ↔ (i + w) % (20*w) < 2*w := by
  rw [slot_iff hw]
  norm_cast

theorem slot_hit {w v : ℕ} (hw : 0 < w) {x : ℝ} {i : ℤ}
    (lo : (i:ℝ) < 20 * w * ((v:ℝ)*x))
    (hi : 20 * w * ((v:ℝ)*x) < i + 1) : hits v x ↔ slot w i := by
  have hw' : (0:ℝ) < w := by positivity
  have hp : (0:ℝ) < 20 * w := by positivity
  rw [hits, rho_iff]
  constructor
  · rintro ⟨k,h₁,h₂⟩
    have ha : -(w:ℝ) + 20*w*k < (i:ℝ) + 1 := by
      linarith only [hi, mul_le_mul_of_nonneg_left h₁ hp.le]
    have hb : (i:ℝ) < (w:ℝ) + 20*w*k := by
      linarith only [lo, mul_le_mul_of_nonneg_left h₂ hp.le]
    have ha' : -(w:ℤ) + 20*w*k < i + 1 := by exact_mod_cast ha
    have hb' : i < (w:ℤ) + 20*w*k := by exact_mod_cast hb
    exact ⟨k,by omega,by omega⟩
  · rintro ⟨k,h₁,h₂⟩
    have ha : -(w:ℝ) + 20*w*k ≤ (i:ℝ) := by
      exact_mod_cast (by omega : -(w:ℤ) + 20*w*k ≤ i)
    have hb : (i:ℝ) + 1 ≤ (w:ℝ) + 20*w*k := by
      exact_mod_cast (by omega : i+1 ≤ (w:ℤ) + 20*w*k)
    refine ⟨k, ?_, ?_⟩
    · apply le_of_mul_le_mul_left _ hp
      linarith only [lo,ha]
    · apply le_of_mul_le_mul_left _ hp
      linarith only [hi,hb]

theorem slot_grid {v w N i : ℕ} {t : ℝ} (hn : 0 < N)
    (hw : 0 < w) (he : N = 20*w*v) (ht : t ∈ strip N i) (l : ℕ) :
    hits v (t - (l:ℝ)/N) ↔ slot w ((i:ℤ)-l) := by
  have hn' : (N:ℝ) ≠ 0 := by positivity
  obtain ⟨lo,hi⟩ := (strip_iff hn).mp ht
  have h₁ : (N:ℝ) = 20*(w:ℝ)*v := by exact_mod_cast he
  have heq : 20 * w * ((v:ℝ)*(t - (l:ℝ)/N)) = t*N - l := by
    calc
      _ = (t - (l:ℝ)/N) * (20*w*v) := by ring
      _ = t*N - l := by rw [← h₁]; field_simp
  apply slot_hit hw <;> rw [heq] <;> push_cast <;> linarith

theorem slot_grid_zero {v w N i : ℕ} {t : ℝ} (hn : 0 < N)
    (hw : 0 < w) (he : N = 20*w*v) (ht : t ∈ strip N i) :
    hits v t ↔ slot w i := by
  simpa using slot_grid hn hw he ht 0

theorem sumTo_eq (n : ℕ) (f : ℕ → ℕ) :
    sumTo n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

end CoreOverlap
