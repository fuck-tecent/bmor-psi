import Conjectures.Cuts.Refute20a9f61063251284452456cd.Charges
import Conjectures.Cuts.Refute20a9f61063251284452456cd.PrimeDefs

noncomputable section
namespace Shift20.Dir
open Finset Filter

def step (m K : ℕ) : ℝ := (Real.log K)^(1 / ((m:ℝ)^2))
def level (m : ℕ) (u : ℝ) (j : ℕ) : ℝ := u^(j*m)
def edge (m : ℕ) (u : ℝ) (j : ℕ) : ℕ := ⌊Real.exp (level m u j)⌋₊
def band (m : ℕ) (u : ℝ) (j : ℕ) := primes (edge m u j)
def low (m P : ℕ) (u : ℝ) (j : ℕ) := band m u j \ primes P
def mid (m P : ℕ) (u : ℝ) := band m u (m-1) \ primes P
def high (m P : ℕ) (u : ℝ) (j : ℕ) := mid m P u \ band m u j

def shell (m : ℕ) (u : ℝ) (j : ℕ) (s : ℝ) : Prop :=
  j < m ∧ (j = 0 ∨ |s| * level m u j ≤ 1) ∧
    (j = m-1 ∨ 1 ≤ |s| * level m u (j+1))

variable {m K P j : ℕ} {u : ℝ}

theorem step_toTop (hm : 0 < m) : Tendsto (step m) atTop atTop := by
  exact (tendsto_rpow_atTop (by positivity : 0 < 1 / ((m:ℝ)^2))).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem step_pow (hm : 0 < m) (hk : 1 ≤ K) : (step m K)^(m*m) = Real.log K := by
  have hl : 0 ≤ Real.log (K:ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hm' : (m:ℝ) ≠ 0 := by positivity
  unfold step
  rw [← Real.rpow_natCast, ← Real.rpow_mul hl, Nat.cast_mul]
  rw [show (1 / (m:ℝ)^2)*(m*m) = 1 by field_simp]
  exact Real.rpow_one _

theorem level_mono (hu : 1 ≤ u) : Monotone (level m u) :=
  fun _ _ hij => pow_le_pow_right₀ hu (Nat.mul_le_mul_right m hij)

theorem level_ge (hu : 1 ≤ u) (m j : ℕ) : 1 ≤ level m u j := one_le_pow₀ hu

theorem level_exp_ge (hu : 1 ≤ u) (m j : ℕ) : 2 ≤ Real.exp (level m u j) :=
  le_trans (by linarith [level_ge hu m j]) (Real.add_one_le_exp _)

theorem edge_mono (hu : 1 ≤ u) : Monotone (edge m u) := by
  intro i j hij
  exact Nat.floor_mono (Real.exp_le_exp.mpr (level_mono hu hij))

theorem edge_one (hu : 1 ≤ u) (m j : ℕ) : 1 ≤ edge m u j := by
  exact Nat.le_floor (by norm_num; linarith [level_ge hu m j])

theorem primes_mono : Monotone primes := by
  intro i j hij p hp
  exact mem_primes.mpr ⟨(mem_primes.mp hp).1, (mem_primes.mp hp).2.trans hij⟩

theorem band_mono (hu : 1 ≤ u) : Monotone (band m u) :=
  primes_mono.comp (edge_mono hu)

theorem high_subset (m P j : ℕ) (u : ℝ) :
    high m P u j ⊆ band m u (m-1) \ band m u j := by
  exact sdiff_subset_sdiff sdiff_subset (le_refl _)

theorem low_subset (m P j : ℕ) (u : ℝ) : low m P u j ⊆ band m u j := sdiff_subset

theorem parts_disjoint (m P j : ℕ) (u : ℝ) : Disjoint (low m P u j) (high m P u j) :=
  disjoint_left.mpr fun _ hl hh => (mem_sdiff.mp hh).2 (low_subset _ _ _ _ hl)

theorem parts_union (hu : 1 ≤ u) (hj : j < m) :
    low m P u j ∪ high m P u j = mid m P u := by
  have hl : band m u j ⊆ band m u (m-1) := band_mono hu (by omega)
  ext p
  constructor
  · intro hx
    rcases mem_union.mp hx with h|h
    · exact mem_sdiff.mpr ⟨hl (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
    exact (mem_sdiff.mp h).1
  · intro hx
    by_cases h : p ∈ band m u j
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hx).2⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)

theorem middle_subset (h : edge m u (m-1) ≤ K) :
    mid m P u ⊆ primes K := Subset.trans sdiff_subset (primes_mono h)

theorem middle_range (h : edge m u (m-1) ≤ K) :
    mid m P u ⊆ Icc (P+1) K := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
  obtain ⟨pp,pl⟩ := mem_primes.mp h₁
  exact mem_Icc.mpr ⟨by by_contra! hl; exact h₂ (mem_primes.mpr ⟨pp,by omega⟩),pl.trans h⟩

theorem shell_exists (hm : 0 < m) (u s : ℝ) : ∃ j, shell m u j s := by
  let A := (range m).filter (fun j => j = 0 ∨ |s| * level m u j ≤ 1)
  have hA : A.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr hm,.inl rfl⟩⟩
  let j := A.max' hA
  have hj : j ∈ A := max'_mem _ _
  obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
  refine ⟨j,mem_range.mp hj₁,hj₂,?_⟩
  by_cases h : j = m - 1
  · exact Or.inl h
  right
  by_contra! hc
  have hx : j+1 ∈ A := mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hj₁; omega),
    .inr hc.le⟩
  have hy : j+1 ≤ j := le_max' _ _ hx
  omega

theorem shell_mem (hu : 1 ≤ u) {s : ℝ} (hs : shell m u j s) (ht : |s| ≤ 14) :
    s ∈ Set.Icc (-14 / level m u j) (14 / level m u j) := by
  have h : |s| * level m u j ≤ 14 := hs.2.1.elim
    (by intro hj; simpa [hj,level] using ht) (by intro h; linarith)
  rw [neg_div]
  exact abs_le.mp ((le_div_iff₀ (by linarith [level_ge hu m j])).mpr h)

structure PrimeData (C : ℝ) : Prop where
  pos : 0 < C
  base : ∀ Z : ℝ, 2 ≤ Z → |S Z 0 - Real.log (Real.log Z)| ≤ C
  low : ∀ Z : ℝ, 2 ≤ Z → ∀ h : ℝ, |h| * Real.log Z ≤ 1 →
      Real.log (Real.log Z) - C ≤ S Z h
  upper : ∀ Z : ℝ, 2 ≤ Z → ∀ h : ℝ, 0 < |h| → |h| ≤ 14 →
      S Z h ≤ Real.log (1 + 1 / |h|) + C

theorem primeData (hp : PrimeControl) : ∃ C, PrimeData C := by
  obtain ⟨C,hC,hp⟩ := hp
  exact ⟨C,hC,fun Z h => (hp Z h).1,fun Z h => (hp Z h).2.1,fun Z h => (hp Z h).2.2⟩

variable {C : ℝ}

theorem harm_zero (x : ℝ) : S x 0 = harm (primes ⌊x⌋₊) := by
  simp [S,harm]

theorem harm_base (hp : PrimeData C) (hk : 2 ≤ K) (he : u^(m*m) = Real.log K) :
    harm (primes K) ≤ (m:ℝ)*m*Real.log u+C := by
  have hh := hp.base K (by exact_mod_cast hk)
  rw [harm_zero,Nat.floor_natCast,← he,Real.log_pow,Nat.cast_mul] at hh
  linarith [(abs_le.mp hh).2]

theorem harm_split (hp : PrimeData C) (hu : 1 ≤ u) (m j : ℕ) :
    |harm (band m u j) - (j:ℝ)*m*Real.log u| ≤ C := by
  have h := hp.base _ (level_exp_ge hu m j)
  rw [harm_zero,Real.log_exp,level,Real.log_pow,Nat.cast_mul] at h
  exact h

theorem harm_mid (hp : PrimeData C) (hu : 1 ≤ u) (hm : 0 < m) (P : ℕ) :
    ((m:ℝ)-1)*m*Real.log u - C - harm (primes P) ≤ harm (mid m P u) := by
  have hh := (abs_le.mp (harm_split hp hu m (m-1))).1
  rw [Nat.cast_sub hm,Nat.cast_one] at hh
  have h : band m u (m-1) ⊆ mid m P u ∪ primes P := by
    intro p h
    by_cases hx : p ∈ primes P
    · exact mem_union_right _ hx
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,hx⟩)
  have hu' := harm_mono h
  unfold harm at hu' ⊢
  rw [sum_union (show Disjoint (mid m P u) (primes P) from disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 hy)] at hu'
  unfold harm at hh
  linarith

end Shift20.Dir

namespace Shift20.Dir

structure Sizes (m K X R z H : ℕ) : Prop where
  hz : 0 < z
  hzk : z ≤ K
  hr : 0 < R
  hx : X ≤ K
  hshort : (z^H)^m * (z^H)^m * R ≤ X
  hrfull : X*R ≤ K
  hl : X*(z^H) ≤ K
  hpair : (z^H)^m * (z^H)^m * (z^H)^m ≤ K
  hextra : highCost K H ≤ 1

end Shift20.Dir
