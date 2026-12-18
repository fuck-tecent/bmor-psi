import Conjectures.Goldbach.Gs08MissProbability
import Conjectures.Goldbach.Gs08RadiusWindow
import Conjectures.Goldbach.Gs08CoverageBudget

open MeasureTheory Conjectures.Goldbach

theorem Conjectures.Goldbach.Gs08DensityToCover : (by
  classical
  exact
    let H := fun (p : ℕ) (a d t : ℝ) => ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d; ∀ n : ℕ, 65536 ≤ n → Even n → let P := (Finset.Ico 3 n).filter Nat.Prime; let k := Nat.log 2 n + 1; let C := P.filter (fun p => n < 2*p ∧ n-p ∈ P); let d := (k:ℝ)^3/n; n ≤ C.card*k^2 → ∀ a : ℕ → ℝ, (∀ p ∈ C, a p ∈ Set.Ico (0:ℝ) 1) → 1-1/(k:ℝ) < (MeasureTheory.volume {t : ℝ | t ∈ (Set.Icc (0:ℝ) 1) ∧ ∃ p ∈ C, H p (a p) d t}).toReal) := by
  classical
  intro H n hn he P k C d hc a ha
  obtain ⟨hk, hw⟩ := Gs08RadiusWindow n hn he
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk' : (17:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith only [hk']
  have hc' : (n:ℝ) ≤ C.card*(k:ℝ)^2 := by exact_mod_cast hc
  have hcard : 0 < C.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hc
    omega
  have hd : 0 < d := by unfold d; positivity
  have hu : d < 1/2 := by
    have h : 2*(k:ℝ)^3 < n := by exact_mod_cast hw
    exact (div_lt_iff₀ hn').mpr (by linarith only [h])
  have hp (p : ℕ) (h : p ∈ C) : p.Prime :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  have hr (p : ℕ) (h : p ∈ C) : (n:ℝ)/2 ≤ p := by
    have hh : (n:ℝ) < 2*p := by exact_mod_cast (Finset.mem_filter.mp h).2.1
    linarith only [hh]
  let X := fun t => ∑ p ∈ C, if H p (a p) d t then (1:ℝ) else 0
  let A := {t : ℝ | t ∈ Set.Icc (0:ℝ) 1 ∧ ∃ p ∈ C, H p (a p) d t}
  let Z := {t : ℝ | t ∈ Set.Icc (0:ℝ) 1 ∧ X t = 0}
  have hz : volume.real Z < 1/(k:ℝ) :=
    lt_of_le_of_lt (Gs08MissProbability C a d (fun p h => ⟨(hp p h).pos, ha p h⟩)
      hd hu (n/2) (by positivity) hr
      (fun p h q g => (Nat.coprime_primes (hp p h) (hp q g)).mpr) (by positivity))
      (Gs08CoverageBudget k n C.card hk' hn' hc')
  have eq : A ∪ Z = Set.Icc (0:ℝ) 1 := by
    ext t
    constructor
    · rintro (h|h) <;> exact h.1
    · intro ht
      by_cases hit : ∃ p ∈ C, H p (a p) d t
      · exact Or.inl ⟨ht,hit⟩
      · exact Or.inr ⟨ht, Finset.sum_eq_zero fun p h => ite_eq_right fun e => hit ⟨p,h,e⟩⟩
  have h := measureReal_union_le (μ := volume) A Z
  rw [eq, Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one] at h
  change 1-1/(k:ℝ) < volume.real A
  linarith only [hz,h]
