import Mathlib
import Conjectures.Erdos.P145.Erdos1951
import Conjectures.Erdos.P145.Sieve

/-!
Gaps between squarefree numbers are smaller than any power, assuming the progression bound
derived from abc (`abc_ap_bound`).

`run_good`: inside the gap `(s i, s (i+1))` there are many starting points `n` such that every
`n + j M` (`j < k`) is divisible by `p ^ 2` for some prime `p > P`.
-/

namespace Erdos145

open Finset

lemma exists_prime_sq_of_not_squarefree {m : ℕ} (hm : 0 < m) (h : ¬ Squarefree m) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ m := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p, hp, hpp⟩ := h
  exact ⟨p, hp, by rw [pow_two]; exact hpp⟩

/-- Many good starting points inside one gap. -/
lemma run_good (k : ℕ) (hk : 1 ≤ k) (i P : ℕ) :
    ∃ G : Finset ℕ, G ⊆ Finset.Ioo (s i) (s (i + 1)) ∧
      (∀ n ∈ G, ∀ j < k, ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ n + j * Mk k) ∧
      ((s (i + 1) - s i : ℕ) : ℝ) / (2 * Mk k) - (k : ℝ) / 2 - 1 - k * P ≤ G.card := by
  set M := Mk k with hMdef
  have hM : 0 < M := Mk_pos k
  set g := s (i + 1) - s i with hg
  have hlt : s i < s (i + 1) := s_strictMono (Nat.lt_succ_self i)
  set len := g - 1 - (k - 1) * M with hlen
  obtain ⟨G, hGsub, hGgood, hGcard⟩ := good_count k hk P (s i + 1) len
  have hmem : ∀ n ∈ G, ∀ j < k, s i < n + j * M ∧ n + j * M < s (i + 1) := by
    intro n hn j hj
    have h1 := Finset.mem_Ico.1 (hGsub hn)
    have hjM : j * M ≤ (k - 1) * M := Nat.mul_le_mul_right M (by omega)
    have hlen0 : 0 < len := by omega
    constructor <;> omega
  refine ⟨G, ?_, ?_, ?_⟩
  · intro n hn
    have := hmem n hn 0 hk
    simp only [zero_mul, add_zero] at this
    exact Finset.mem_Ioo.2 this
  · intro n hn j hj
    obtain ⟨h1, h2⟩ := hmem n hn j hj
    obtain ⟨p, hp, hdvd⟩ := exists_prime_sq_of_not_squarefree (by omega)
      (not_squarefree_of_between h1 h2)
    refine ⟨p, hp, ?_, hdvd⟩
    by_contra hle
    push Not at hle
    exact hGgood n hn j hj p hp hle hdvd
  · have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hlenr : (g : ℝ) - k * M ≤ len := by
      rcases Nat.lt_or_ge (k * M) (g + 1) with h | h
      · have hkM : (k - 1) * M + M = k * M := by
          rw [← Nat.succ_mul]; congr 1; omega
        have : len + k * M ≥ g := by omega
        have : (len : ℝ) + k * M ≥ g := by exact_mod_cast this
        linarith
      · have : (g : ℝ) ≤ k * M := by exact_mod_cast (by omega : g ≤ k * M)
        have : (0 : ℝ) ≤ len := by positivity
        linarith
    have e : (g : ℝ) / (2 * M) - (k : ℝ) / 2 = ((g : ℝ) - k * M) / (2 * M) := by
      field_simp
    have : ((g : ℝ) - k * M) / (2 * M) ≤ (len : ℝ) / (2 * M) :=
      div_le_div_of_nonneg_right hlenr (by positivity)
    linarith

/-- abc-type progression bound implies that gaps are smaller than any power. -/
theorem gap_le_rpow
    (hAP : ∀ k M : ℕ, 0 < k → 0 < M → ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ p : ℕ → ℕ,
      (∀ j < k, (p j).Prime ∧ (p j) ^ 2 ∣ n + j * M) →
      (∏ j ∈ Finset.range k, (p j : ℝ)) ≤ C * (n : ℝ) ^ 2)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₁ : ℕ, ∀ i : ℕ, N₁ ≤ s i → ((s (i + 1) - s i : ℕ) : ℝ) ≤ (s i : ℝ) ^ δ := by
  set k := ⌈3 / δ⌉₊ + 1 with hkdef
  have hk : 1 ≤ k := by omega
  have hkδ : (3 : ℝ) ≤ k * δ := by
    have h1 : 3 / δ ≤ (⌈3 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (k : ℝ) = (⌈3 / δ⌉₊ : ℝ) + 1 := by rw [hkdef]; push_cast; ring
    have h3 : 3 / δ * δ = 3 := by field_simp
    nlinarith
  set M := Mk k with hMdef
  have hM : 0 < M := Mk_pos k
  obtain ⟨C, N₀, hC⟩ := hAP k M (by omega) hM
  set Cp := max C 0
  set W : ℝ := 4 * k * M with hW
  have hWpos : 0 < W := by rw [hW]; have : (0 : ℝ) < M := by exact_mod_cast hM
                           have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                           positivity
  set B : ℝ := 2 * M * (k + 2) + 1 with hB
  have hBpos : 0 < B := by rw [hB]; positivity
  set X : ℝ := max (N₀ : ℝ) (max (B ^ (1 / δ)) (max 1 (4 * Cp * W ^ k + 1))) with hX
  refine ⟨⌈X⌉₊, fun i hi => ?_⟩
  set x : ℝ := (s i : ℝ) with hx
  have hxX : X ≤ x := (Nat.ceil_le.1 hi)
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)
    |>.trans (le_max_right _ _)) hxX
  have hx0 : 0 < x := by linarith
  have hxN : (N₀ : ℝ) ≤ x := le_trans (le_max_left _ _) hxX
  have hxB : B ≤ x ^ δ := by
    have h1 : B ^ (1 / δ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxX
    have h2 : (B ^ (1 / δ)) ^ δ ≤ x ^ δ :=
      Real.rpow_le_rpow (by positivity) h1 hδ.le
    rwa [← Real.rpow_mul hBpos.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at h2
  have hxC : 4 * Cp * W ^ k + 1 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      hxX
  by_contra hcon
  push Not at hcon
  set g := s (i + 1) - s i with hg
  set P := g / (4 * k * M) with hP
  obtain ⟨G, hGsub, hGgood, hGcard⟩ := run_good k hk i P
  -- the good set is nonempty
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hPle : (k : ℝ) * P ≤ (g : ℝ) / (4 * M) := by
    have : ((g / (4 * k * M) : ℕ) : ℝ) ≤ (g : ℝ) / ((4 * k * M : ℕ) : ℝ) := Nat.cast_div_le
    rw [← hP] at this
    push_cast at this
    have e : (k : ℝ) * ((g : ℝ) / (4 * k * M)) = (g : ℝ) / (4 * M) := by field_simp
    calc (k : ℝ) * P ≤ k * ((g : ℝ) / (4 * k * M)) := by gcongr
      _ = _ := e
  have hgB : B < g := lt_of_le_of_lt hxB hcon
  have hcard_pos : (0 : ℝ) < G.card := by
    have e : (g : ℝ) / (2 * M) - (g : ℝ) / (4 * M) = (g : ℝ) / (4 * M) := by field_simp; ring
    have h1 : (k : ℝ) / 2 + 1 < (g : ℝ) / (4 * M) := by
      rw [lt_div_iff₀ (by positivity)]
      rw [hB] at hgB
      nlinarith
    linarith
  have hGne : G.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast hcard_pos
  obtain ⟨n, hn⟩ := hGne
  have hnI := Finset.mem_Ioo.1 (hGsub hn)
  have hgood := hGgood n hn
  choose! p hp using hgood
  have hprod := hC n (by exact_mod_cast (show (N₀ : ℝ) ≤ n by
      have : (s i : ℝ) < n := by exact_mod_cast hnI.1
      linarith)) p (fun j hj => ⟨(hp j hj).1, (hp j hj).2.2⟩)
  -- lower bound for the product
  set y : ℝ := x ^ δ / W with hy
  have hy0 : 0 ≤ y := by positivity
  have hpj : ∀ j ∈ Finset.range k, y ≤ (p j : ℝ) := by
    intro j hj
    have hlt := (hp j (Finset.mem_range.1 hj)).2.1
    have h1 : (g : ℝ) < ((P : ℝ) + 1) * (4 * k * M) := by
      have := Nat.lt_div_mul_add (a := g) (b := 4 * k * M) (by positivity)
      rw [← hP] at this
      have h' : (g : ℝ) < ((P * (4 * k * M) + 4 * k * M : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      linarith
    have h2 : (P : ℝ) + 1 ≤ p j := by exact_mod_cast hlt
    have h3 : x ^ δ / W ≤ (g : ℝ) / W := div_le_div_of_nonneg_right hcon.le hWpos.le
    have h4 : (g : ℝ) / W ≤ p j := by
      rw [div_le_iff₀ hWpos, hW]
      have : (0 : ℝ) ≤ 4 * k * M := by positivity
      nlinarith
    linarith
  have hlow : y ^ k ≤ ∏ j ∈ Finset.range k, (p j : ℝ) := by
    calc y ^ k = ∏ _j ∈ Finset.range k, y := by simp
      _ ≤ ∏ j ∈ Finset.range k, (p j : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => hy0) hpj
  have hyk : x ^ 3 / W ^ k ≤ y ^ k := by
    rw [hy, div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Real.rpow_mul_natCast hx0.le]
    have : x ^ (3 : ℝ) ≤ x ^ (δ * k) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    simpa using this
  have hnx : (n : ℝ) ≤ 2 * x := by
    have h1 : n < s (i + 1) := hnI.2
    have h2 := s_succ_le_two_mul i
    have : n ≤ 2 * s i := by omega
    have : (n : ℝ) ≤ ((2 * s i : ℕ) : ℝ) := by exact_mod_cast this
    simpa [hx] using this
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hup : ∏ j ∈ Finset.range k, (p j : ℝ) ≤ Cp * (4 * x ^ 2) := by
    calc ∏ j ∈ Finset.range k, (p j : ℝ) ≤ C * (n : ℝ) ^ 2 := hprod
      _ ≤ Cp * (n : ℝ) ^ 2 := by gcongr; exact le_max_left _ _
      _ ≤ Cp * (4 * x ^ 2) := by
          have hn2 : (n : ℝ) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
          have hCp : 0 ≤ Cp := le_max_right _ _
          exact mul_le_mul_of_nonneg_left hn2 hCp
  have hWk : 0 < W ^ k := by positivity
  have key : x ^ 3 ≤ 4 * Cp * W ^ k * x ^ 2 := by
    have h := (hyk.trans hlow).trans hup
    rw [div_le_iff₀ hWk] at h
    nlinarith
  have hx2 : 0 < x ^ 2 := by positivity
  have : x ≤ 4 * Cp * W ^ k := by
    have e : x ^ 3 = x * x ^ 2 := by ring
    rw [e] at key
    exact le_of_mul_le_mul_right (by linarith) hx2
  linarith

end Erdos145
