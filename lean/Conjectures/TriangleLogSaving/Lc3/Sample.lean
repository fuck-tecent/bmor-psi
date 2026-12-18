import Conjectures.TriangleLogSaving.Lc3.Angle

namespace LC3
open Finset

namespace SampleAux

lemma weighted_one {m N : ℕ} (hm : m ≤ N) (hN : 100 ≤ N)
    (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    ‖a m * ((Real.sqrt m / Real.sqrt N : ℝ):ℂ)‖ ≤ 1 := by
  have hp : 0 < Real.sqrt N := by positivity
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hl := Real.sqrt_le_sqrt (show (m:ℝ) ≤ N by exact_mod_cast hm)
  exact (mul_le_of_le_one_left (by positivity) (ha m)).trans ((div_le_one hp).mpr hl)

lemma scale_point {N D n m : ℕ} (hN : 100 ≤ N) (hn : (N:ℝ)/4 ≤ n)
    (hd : Nat.dist n m ≤ D) (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (he : a n = a m) :
    ‖a n - (Real.sqrt N:ℂ)/(Real.sqrt n:ℂ) *
      (a m * ((Real.sqrt m / Real.sqrt N:ℝ):ℂ))‖ ≤ 4*(D:ℝ)/N := by
  have hnp : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hns : (Real.sqrt n:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos_of_pos hnp).ne'
  have hNs : (Real.sqrt N:ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos_of_pos (show 0 < (N:ℝ) by positivity)).ne'
  have heq : a n - (Real.sqrt N:ℂ)/(Real.sqrt n:ℂ) *
      (a m * ((Real.sqrt m / Real.sqrt N:ℝ):ℂ)) =
      a m * ((1 - Real.sqrt m / Real.sqrt n : ℝ):ℂ) := by
    rw [he, Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div]
    field_simp
  rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha m)).trans (near_scale N D n m hN hn hd)

lemma one (N D : ℕ) (hN : 100≤N) (d : ℝ) (hd : 0<d)
    (hle : d ≤ 1/(1000*Real.log N)) (hδ : 400*(N:ℝ)*d*Real.log N ≤ D)
    (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hs : ∀ n ∉ Finset.Icc (N/2) N, a n=0) (x : ℝ) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∀ n ∈ Finset.Icc 2 (N^43),
      (((N:ℝ)/4 ≤ n → n ≤ 2*N → (∀ m : ℕ, Nat.dist n m ≤ D → a n = a m) →
        close (u N n) x d → ‖a n - (Real.sqrt N:ℂ)/(Real.sqrt n:ℂ)*z‖ ≤ 4*(D:ℝ)/N) ∧
      ((¬ ((N:ℝ)/4 ≤ n ∧ n ≤ 2*N)) → close (u N n) x (1/(1000*Real.log N)) → z = 0)) := by
  by_cases h : ∃ m ∈ Icc (N/2) N, close (u N m) x d
  · obtain ⟨m,hm,hc⟩ := h
    refine ⟨a m * ((Real.sqrt m / Real.sqrt N:ℝ):ℂ),
      weighted_one (mem_Icc.mp hm).2 hN a ha, ?_⟩
    intro n hn
    have hg := geo N D hN d hd hle hδ x n m hn hm hc
    constructor
    · intro h1 _ hh hc'
      have hm' := hg.2 hc'
      exact scale_point hN h1 hm' a ha (hh m hm')
    · intro hnot hc'
      exact False.elim (hnot (hg.1 hc'))
  · refine ⟨0,by simp,?_⟩
    intro n _
    constructor
    · intro _ _ _ hc
      have hn : n ∉ Icc (N/2) N := fun hmem => h ⟨n,hmem,hc⟩
      rw [hs n hn, mul_zero,sub_zero,norm_zero]
      positivity
    · exact fun _ _ => rfl

end SampleAux

theorem sample (N D Q : ℕ) (hN : 100≤N) (d : ℝ) (hd : 0<d)
    (hle : d ≤ 1/(1000*Real.log N)) (hδ : 400*(N:ℝ)*d*Real.log N ≤ D)
    (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hs : ∀ n ∉ Finset.Icc (N/2) N, a n=0) :
    ∃ w : Fin Q → ℂ, (∀ j, ‖w j‖≤1) ∧ ∀ n ∈ Finset.Icc 2 (N^43), ∀ j : Fin Q,
      (((N:ℝ)/4 ≤ n → n ≤ 2*N → (∀ m : ℕ, Nat.dist n m ≤ D → a n = a m) →
        close (u N n) ((j.val:ℝ)/Q) d → ‖a n - (Real.sqrt N:ℂ)/(Real.sqrt n:ℂ)*w j‖ ≤ 4*(D:ℝ)/N) ∧
      ((¬ ((N:ℝ)/4 ≤ n ∧ n ≤ 2*N)) → close (u N n) ((j.val:ℝ)/Q) (1/(1000*Real.log N)) → w j = 0)) := by
  choose w hw using (fun j : Fin Q =>
    SampleAux.one N D hN d hd hle hδ a ha hs ((j.val:ℝ)/Q))
  exact ⟨w, fun j => (hw j).1, fun n hn j => (hw j).2 n hn⟩

end LC3
