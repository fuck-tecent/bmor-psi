import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Conjectures.QuadraticPrimes.FiLineAveragingCommutationAux

private lemma weighted_cauchy_schwarz {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i) * (∑ i ∈ s, u i * v i ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, u i * u j * (v i - v j) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hu i hi) (hu j hj)) (sq_nonneg _)
  have hterm : ∀ i j, u i * u j * (v i - v j) ^ 2 =
      (u i * v i ^ 2) * u j + u i * (u j * v j ^ 2) - 2 * ((u i * v i) * (u j * v j)) := by
    intro i j
    ring
  have hid : (∑ i ∈ s, ∑ j ∈ s, u i * u j * (v i - v j) ^ 2) =
      2 * ((∑ i ∈ s, u i) * (∑ i ∈ s, u i * v i ^ 2) - (∑ i ∈ s, u i * v i) ^ 2) := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma summable_finset_sum_real {α ι : Type*} (s : Finset ι) (g : ι → α → ℝ)
    (hg : ∀ i ∈ s, Summable (g i)) :
    Summable (fun x => ∑ i ∈ s, g i x) ∧
      (∑' x, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∑' x, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert a s ha ih =>
      have ha_sum : Summable (g a) := hg a (Finset.mem_insert_self a s)
      have hs_sum : ∀ i ∈ s, Summable (g i) := fun i hi =>
        hg i (Finset.mem_insert_of_mem hi)
      obtain ⟨hsum_s, htsum_s⟩ := ih hs_sum
      have heq : (fun x => ∑ i ∈ insert a s, g i x) = fun x => g a x + ∑ i ∈ s, g i x := by
        funext x
        exact Finset.sum_insert ha
      rw [heq]
      refine ⟨ha_sum.add hsum_s, ?_⟩
      rw [ha_sum.tsum_add hsum_s, htsum_s, Finset.sum_insert ha]

private lemma norm_E (t : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
  have harg : (2 : ℂ) * Real.pi * Complex.I * t = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma E_mul_E (t s : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * t) * Complex.exp (2 * Real.pi * Complex.I * s) =
      Complex.exp (2 * Real.pi * Complex.I * (t + s : ℝ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma diff_support_finite (r : ℤ → ℂ) (hr : (Function.support r).Finite) :
    (Function.support (fun k => r k - r (k - 1))).Finite := by
  refine (hr.union (hr.image (fun m : ℤ => m + 1))).subset ?_
  intro k hk
  simp only [Function.mem_support, ne_eq] at hk
  by_cases h1 : r k = 0
  · right
    refine ⟨k - 1, ?_, by ring⟩
    simp only [Function.mem_support, ne_eq]
    intro h2
    exact hk (by rw [h1, h2, sub_self])
  · left
    exact h1

private lemma diff_fourier_step (t : ℝ) (r : ℤ → ℂ) (hr : (Function.support r).Finite) :
    (Complex.exp (2 * Real.pi * Complex.I * t) - 1) *
        (∑' k : ℤ, r k * Complex.exp (2 * Real.pi * Complex.I * (k * t : ℝ))) =
      -(∑' k : ℤ, (r k - r (k - 1)) * Complex.exp (2 * Real.pi * Complex.I * (k * t : ℝ))) := by
  let E := fun u : ℝ => Complex.exp (2 * Real.pi * Complex.I * u)
  change (E t - 1) * (∑' k : ℤ, r k * E (k * t)) = -(∑' k : ℤ, (r k - r (k - 1)) * E (k * t))
  have hsum1 : Summable (fun k : ℤ => r k * E (k * t)) := by
    refine summable_of_ne_finset_zero (s := hr.toFinset) fun k hk => ?_
    have hrk : r k = 0 := by
      by_contra hne
      exact hk (hr.mem_toFinset.mpr hne)
    rw [hrk, zero_mul]
  have hsum_shift : Summable (fun k : ℤ => r (k - 1) * E (k * t)) := by
    let e : ℤ ≃ ℤ := Equiv.subRight (1 : ℤ)
    have hcomp : (fun k : ℤ => r (k - 1) * E (k * t)) =
        (fun m : ℤ => E t * (r m * E (m * t))) ∘ e := by
      funext k
      simp only [Function.comp_apply, e, Equiv.subRight_apply]
      have hphase : E t * E (((k - 1 : ℤ) : ℝ) * t) = E ((k : ℝ) * t) := by
        dsimp only [E]
        rw [E_mul_E]
        congr 1
        push_cast
        ring
      calc
        r (k - 1) * E ((k : ℝ) * t) = r (k - 1) * (E t * E (((k - 1 : ℤ) : ℝ) * t)) := by
          rw [hphase]
        _ = E t * (r (k - 1) * E (((k - 1 : ℤ) : ℝ) * t)) := by ring
    rw [hcomp]
    exact (e.summable_iff).mpr (hsum1.mul_left (E t))
  have hEt_mul : E t * (∑' k : ℤ, r k * E (k * t)) = ∑' k : ℤ, r (k - 1) * E (k * t) := by
    rw [← tsum_mul_left]
    let e : ℤ ≃ ℤ := Equiv.subRight (1 : ℤ)
    rw [← e.tsum_eq (fun m : ℤ => E t * (r m * E (m * t)))]
    refine tsum_congr fun k => ?_
    simp only [e, Equiv.subRight_apply]
    have hphase : E t * E (((k - 1 : ℤ) : ℝ) * t) = E ((k : ℝ) * t) := by
      dsimp only [E]
      rw [E_mul_E]
      congr 1
      push_cast
      ring
    calc
      E t * (r (k - 1) * E (((k - 1 : ℤ) : ℝ) * t))
          = r (k - 1) * (E t * E (((k - 1 : ℤ) : ℝ) * t)) := by ring
      _ = r (k - 1) * E ((k : ℝ) * t) := by rw [hphase]
  calc
    (E t - 1) * (∑' k : ℤ, r k * E (k * t))
        = E t * (∑' k : ℤ, r k * E (k * t)) - (∑' k : ℤ, r k * E (k * t)) := by ring
    _ = (∑' k : ℤ, r (k - 1) * E (k * t)) - (∑' k : ℤ, r k * E (k * t)) := by rw [hEt_mul]
    _ = ∑' k : ℤ, (r (k - 1) * E (k * t) - r k * E (k * t)) := (hsum_shift.tsum_sub hsum1).symm
    _ = ∑' k : ℤ, -((r k - r (k - 1)) * E (k * t)) := by
          refine tsum_congr fun k => by ring
    _ = -(∑' k : ℤ, (r k - r (k - 1)) * E (k * t)) := tsum_neg

end Conjectures.QuadraticPrimes.FiLineAveragingCommutationAux

open Conjectures.QuadraticPrimes.FiLineAveragingCommutationAux in
theorem Conjectures.QuadraticPrimes.FiLineAveragingCommutation : (let dot := fun x y : ℤ × ℤ => x.1*y.1 + x.2*y.2
let N := fun x => dot x x
let E := fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t)
∀ (q a : ℤ) (v : ℤ × ℤ) (p : ℤ → ℂ), 1 ≤ q → (Function.support p).Finite →
let w := (-v.2, v.1)
let S := fun (z : ℤ × ℤ) (k : ℤ) => z + (k*q) • w
let P := fun (f : ℤ × ℤ → ℂ) z => ∑' k : ℤ, p k * f (S z k)
let M := fun (f : ℤ × ℤ → ℂ) z => if Int.ModEq q (N z * N w) a then f z else 0
(∀ (z : ℤ × ℤ) (k A B C : ℤ),
  let Q := fun x : ℤ × ℤ => A*x.1^2 + 2*B*x.1*x.2 + C*x.2^2
  dot (S z k) v = dot z v ∧ Int.ModEq q (N (S z k)) (N z) ∧ Int.ModEq q (Q (S z k)) (Q z)) ∧
(∀ f, P (M f) = M (P f)) ∧
(∀ f : ℤ × ℤ → ℂ, Summable (fun z => ‖f z‖^2) →
  (∑' z, ‖P f z‖^2) ≤ (∑' k, ‖p k‖)^2 * ∑' z, ‖f z‖^2) ∧
(∀ (f : ℤ × ℤ → ℂ) (z : ℤ × ℤ) (L K : ℕ),
  (∑' k, p k) = 1 → Function.support p ⊆ Set.Ico 0 (K : ℤ) →
  Function.support (fun i => f (S z i)) ⊆ Set.Ico 0 (L : ℤ) →
  let m := ∑ i ∈ Finset.range L, f (S z i)
  Function.support (fun i => P f (S z i)) ⊆ Set.Ico (-(K : ℤ)) (L : ℤ) ∧
  (∑' i, P f (S z i)) = m ∧
  ‖m‖^2 ≤ ((L : ℝ) + K) * ∑' i, ‖P f (S z i)‖^2) ∧
(∀ (j : ℕ) (t : ℝ), 1 ≤ j →
  let D := fun (r : ℤ → ℂ) (k : ℤ) => r k - r (k-1)
  ‖E t - 1‖^j * ‖∑' k, p k * E (k*t)‖ ≤ ∑' k, ‖(D^[j] p) k‖)) := by
  intro dot N E q a v p hq hp_fin w S P M
  have hpart1 : ∀ (z : ℤ × ℤ) (k A B C : ℤ),
      let Q := fun x : ℤ × ℤ => A * x.1 ^ 2 + 2 * B * x.1 * x.2 + C * x.2 ^ 2
      dot (S z k) v = dot z v ∧ Int.ModEq q (N (S z k)) (N z) ∧ Int.ModEq q (Q (S z k)) (Q z) := by
    intro z k A B C Q
    have hQ : ∀ A' B' C' : ℤ,
        Int.ModEq q
          (A' * (S z k).1 ^ 2 + 2 * B' * (S z k).1 * (S z k).2 + C' * (S z k).2 ^ 2)
          (A' * z.1 ^ 2 + 2 * B' * z.1 * z.2 + C' * z.2 ^ 2) := by
      intro A' B' C'
      rw [Int.modEq_iff_dvd]
      refine ⟨-(2 * A' * z.1 * k * (-v.2) + A' * k ^ 2 * q * (-v.2) ^ 2 +
          2 * B' * z.1 * k * v.1 + 2 * B' * z.2 * k * (-v.2) +
          2 * B' * k ^ 2 * q * (-v.2) * v.1 +
          2 * C' * z.2 * k * v.1 + C' * k ^ 2 * q * v.1 ^ 2), ?_⟩
      simp only [S, w, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    refine ⟨?_, ?_, hQ A B C⟩
    · simp only [dot, S, w, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · have hN := hQ 1 0 1
      simpa only [N, dot, one_mul, mul_zero, zero_mul, add_zero, sq] using hN
  refine ⟨hpart1, ?_, ?_, ?_, ?_⟩
  · intro f
    funext z
    dsimp only [P, M]
    have hmod : ∀ k : ℤ, Int.ModEq q (N (S z k) * N w) a ↔ Int.ModEq q (N z * N w) a := by
      intro k
      have hN : Int.ModEq q (N (S z k)) (N z) := (hpart1 z k 0 0 0).2.1
      have hNw : Int.ModEq q (N (S z k) * N w) (N z * N w) := hN.mul_right (N w)
      exact ⟨fun h => hNw.symm.trans h, fun h => hNw.trans h⟩
    by_cases hz : Int.ModEq q (N z * N w) a
    · simp only [hz, ↓reduceIte]
      refine tsum_congr fun k => ?_
      have hk : Int.ModEq q (N (S z k) * N w) a := (hmod k).mpr hz
      simp only [hk, ↓reduceIte]
    · simp only [hz, ↓reduceIte]
      have hzero : ∀ k : ℤ, p k * (if Int.ModEq q (N (S z k) * N w) a then f (S z k) else 0) = 0 := by
        intro k
        have hk : ¬ Int.ModEq q (N (S z k) * N w) a := fun h => hz ((hmod k).mp h)
        simp only [hk, ↓reduceIte, mul_zero]
      simp only [hzero, tsum_zero]
  · intro f hf
    let Fp : Finset ℤ := hp_fin.toFinset
    have hp0 : ∀ k : ℤ, k ∉ Fp → p k = 0 := by
      intro k hk
      by_contra hne
      exact hk (hp_fin.mem_toFinset.mpr hne)
    have hP_eq : ∀ z : ℤ × ℤ, P f z = ∑ k ∈ Fp, p k * f (S z k) := by
      intro z
      exact tsum_eq_sum fun k hk => by rw [hp0 k hk, zero_mul]
    have hnorm_p : (∑' k : ℤ, ‖p k‖) = ∑ k ∈ Fp, ‖p k‖ :=
      tsum_eq_sum fun k hk => by rw [hp0 k hk, norm_zero]
    have hpt : ∀ z : ℤ × ℤ,
        ‖P f z‖ ^ 2 ≤ (∑ k ∈ Fp, ‖p k‖) * ∑ k ∈ Fp, ‖p k‖ * ‖f (S z k)‖ ^ 2 := by
      intro z
      have h1 : ‖P f z‖ ≤ ∑ k ∈ Fp, ‖p k‖ * ‖f (S z k)‖ := by
        rw [hP_eq z]
        calc
          ‖∑ k ∈ Fp, p k * f (S z k)‖ ≤ ∑ k ∈ Fp, ‖p k * f (S z k)‖ := norm_sum_le _ _
          _ = ∑ k ∈ Fp, ‖p k‖ * ‖f (S z k)‖ := by
                refine Finset.sum_congr rfl fun k _ => norm_mul _ _
      have h2 : ‖P f z‖ ^ 2 ≤ (∑ k ∈ Fp, ‖p k‖ * ‖f (S z k)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact h2.trans (weighted_cauchy_schwarz Fp (fun k => ‖p k‖) (fun k => ‖f (S z k)‖)
        (fun k _ => norm_nonneg _))
    have hf_shift : ∀ k : ℤ,
        Summable (fun z : ℤ × ℤ => ‖f (S z k)‖ ^ 2) ∧
          (∑' z : ℤ × ℤ, ‖f (S z k)‖ ^ 2) = ∑' z : ℤ × ℤ, ‖f z‖ ^ 2 := by
      intro k
      let ek : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.addRight ((k * q) • w)
      have hek : (fun z : ℤ × ℤ => ‖f (S z k)‖ ^ 2) = (fun z : ℤ × ℤ => ‖f z‖ ^ 2) ∘ ek := by
        funext z
        rfl
      rw [hek]
      exact ⟨(ek.summable_iff).mpr hf, ek.tsum_eq (fun z : ℤ × ℤ => ‖f z‖ ^ 2)⟩
    obtain ⟨hsum_inner, htsum_inner⟩ :=
      summable_finset_sum_real Fp (fun k z => ‖p k‖ * ‖f (S z k)‖ ^ 2)
        (fun k _ => (hf_shift k).1.mul_left ‖p k‖)
    have hsum_rhs : Summable (fun z : ℤ × ℤ =>
        (∑ k ∈ Fp, ‖p k‖) * ∑ k ∈ Fp, ‖p k‖ * ‖f (S z k)‖ ^ 2) :=
      hsum_inner.mul_left _
    have hsum_lhs : Summable (fun z : ℤ × ℤ => ‖P f z‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun z => sq_nonneg _) hpt hsum_rhs
    calc
      (∑' z : ℤ × ℤ, ‖P f z‖ ^ 2)
          ≤ ∑' z : ℤ × ℤ, (∑ k ∈ Fp, ‖p k‖) * ∑ k ∈ Fp, ‖p k‖ * ‖f (S z k)‖ ^ 2 :=
            hsum_lhs.tsum_le_tsum hpt hsum_rhs
      _ = (∑ k ∈ Fp, ‖p k‖) * ∑' z : ℤ × ℤ, ∑ k ∈ Fp, ‖p k‖ * ‖f (S z k)‖ ^ 2 := tsum_mul_left
      _ = (∑ k ∈ Fp, ‖p k‖) * ∑ k ∈ Fp, ∑' z : ℤ × ℤ, ‖p k‖ * ‖f (S z k)‖ ^ 2 := by
            rw [htsum_inner]
      _ = (∑ k ∈ Fp, ‖p k‖) * ∑ k ∈ Fp, ‖p k‖ * ∑' z : ℤ × ℤ, ‖f (S z k)‖ ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun k _ => tsum_mul_left
      _ = (∑ k ∈ Fp, ‖p k‖) * ∑ k ∈ Fp, ‖p k‖ * ∑' z : ℤ × ℤ, ‖f z‖ ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun k _ => by rw [(hf_shift k).2]
      _ = (∑ k ∈ Fp, ‖p k‖) ^ 2 * ∑' z : ℤ × ℤ, ‖f z‖ ^ 2 := by
            rw [← Finset.sum_mul]
            ring
      _ = (∑' k : ℤ, ‖p k‖) ^ 2 * ∑' z : ℤ × ℤ, ‖f z‖ ^ 2 := by rw [hnorm_p]
  · intro f z L K hp_sum hp_supp hf_supp m
    have hS_add : ∀ i k : ℤ, S (S z i) k = S z (i + k) := by
      intro i k
      ext <;>
        simp only [S, w, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        ring
    have hp_zero : ∀ k : ℤ, k ∉ Finset.Ico (0 : ℤ) (K : ℤ) → p k = 0 := by
      intro k hk
      by_contra hne
      have hmem : k ∈ Set.Ico (0 : ℤ) (K : ℤ) := hp_supp hne
      exact hk (Finset.mem_Ico.mpr hmem)
    have hf_zero : ∀ j : ℤ, j ∉ Finset.Ico (0 : ℤ) (L : ℤ) → f (S z j) = 0 := by
      intro j hj
      by_contra hne
      have hmem : j ∈ Set.Ico (0 : ℤ) (L : ℤ) := hf_supp hne
      exact hj (Finset.mem_Ico.mpr hmem)
    have hPf_eq : ∀ i : ℤ,
        P f (S z i) = ∑ k ∈ Finset.Ico (0 : ℤ) (K : ℤ), p k * f (S z (i + k)) := by
      intro i
      dsimp only [P]
      rw [tsum_eq_sum fun k hk => by rw [hp_zero k hk, zero_mul]]
      refine Finset.sum_congr rfl fun k _ => by rw [hS_add i k]
    have hsupp : Function.support (fun i => P f (S z i)) ⊆ Set.Ico (-(K : ℤ)) (L : ℤ) := by
      intro i hi
      simp only [Function.mem_support, ne_eq] at hi
      rw [hPf_eq i] at hi
      obtain ⟨k, hk, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      have hfk : f (S z (i + k)) ≠ 0 := right_ne_zero_of_mul hterm
      have hk_ico : 0 ≤ k ∧ k < (K : ℤ) := Finset.mem_Ico.mp hk
      have hik_ico : 0 ≤ i + k ∧ i + k < (L : ℤ) := hf_supp hfk
      exact ⟨by linarith, by linarith⟩
    let I : Finset ℤ := Finset.Ico (-(K : ℤ)) (L : ℤ)
    have hPf_zero : ∀ i : ℤ, i ∉ I → P f (S z i) = 0 := by
      intro i hi
      by_contra hne
      exact hi (Finset.mem_Ico.mpr (hsupp hne))
    have hm_ico : ∑ j ∈ Finset.Ico (0 : ℤ) (L : ℤ), f (S z j) = m := by
      dsimp only [m]
      symm
      refine Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ)) ?_ ?_ ?_ ?_
      · intro n hn
        exact Finset.mem_Ico.mpr ⟨Int.natCast_nonneg n, Int.ofNat_lt.mpr (Finset.mem_range.mp hn)⟩
      · intro n₁ _ n₂ _ h
        exact Int.ofNat.inj h
      · intro j hj
        obtain ⟨hj0, hjL⟩ := Finset.mem_Ico.mp hj
        refine ⟨j.toNat, Finset.mem_range.mpr ?_, Int.toNat_of_nonneg hj0⟩
        have hcast : ((j.toNat : ℕ) : ℤ) < (L : ℤ) := by
          rw [Int.toNat_of_nonneg hj0]
          exact hjL
        exact Int.ofNat_lt.mp hcast
      · intro n _
        rfl
    have hsum_eq : (∑' i : ℤ, P f (S z i)) = m := by
      rw [tsum_eq_sum fun i hi => hPf_zero i hi]
      have h1 : (∑ i ∈ I, P f (S z i)) =
          ∑ k ∈ Finset.Ico (0 : ℤ) (K : ℤ), p k * ∑ i ∈ I, f (S z (i + k)) := by
        calc
          (∑ i ∈ I, P f (S z i))
              = ∑ i ∈ I, ∑ k ∈ Finset.Ico (0 : ℤ) (K : ℤ), p k * f (S z (i + k)) :=
                Finset.sum_congr rfl fun i _ => hPf_eq i
          _ = ∑ k ∈ Finset.Ico (0 : ℤ) (K : ℤ), ∑ i ∈ I, p k * f (S z (i + k)) :=
                Finset.sum_comm
          _ = ∑ k ∈ Finset.Ico (0 : ℤ) (K : ℤ), p k * ∑ i ∈ I, f (S z (i + k)) :=
                Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      have hinner : ∀ k ∈ Finset.Ico (0 : ℤ) (K : ℤ), (∑ i ∈ I, f (S z (i + k))) = m := by
        intro k hk
        obtain ⟨hk0, hkK⟩ := Finset.mem_Ico.mp hk
        have hshift : (∑ i ∈ I, f (S z (i + k))) =
            ∑ j ∈ Finset.Ico (-(K : ℤ) + k) ((L : ℤ) + k), f (S z j) := by
          refine Finset.sum_bij (fun i _ => i + k) ?_ ?_ ?_ ?_
          · intro i hi
            obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
            exact Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩
          · intro i₁ _ i₂ _ h
            linarith
          · intro j hj
            obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
            exact ⟨j - k, Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩, by ring⟩
          · intro i _
            rfl
        rw [hshift, ← hm_ico]
        symm
        refine Finset.sum_subset ?_ ?_
        · intro j hj
          obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
          exact Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩
        · intro j _ hjnot
          exact hf_zero j hjnot
      rw [h1]
      calc
        (∑ k ∈ Finset.Ico (0 : ℤ) (K : ℤ), p k * ∑ i ∈ I, f (S z (i + k)))
            = ∑ k ∈ Finset.Ico (0 : ℤ) (K : ℤ), p k * m :=
              Finset.sum_congr rfl fun k hk => by rw [hinner k hk]
        _ = (∑ k ∈ Finset.Ico (0 : ℤ) (K : ℤ), p k) * m := (Finset.sum_mul _ _ _).symm
        _ = (∑' k : ℤ, p k) * m := by
              rw [tsum_eq_sum fun k hk => hp_zero k hk]
        _ = m := by rw [hp_sum, one_mul]
    have henergy : ‖m‖ ^ 2 ≤ ((L : ℝ) + K) * ∑' i : ℤ, ‖P f (S z i)‖ ^ 2 := by
      have hm_sum : m = ∑ i ∈ I, P f (S z i) := by
        rw [← hsum_eq, tsum_eq_sum fun i hi => hPf_zero i hi]
      have htsum_sq : (∑' i : ℤ, ‖P f (S z i)‖ ^ 2) = ∑ i ∈ I, ‖P f (S z i)‖ ^ 2 :=
        tsum_eq_sum fun i hi => by rw [hPf_zero i hi, norm_zero, zero_pow (by norm_num)]
      have hnorm_m : ‖m‖ ≤ ∑ i ∈ I, ‖P f (S z i)‖ := by
        rw [hm_sum]
        exact norm_sum_le _ _
      have hsq : ‖m‖ ^ 2 ≤ (∑ i ∈ I, (1 : ℝ) * ‖P f (S z i)‖) ^ 2 := by
        simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg _) hnorm_m 2
      have hcs := weighted_cauchy_schwarz I (fun _ => (1 : ℝ)) (fun i => ‖P f (S z i)‖)
        (fun _ _ => zero_le_one)
      have hcard : (I.card : ℝ) = (L : ℝ) + (K : ℝ) := by
        have hI : I.card = L + K := by
          dsimp only [I]
          rw [Int.card_Ico]
          have hsub : (L : ℤ) - -(K : ℤ) = ((L + K : ℕ) : ℤ) := by push_cast; ring
          rw [hsub, Int.toNat_natCast]
        rw [hI]
        push_cast
        rfl
      rw [htsum_sq]
      calc
        ‖m‖ ^ 2 ≤ (∑ i ∈ I, (1 : ℝ)) * ∑ i ∈ I, (1 : ℝ) * ‖P f (S z i)‖ ^ 2 := hsq.trans hcs
        _ = ((L : ℝ) + (K : ℝ)) * ∑ i ∈ I, ‖P f (S z i)‖ ^ 2 := by
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, hcard]
    exact ⟨hsupp, hsum_eq, henergy⟩
  · intro j t hj D
    have hiter : ∀ n : ℕ,
        (Function.support (D^[n] p)).Finite ∧
        (E t - 1) ^ n * (∑' k : ℤ, p k * E (k * t)) =
          (-1 : ℂ) ^ n * (∑' k : ℤ, (D^[n] p) k * E (k * t)) := by
      intro n
      induction n with
      | zero =>
          exact ⟨hp_fin, by simp⟩
      | succ n ih =>
          obtain ⟨hfin_n, heq_n⟩ := ih
          have hsucc : D^[n + 1] p = D (D^[n] p) := Function.iterate_succ_apply' D n p
          rw [hsucc]
          refine ⟨diff_support_finite (D^[n] p) hfin_n, ?_⟩
          have hstep := diff_fourier_step t (D^[n] p) hfin_n
          calc
            (E t - 1) ^ (n + 1) * (∑' k : ℤ, p k * E (k * t))
                = (E t - 1) * ((E t - 1) ^ n * (∑' k : ℤ, p k * E (k * t))) := by
                  rw [pow_succ]; ring
            _ = (E t - 1) * ((-1 : ℂ) ^ n * (∑' k : ℤ, (D^[n] p) k * E (k * t))) := by
                  rw [heq_n]
            _ = (-1 : ℂ) ^ n * ((E t - 1) * (∑' k : ℤ, (D^[n] p) k * E (k * t))) := by ring
            _ = (-1 : ℂ) ^ n * (-(∑' k : ℤ, (D (D^[n] p)) k * E (k * t))) := by
                  rw [hstep]
            _ = (-1 : ℂ) ^ (n + 1) * (∑' k : ℤ, (D (D^[n] p)) k * E (k * t)) := by
                  rw [pow_succ]; ring
    obtain ⟨hfin_j, heq_j⟩ := hiter j
    let Fd : Finset ℤ := hfin_j.toFinset
    have hD0 : ∀ k : ℤ, k ∉ Fd → (D^[j] p) k = 0 := by
      intro k hk
      by_contra hne
      exact hk (hfin_j.mem_toFinset.mpr hne)
    have hnorm_lhs :
        ‖E t - 1‖ ^ j * ‖∑' k : ℤ, p k * E (k * t)‖ =
          ‖∑' k : ℤ, (D^[j] p) k * E (k * t)‖ := by
      calc
        ‖E t - 1‖ ^ j * ‖∑' k : ℤ, p k * E (k * t)‖
            = ‖(E t - 1) ^ j * (∑' k : ℤ, p k * E (k * t))‖ := by
              rw [norm_mul, norm_pow]
        _ = ‖(-1 : ℂ) ^ j * (∑' k : ℤ, (D^[j] p) k * E (k * t))‖ := by rw [heq_j]
        _ = ‖∑' k : ℤ, (D^[j] p) k * E (k * t)‖ := by
              rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [hnorm_lhs]
    rw [tsum_eq_sum (s := Fd) fun k hk => by rw [hD0 k hk, zero_mul]]
    rw [tsum_eq_sum (s := Fd) fun k hk => by rw [hD0 k hk, norm_zero]]
    calc
      ‖∑ k ∈ Fd, (D^[j] p) k * E (k * t)‖
          ≤ ∑ k ∈ Fd, ‖(D^[j] p) k * E (k * t)‖ := norm_sum_le _ _
      _ = ∑ k ∈ Fd, ‖(D^[j] p) k‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, norm_E, mul_one]
