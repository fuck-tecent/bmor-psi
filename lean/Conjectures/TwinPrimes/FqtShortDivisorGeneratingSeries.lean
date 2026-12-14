import Mathlib
import Conjectures.TwinPrimes.FqtShortDivisorGeneratingSeries.Singular

noncomputable section
open Finset Polynomial

namespace FqtShort

def loss (t : ℝ) := 1 + t⁻¹ + (1 - t)⁻¹

theorem diff_succ {a H : ℕ → ℝ} (he : ∀ n, H n = ∑ j ∈ range (n + 1), a j) (n : ℕ) :
    H (n + 1) = H n + a (n + 1) := by
  rw [he, he, sum_range_succ]

theorem weighted_sum {a H : ℕ → ℝ} (he : ∀ n, H n = ∑ j ∈ range (n + 1), a j) (n : ℕ) :
    (∑ j ∈ range (n + 1), (j : ℝ) * a j) = (n : ℝ) * H n - ∑ j ∈ range n, H j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ _ (n + 1), ih, sum_range_succ H n, diff_succ he]
    push_cast
    ring

theorem diff_bound {a H : ℕ → ℝ} (he : ∀ n, H n = ∑ j ∈ range (n + 1), a j)
    {t B : ℝ} (ht : 0 < t) (ht1 : t < 1) (hB : 0 ≤ B) (hb : ∀ n, ‖H n‖ ≤ B * t ^ n)
    (n : ℕ) : |a n| ≤ B * loss t * t ^ n := by
  have hd := sub_pos.mpr ht1
  have hle : |a n| ≤ B * t ^ n + B * t ^ n * t⁻¹ := by
    cases n with
    | zero =>
      have hzero : H 0 = a 0 := by simpa using he 0
      rw [← hzero, ← Real.norm_eq_abs]
      exact (hb 0).trans (le_add_of_nonneg_right (by positivity))
    | succ n =>
      have hdiff : a (n + 1) = H (n + 1) - H n := by rw [diff_succ he, add_sub_cancel_left]
      rw [hdiff, ← Real.norm_eq_abs]
      refine (norm_sub_le _ _).trans (add_le_add (hb _) ((hb n).trans ?_))
      rw [pow_succ, mul_assoc B, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]
  refine hle.trans ?_
  unfold loss
  linarith only [show 0 ≤ B * t ^ n * (1 - t)⁻¹ by positivity]

theorem weighted_bound {a H : ℕ → ℝ} (he : ∀ n, H n = ∑ j ∈ range (n + 1), a j)
    {t B : ℝ} (ht : 0 < t) (ht1 : t < 1) (hB : 0 ≤ B) (hb : ∀ n, ‖H n‖ ≤ B * t ^ n)
    (n : ℕ) : |(∑ j ∈ range (n + 1), (j : ℝ) * a j) + ∑' j, H j| ≤
      B * loss t * ((n : ℝ) + 1) * t ^ n := by
  have hd := sub_pos.mpr ht1
  have hsum : Summable H := ((summable_geometric_of_lt_one ht.le ht1).mul_left B).of_norm_bounded hb
  have htail : ‖∑' j, H (j + n)‖ ≤ B * t ^ n * (1 - t)⁻¹ := by
    refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one ht.le ht1).mul_left (B * t ^ n))
      (fun j => (hb (j + n)).trans ?_)
    rw [pow_add]
    exact le_of_eq (by ring)
  rw [weighted_sum he, ← hsum.sum_add_tsum_nat_add n, ← add_assoc, sub_add_cancel, ← Real.norm_eq_abs]
  have hfirst : ‖(n : ℝ) * H n‖ ≤ (n : ℝ) * (B * t ^ n) := by
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_left (hb n) (Nat.cast_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add hfirst htail).trans ?_)
  unfold loss
  linarith only [show 0 ≤ B * t ^ n by positivity,
    show 0 ≤ B * t ^ n * ((n : ℝ) + 1) * t⁻¹ by positivity,
    show 0 ≤ B * t ^ n * n * (1 - t)⁻¹ by positivity]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def constant (F : Type) [Fintype F] := Real.exp (mass (radius F)) * loss (radius F)

theorem constant_pos : 0 < constant F := by
  have ht : 0 < radius F := radius_pos
  have hd := sub_pos.mpr (radius_lt (F := F))
  unfold constant loss
  positivity

theorem estimates {h : F[X]} (hh : h ≠ 0) (n : ℕ) :
    |coeffSum h n| ≤ constant F * (1 - radius F) ^ (-((pr h).card : ℝ)) *
        orderF F ^ (-(n : ℝ) / 2) ∧
    |(∑ j ∈ range (n + 1), (j : ℝ) * coeffSum h j) + ∏' p, factor h p| ≤
      constant F * (1 - radius F) ^ (-((pr h).card : ℝ)) * ((n : ℝ) + 1) *
        orderF F ^ (-(n : ℝ) / 2) := by
  have ht : 0 < radius F := radius_pos
  have ht1 : radius F < 1 := radius_lt
  have hd := sub_pos.mpr ht1
  have hB : 0 ≤ bound (radius F) h := by unfold bound; positivity
  have hconst : constant F * (1 - radius F) ^ (-((pr h).card : ℝ)) =
      bound (radius F) h * loss (radius F) := by
    rw [Real.rpow_neg hd.le, Real.rpow_natCast, ← inv_pow, constant, bound]
    ring
  rw [hconst, ← radius_pow, (prod_shell hh).tprod_eq]
  exact ⟨diff_bound (shell_eq h) ht ht1 hB (shell_bound hh) n,
    weighted_bound (shell_eq h) ht ht1 hB (shell_bound hh) n⟩

end FqtShort

theorem Conjectures.TwinPrimes.FqtShortDivisorGeneratingSeries : (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  Odd (Fintype.card F) →
  let q := Fintype.card F
  let low := fun d : ℕ => Finset.univ.image (fun c : Fin d → F =>
    Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val)
  let mon := fun d : ℕ => (low d).image (fun f => Polynomial.X ^ d + f)
  let sel := fun (s : Finset (Polynomial F)) (p : Polynomial F → Prop) =>
    @Finset.filter _ p (fun x => Classical.propDecidable (p x)) s
  let primes := fun f : Polynomial F =>
    sel ((Finset.Icc 1 f.natDegree).biUnion mon) (fun P => Irreducible P ∧ P ∣ f)
  let μ := fun f : Polynomial F => @ite ℤ (Squarefree f) (Classical.propDecidable _) ((-1) ^ (primes f).card) 0
  let φ := fun g : Polynomial F => ((sel (low g.natDegree) (fun b => IsCoprime b g)).card : ℝ)
  let factor := fun (h : Polynomial F) (P : {P : Polynomial F // P.Monic ∧ Irreducible P}) =>
    let N := (q : ℝ) ^ P.val.natDegree
    @ite ℝ (P.val ∣ h) (Classical.propDecidable _) (1 - N⁻¹)⁻¹ (1 - 1 / (N - 1) ^ 2)
  let S := fun h => tprod (factor h)
  (∀ R : Polynomial F, R ≠ 0 → ∀ K : ℕ,
    (K + 1) * (primes R).card ≤ (K + 1) * ((Finset.Icc 1 K).sum fun a => q ^ a) + R.natDegree) ∧
  (∀ h : Polynomial F, h ≠ 0 → HasProd (factor h) (S h) ∧ 0 < S 1 ∧ S 1 ≤ S h) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ h : Polynomial F, h ≠ 0 → ∀ J : ℕ,
    |(sel (mon J) (fun g => IsCoprime g h)).sum fun g => (μ g : ℝ) / φ g| ≤
      C * (1 - (q : ℝ) ^ ((-1 : ℝ) / 2)) ^ (-((primes h).card : ℝ)) * (q : ℝ) ^ (-(J : ℝ) / 2) ∧
    |((Finset.range (J + 1)).sum fun j => (j : ℝ) *
      ((sel (mon j) (fun g => IsCoprime g h)).sum fun g => (μ g : ℝ) / φ g)) + S h| ≤
    C * (1 - (q : ℝ) ^ ((-1 : ℝ) / 2)) ^ (-((primes h).card : ℝ)) *
      ((J : ℝ) + 1) * (q : ℝ) ^ (-(J : ℝ) / 2)) := by
  intro F _ _ _ ho q low mon sel primes μ φ factor S
  have hpr : primes = fun f => FqtShort.pr f := funext FqtShort.pr_eq
  have hmu : μ = fun f => FqtShort.mu f := by
    funext f
    dsimp only [μ]
    rw [hpr]
    rfl
  rw [hpr, hmu]
  refine ⟨fun _ hf k => FqtShort.split_pr hf k, ?_, FqtShort.constant F,
    FqtShort.constant_pos, fun _ hh n => FqtShort.estimates hh n⟩
  exact fun _ hh => ⟨FqtShort.prod_ok hh, FqtShort.prod_pos ho, FqtShort.prod_le ho hh⟩
