import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Conjectures.Erdos.EllipticArtinLaguerreCohnElkiesM6Cert.LaguerreM6Part1

open MeasureTheory Set Filter Topology Real

namespace LaguerreM6Part3Poisson

def q (v : Fin 6 → ℤ) : ℤ :=
  2 * (Finset.univ.sum fun i => v i ^ 2) -
  2 * (v 0*v 1 + v 1*v 2 + v 2*v 3 + v 3*v 4 + v 2*v 5)

noncomputable def b : ℝ := (3 : ℝ) ^ ((1 : ℝ)/6)

noncomputable def energy (v : {v : Fin 6 → ℤ // v ≠ 0}) : ℝ :=
  ((b⁻¹ * (q v.val : ℝ)) ^ 4)⁻¹

lemma b_pos : 0 < b := Real.rpow_pos_of_pos (by norm_num) _

lemma b_pow_six : b ^ 6 = 3 := by
  unfold b
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

lemma b_pow_three_sq : (b ^ 3) ^ 2 = 3 := by
  have h := b_pow_six
  calc (b ^ 3) ^ 2 = b ^ 6 := by ring
    _ = 3 := h

lemma b_pow_three : b ^ 3 = Real.sqrt 3 := by
  have hpos : 0 ≤ b ^ 3 := pow_nonneg b_pos.le 3
  rw [← Real.sqrt_sq hpos, b_pow_three_sq]

lemma q_sos (v : Fin 6 → ℤ) :
    6 * q v =
      3 * (2 * v 0 - v 1) ^ 2 +
      3 * (2 * v 4 - v 3) ^ 2 +
      3 * (2 * v 5 - v 2) ^ 2 +
      (3 * v 1 - 2 * v 2) ^ 2 +
      (3 * v 3 - 2 * v 2) ^ 2 +
      (v 2) ^ 2 := by
  simp only [q, Fin.sum_univ_six]
  ring

lemma q_nonneg (v : Fin 6 → ℤ) : 0 ≤ q v := by
  have h := q_sos v
  have h1 : 0 ≤ (2 * v 0 - v 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (2 * v 4 - v 3) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (2 * v 5 - v 2) ^ 2 := sq_nonneg _
  have h4 : 0 ≤ (3 * v 1 - 2 * v 2) ^ 2 := sq_nonneg _
  have h5 : 0 ≤ (3 * v 3 - 2 * v 2) ^ 2 := sq_nonneg _
  have h6 : 0 ≤ (v 2) ^ 2 := sq_nonneg _
  linarith

lemma q_eq_zero_iff (v : Fin 6 → ℤ) : q v = 0 ↔ v = 0 := by
  constructor
  · intro hq
    have h := q_sos v
    rw [hq, mul_zero] at h
    have h1 : 0 ≤ (2 * v 0 - v 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (2 * v 4 - v 3) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (2 * v 5 - v 2) ^ 2 := sq_nonneg _
    have h4 : 0 ≤ (3 * v 1 - 2 * v 2) ^ 2 := sq_nonneg _
    have h5 : 0 ≤ (3 * v 3 - 2 * v 2) ^ 2 := sq_nonneg _
    have h6 : 0 ≤ (v 2) ^ 2 := sq_nonneg _
    have hv2 : v 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv1 : v 1 = 0 := by
      have : 3 * v 1 - 2 * v 2 = 0 := sq_eq_zero_iff.mp (by linarith)
      omega
    have hv3 : v 3 = 0 := by
      have : 3 * v 3 - 2 * v 2 = 0 := sq_eq_zero_iff.mp (by linarith)
      omega
    have hv0 : v 0 = 0 := by
      have : 2 * v 0 - v 1 = 0 := sq_eq_zero_iff.mp (by linarith)
      omega
    have hv4 : v 4 = 0 := by
      have : 2 * v 4 - v 3 = 0 := sq_eq_zero_iff.mp (by linarith)
      omega
    have hv5 : v 5 = 0 := by
      have : 2 * v 5 - v 2 = 0 := sq_eq_zero_iff.mp (by linarith)
      omega
    funext i
    fin_cases i <;> assumption
  · rintro rfl
    simp [q]

lemma q_pos (v : Fin 6 → ℤ) (hv : v ≠ 0) : 0 < q v := by
  have h0 := q_nonneg v
  have hne : q v ≠ 0 := fun h => hv ((q_eq_zero_iff v).mp h)
  omega

lemma q_even (v : Fin 6 → ℤ) : 2 ∣ q v := by
  refine ⟨(Finset.univ.sum fun i => v i ^ 2) - (v 0*v 1 + v 1*v 2 + v 2*v 3 + v 3*v 4 + v 2*v 5), ?_⟩
  unfold q; ring

abbrev Coset := Fin 3 × Fin 2 × Fin 2 × Fin 2

def primalFwd (c : Coset) (k : Fin 6 → ℤ) : Fin 6 → ℤ :=
  let s : ℤ := c.1.val
  let t1 : ℤ := c.2.1.val
  let t2 : ℤ := c.2.2.1.val
  let t3 : ℤ := c.2.2.2.val
  let t5 : ℤ := ((c.2.2.1.val + c.1.val) % 2 : ℕ)
  let q5 : ℤ := ((c.2.2.1.val + c.1.val) / 2 : ℕ)
  fun i => match i.val with
    | 0 => k 0 + k 1 + 2 * k 2 + t1 + t2
    | 1 => 2 * k 1 + 4 * k 2 + t1 + 2 * t2
    | 2 => 6 * k 2 + 3 * t2 + s
    | 3 => 2 * k 3 + 4 * k 2 + t3 + 2 * t2
    | 4 => k 4 + k 3 + 2 * k 2 + t3 + t2
    | 5 => k 5 + 3 * k 2 + t2 + q5 + t5
    | _ => 0

def primalInv (v : Fin 6 → ℤ) : Coset × (Fin 6 → ℤ) :=
  let sN : ℕ := (v 2 % 3).toNat
  let s : Fin 3 := ⟨sN, by omega⟩
  let m2 : ℤ := v 2 / 3
  let t2N : ℕ := (m2 % 2).toNat
  let t2 : Fin 2 := ⟨t2N, by omega⟩
  let k2 : ℤ := m2 / 2
  let u1 : ℤ := v 1 - 2 * m2
  let t1N : ℕ := (u1 % 2).toNat
  let t1 : Fin 2 := ⟨t1N, by omega⟩
  let k1 : ℤ := u1 / 2
  let u3 : ℤ := v 3 - 2 * m2
  let t3N : ℕ := (u3 % 2).toNat
  let t3 : Fin 2 := ⟨t3N, by omega⟩
  let k3 : ℤ := u3 / 2
  let t5 : ℤ := ((t2N + sN) % 2 : ℕ)
  let q5 : ℤ := ((t2N + sN) / 2 : ℕ)
  let k0 : ℤ := v 0 - k1 - 2 * k2 - (t1N : ℤ) - (t2N : ℤ)
  let k4 : ℤ := v 4 - k3 - 2 * k2 - (t3N : ℤ) - (t2N : ℤ)
  let k5 : ℤ := v 5 - 3 * k2 - (t2N : ℤ) - q5 - t5
  ((s, t1, t2, t3), fun i => match i.val with
    | 0 => k0 | 1 => k1 | 2 => k2 | 3 => k3 | 4 => k4 | 5 => k5 | _ => 0)

lemma primalFwd_0 (c : Coset) (k : Fin 6 → ℤ) :
    primalFwd c k 0 = k 0 + k 1 + 2 * k 2 + (c.2.1.val : ℤ) + (c.2.2.1.val : ℤ) := rfl
lemma primalFwd_1 (c : Coset) (k : Fin 6 → ℤ) :
    primalFwd c k 1 = 2 * k 1 + 4 * k 2 + (c.2.1.val : ℤ) + 2 * (c.2.2.1.val : ℤ) := rfl
lemma primalFwd_2 (c : Coset) (k : Fin 6 → ℤ) :
    primalFwd c k 2 = 6 * k 2 + 3 * (c.2.2.1.val : ℤ) + (c.1.val : ℤ) := rfl
lemma primalFwd_3 (c : Coset) (k : Fin 6 → ℤ) :
    primalFwd c k 3 = 2 * k 3 + 4 * k 2 + (c.2.2.2.val : ℤ) + 2 * (c.2.2.1.val : ℤ) := rfl
lemma primalFwd_4 (c : Coset) (k : Fin 6 → ℤ) :
    primalFwd c k 4 = k 4 + k 3 + 2 * k 2 + (c.2.2.2.val : ℤ) + (c.2.2.1.val : ℤ) := rfl
lemma primalFwd_5 (c : Coset) (k : Fin 6 → ℤ) :
    primalFwd c k 5 = k 5 + 3 * k 2 + (c.2.2.1.val : ℤ) +
      (((c.2.2.1.val + c.1.val) / 2 : ℕ) : ℤ) + (((c.2.2.1.val + c.1.val) % 2 : ℕ) : ℤ) := rfl

lemma primalInv_snd_0 (v : Fin 6 → ℤ) :
    (primalInv v).2 0 = v 0 - (v 1 - 2 * (v 2 / 3)) / 2 - 2 * ((v 2 / 3) / 2) -
      (((v 1 - 2 * (v 2 / 3)) % 2).toNat : ℤ) - (((v 2 / 3) % 2).toNat : ℤ) := rfl
lemma primalInv_snd_1 (v : Fin 6 → ℤ) :
    (primalInv v).2 1 = (v 1 - 2 * (v 2 / 3)) / 2 := rfl
lemma primalInv_snd_2 (v : Fin 6 → ℤ) :
    (primalInv v).2 2 = (v 2 / 3) / 2 := rfl
lemma primalInv_snd_3 (v : Fin 6 → ℤ) :
    (primalInv v).2 3 = (v 3 - 2 * (v 2 / 3)) / 2 := rfl
lemma primalInv_snd_4 (v : Fin 6 → ℤ) :
    (primalInv v).2 4 = v 4 - (v 3 - 2 * (v 2 / 3)) / 2 - 2 * ((v 2 / 3) / 2) -
      (((v 3 - 2 * (v 2 / 3)) % 2).toNat : ℤ) - (((v 2 / 3) % 2).toNat : ℤ) := rfl
lemma primalInv_snd_5 (v : Fin 6 → ℤ) :
    (primalInv v).2 5 = v 5 - 3 * ((v 2 / 3) / 2) - (((v 2 / 3) % 2).toNat : ℤ) -
      (((((v 2 / 3) % 2).toNat + (v 2 % 3).toNat) / 2 : ℕ) : ℤ) -
      (((((v 2 / 3) % 2).toNat + (v 2 % 3).toNat) % 2 : ℕ) : ℤ) := rfl

def ePrimal : (Coset × (Fin 6 → ℤ)) ≃ (Fin 6 → ℤ) where
  toFun p := primalFwd p.1 p.2
  invFun v := primalInv v
  left_inv := by
    rintro ⟨⟨s, t1, t2, t3⟩, k⟩
    have hs := s.isLt; have ht1 := t1.isLt; have ht2 := t2.isLt; have ht3 := t3.isLt
    apply Prod.ext
    · apply Prod.ext
      · apply Fin.ext
        dsimp only [primalInv]
        rw [primalFwd_2]; simp only []; omega
      · apply Prod.ext
        · apply Fin.ext
          dsimp only [primalInv]
          rw [primalFwd_1, primalFwd_2]; simp only []; omega
        · apply Prod.ext
          · apply Fin.ext
            dsimp only [primalInv]
            rw [primalFwd_2]; simp only []; omega
          · apply Fin.ext
            dsimp only [primalInv]
            rw [primalFwd_3, primalFwd_2]; simp only []; omega
    · funext i
      fin_cases i
      · change (primalInv (primalFwd (s, t1, t2, t3) k)).2 0 = k 0
        rw [primalInv_snd_0, primalFwd_0, primalFwd_1, primalFwd_2]; simp only []; omega
      · change (primalInv (primalFwd (s, t1, t2, t3) k)).2 1 = k 1
        rw [primalInv_snd_1, primalFwd_1, primalFwd_2]; simp only []; omega
      · change (primalInv (primalFwd (s, t1, t2, t3) k)).2 2 = k 2
        rw [primalInv_snd_2, primalFwd_2]; simp only []; omega
      · change (primalInv (primalFwd (s, t1, t2, t3) k)).2 3 = k 3
        rw [primalInv_snd_3, primalFwd_3, primalFwd_2]; simp only []; omega
      · change (primalInv (primalFwd (s, t1, t2, t3) k)).2 4 = k 4
        rw [primalInv_snd_4, primalFwd_4, primalFwd_3, primalFwd_2]; simp only []; omega
      · change (primalInv (primalFwd (s, t1, t2, t3) k)).2 5 = k 5
        rw [primalInv_snd_5, primalFwd_5, primalFwd_2]; simp only []; omega
  right_inv := by
    intro v
    funext i
    fin_cases i
    · change primalFwd (primalInv v).1 (primalInv v).2 0 = v 0
      rw [primalFwd_0, primalInv_snd_0, primalInv_snd_1, primalInv_snd_2]
      dsimp only [primalInv]; omega
    · change primalFwd (primalInv v).1 (primalInv v).2 1 = v 1
      rw [primalFwd_1, primalInv_snd_1, primalInv_snd_2]
      dsimp only [primalInv]; omega
    · change primalFwd (primalInv v).1 (primalInv v).2 2 = v 2
      rw [primalFwd_2, primalInv_snd_2]
      dsimp only [primalInv]; omega
    · change primalFwd (primalInv v).1 (primalInv v).2 3 = v 3
      rw [primalFwd_3, primalInv_snd_3, primalInv_snd_2]
      dsimp only [primalInv]; omega
    · change primalFwd (primalInv v).1 (primalInv v).2 4 = v 4
      rw [primalFwd_4, primalInv_snd_4, primalInv_snd_3, primalInv_snd_2]
      dsimp only [primalInv]; omega
    · change primalFwd (primalInv v).1 (primalInv v).2 5 = v 5
      rw [primalFwd_5, primalInv_snd_5, primalInv_snd_2]
      dsimp only [primalInv]; omega

lemma ePrimal_apply (c : Coset) (k : Fin 6 → ℤ) : ePrimal (c, k) = primalFwd c k := rfl

noncomputable def shiftR (c : Coset) : Fin 6 → ℝ :=
  let s : ℝ := c.1.val
  let t1 : ℝ := c.2.1.val
  let t2 : ℝ := c.2.2.1.val
  let t3 : ℝ := c.2.2.2.val
  let t5 : ℝ := ((c.2.2.1.val + c.1.val) % 2 : ℕ)
  fun i => match i.val with
    | 0 => t1 / 2
    | 1 => (3 * t1 - 2 * s) / 6
    | 2 => (3 * t2 + s) / 6
    | 3 => (3 * t3 - 2 * s) / 6
    | 4 => t3 / 2
    | 5 => t5 / 2
    | _ => 0

lemma shiftR_0 (c : Coset) : shiftR c 0 = (c.2.1.val : ℝ) / 2 := rfl
lemma shiftR_1 (c : Coset) : shiftR c 1 = (3 * (c.2.1.val : ℝ) - 2 * (c.1.val : ℝ)) / 6 := rfl
lemma shiftR_2 (c : Coset) : shiftR c 2 = (3 * (c.2.2.1.val : ℝ) + (c.1.val : ℝ)) / 6 := rfl
lemma shiftR_3 (c : Coset) : shiftR c 3 = (3 * (c.2.2.2.val : ℝ) - 2 * (c.1.val : ℝ)) / 6 := rfl
lemma shiftR_4 (c : Coset) : shiftR c 4 = (c.2.2.2.val : ℝ) / 2 := rfl
lemma shiftR_5 (c : Coset) : shiftR c 5 = (((c.2.2.1.val + c.1.val) % 2 : ℕ) : ℝ) / 2 := rfl

def scaleA : Fin 6 → ℝ := fun i => match i.val with
  | 0 => 2 | 1 => 6 | 2 => 6 | 3 => 6 | 4 => 2 | 5 => 2 | _ => 0

lemma scaleA_0 : scaleA 0 = 2 := rfl
lemma scaleA_1 : scaleA 1 = 6 := rfl
lemma scaleA_2 : scaleA 2 = 6 := rfl
lemma scaleA_3 : scaleA 3 = 6 := rfl
lemma scaleA_4 : scaleA 4 = 2 := rfl
lemma scaleA_5 : scaleA 5 = 2 := rfl

lemma q_primalFwd (c : Coset) (k : Fin 6 → ℤ) :
    (q (primalFwd c k) : ℝ) =
      2 * ((k 0 : ℝ) + shiftR c 0) ^ 2 +
      6 * ((k 1 : ℝ) + shiftR c 1) ^ 2 +
      6 * ((k 2 : ℝ) + shiftR c 2) ^ 2 +
      6 * ((k 3 : ℝ) + shiftR c 3) ^ 2 +
      2 * ((k 4 : ℝ) + shiftR c 4) ^ 2 +
      2 * ((k 5 : ℝ) + shiftR c 5) ^ 2 := by
  have h5 : (c.2.2.1.val + c.1.val : ℤ) =
      2 * ((c.2.2.1.val + c.1.val) / 2 : ℕ) + ((c.2.2.1.val + c.1.val) % 2 : ℕ) := by omega
  have h5R : (c.2.2.1.val : ℝ) + (c.1.val : ℝ) =
      2 * (((c.2.2.1.val + c.1.val) / 2 : ℕ) : ℝ) + (((c.2.2.1.val + c.1.val) % 2 : ℕ) : ℝ) := by
    exact_mod_cast h5
  have hsos := congrArg (Int.cast (R := ℝ)) (q_sos (primalFwd c k))
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat] at hsos
  rw [primalFwd_0, primalFwd_1, primalFwd_2, primalFwd_3, primalFwd_4, primalFwd_5] at hsos
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hsos
  have h5sub : 2 * ((k 5 : ℝ) + 3 * (k 2 : ℝ) + (c.2.2.1.val : ℝ) +
      (((c.2.2.1.val + c.1.val) / 2 : ℕ) : ℝ) + (((c.2.2.1.val + c.1.val) % 2 : ℕ) : ℝ)) -
      (6 * (k 2 : ℝ) + 3 * (c.2.2.1.val : ℝ) + (c.1.val : ℝ)) =
      2 * (k 5 : ℝ) + (((c.2.2.1.val + c.1.val) % 2 : ℕ) : ℝ) := by linarith
  rw [h5sub] at hsos
  rw [shiftR_0, shiftR_1, shiftR_2, shiftR_3, shiftR_4, shiftR_5]
  have hid :
      6 * (2 * ((k 0 : ℝ) + (c.2.1.val : ℝ) / 2) ^ 2 +
      6 * ((k 1 : ℝ) + (3 * (c.2.1.val : ℝ) - 2 * (c.1.val : ℝ)) / 6) ^ 2 +
      6 * ((k 2 : ℝ) + (3 * (c.2.2.1.val : ℝ) + (c.1.val : ℝ)) / 6) ^ 2 +
      6 * ((k 3 : ℝ) + (3 * (c.2.2.2.val : ℝ) - 2 * (c.1.val : ℝ)) / 6) ^ 2 +
      2 * ((k 4 : ℝ) + (c.2.2.2.val : ℝ) / 2) ^ 2 +
      2 * ((k 5 : ℝ) + (((c.2.2.1.val + c.1.val) % 2 : ℕ) : ℝ) / 2) ^ 2) =
      3 * (2 * ((k 0 : ℝ) + (k 1 : ℝ) + 2 * (k 2 : ℝ) + (c.2.1.val : ℝ) + (c.2.2.1.val : ℝ)) -
        (2 * (k 1 : ℝ) + 4 * (k 2 : ℝ) + (c.2.1.val : ℝ) + 2 * (c.2.2.1.val : ℝ))) ^ 2 +
      3 * (2 * ((k 4 : ℝ) + (k 3 : ℝ) + 2 * (k 2 : ℝ) + (c.2.2.2.val : ℝ) + (c.2.2.1.val : ℝ)) -
        (2 * (k 3 : ℝ) + 4 * (k 2 : ℝ) + (c.2.2.2.val : ℝ) + 2 * (c.2.2.1.val : ℝ))) ^ 2 +
      3 * (2 * (k 5 : ℝ) + (((c.2.2.1.val + c.1.val) % 2 : ℕ) : ℝ)) ^ 2 +
      (3 * (2 * (k 1 : ℝ) + 4 * (k 2 : ℝ) + (c.2.1.val : ℝ) + 2 * (c.2.2.1.val : ℝ)) -
        2 * (6 * (k 2 : ℝ) + 3 * (c.2.2.1.val : ℝ) + (c.1.val : ℝ))) ^ 2 +
      (3 * (2 * (k 3 : ℝ) + 4 * (k 2 : ℝ) + (c.2.2.2.val : ℝ) + 2 * (c.2.2.1.val : ℝ)) -
        2 * (6 * (k 2 : ℝ) + 3 * (c.2.2.1.val : ℝ) + (c.1.val : ℝ))) ^ 2 +
      (6 * (k 2 : ℝ) + 3 * (c.2.2.1.val : ℝ) + (c.1.val : ℝ)) ^ 2 := by ring
  linarith

lemma summable_exp_neg_sq_shift_nat {α : ℝ} (hα : 0 < α) (r : ℝ) :
    Summable (fun n : ℕ => Real.exp (-α * ((n : ℝ) + r) ^ 2)) := by
  have hgeom : Summable (fun n : ℕ => Real.exp (-α * (n : ℝ))) := by
    have hlt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
    have hpos : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
    exact (summable_geometric_of_lt_one hpos hlt).congr (fun n => by
      rw [← Real.exp_nat_mul, mul_comm])
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) ?_
    (hgeom.mul_left (Real.exp (α * (|r| + 1) ^ 2)))
  intro n
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : (n : ℝ) - |r| ≤ |(n : ℝ) + r| := by
    have := abs_sub_abs_le_abs_sub (n : ℝ) (-r)
    rw [abs_of_nonneg (Nat.cast_nonneg n), abs_neg, sub_neg_eq_add] at this
    exact this
  have h2 : (n : ℝ) - (|r| + 1) ^ 2 ≤ ((n : ℝ) + r) ^ 2 := by
    by_cases hnr : (n : ℝ) ≤ |r| + 1
    · have hsq : 0 ≤ ((n : ℝ) + r) ^ 2 := sq_nonneg _
      have h3 : |r| + 1 ≤ (|r| + 1) ^ 2 := by nlinarith [abs_nonneg r]
      linarith
    · have hnr' : |r| + 1 < (n : ℝ) := lt_of_not_ge hnr
      have h3 : 1 ≤ (n : ℝ) - |r| := by linarith
      have h4 : (n : ℝ) - |r| ≤ ((n : ℝ) - |r|) ^ 2 := by nlinarith
      have h5 : ((n : ℝ) - |r|) ^ 2 ≤ ((n : ℝ) + r) ^ 2 := by
        rw [← sq_abs ((n : ℝ) + r)]
        nlinarith
      have h6 : |r| ≤ (|r| + 1) ^ 2 := by nlinarith [abs_nonneg r]
      linarith
  nlinarith

lemma summable_exp_neg_sq_shift {α : ℝ} (hα : 0 < α) (r : ℝ) :
    Summable (fun k : ℤ => Real.exp (-α * ((k : ℝ) + r) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using summable_exp_neg_sq_shift_nat hα r
  · have h := summable_exp_neg_sq_shift_nat hα (-r)
    refine h.congr fun n => ?_
    congr 2; push_cast; ring

lemma summable_cexp_dual_1d {α : ℝ} (hα : 0 < α) (r : ℝ) :
    Summable (fun m : ℤ => ‖Complex.exp (-(α : ℂ) * (m : ℂ) ^ 2 -
      2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ))‖) := by
  have hnorm : ∀ m : ℤ, ‖Complex.exp (-(α : ℂ) * (m : ℂ) ^ 2 -
      2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ))‖ = Real.exp (-α * (m : ℝ) ^ 2) := by
    intro m
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, sq]
  simp_rw [hnorm]
  simpa using summable_exp_neg_sq_shift hα 0

lemma tsum_shifted_gaussian_1d {a : ℝ} (ha : 0 < a) (r : ℝ) :
    (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * ((k : ℂ) + (r : ℂ)) ^ 2)) =
      ((Real.sqrt a : ℝ) : ℂ)⁻¹ *
        ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * (m : ℂ) ^ 2 -
          2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ)) := by
  have ha' : 0 < ((a⁻¹ : ℝ) : ℂ).re := by simp [inv_pos.mpr ha]
  have h := Complex.tsum_exp_neg_quadratic ha' (-Complex.I * (r : ℂ))
  have hsq : ((a⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt a : ℝ) : ℂ)⁻¹ := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (inv_pos.mpr ha).le, ← Complex.ofReal_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.inv_rpow ha.le]
  have hlhs : ∀ m : ℤ,
      -(Real.pi : ℂ) * ((a⁻¹ : ℝ) : ℂ) * (m : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * (-Complex.I * (r : ℂ)) * (m : ℂ) =
      -(Real.pi : ℂ) / (a : ℂ) * (m : ℂ) ^ 2 - 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ) := by
    intro m
    rw [Complex.ofReal_inv, div_eq_mul_inv]
    ring
  have hrhs : ∀ k : ℤ,
      -(Real.pi : ℂ) / ((a⁻¹ : ℝ) : ℂ) * ((k : ℂ) + Complex.I * (-Complex.I * (r : ℂ))) ^ 2 =
      -(Real.pi : ℂ) * (a : ℂ) * ((k : ℂ) + (r : ℂ)) ^ 2 := by
    intro k
    rw [Complex.ofReal_inv, div_inv_eq_mul]
    have hI : Complex.I * (-Complex.I * (r : ℂ)) = (r : ℂ) := by
      calc Complex.I * (-Complex.I * (r : ℂ)) = -(Complex.I * Complex.I) * (r : ℂ) := by ring
        _ = -(-1) * (r : ℂ) := by rw [Complex.I_mul_I]
        _ = (r : ℂ) := by ring
    rw [hI]
  simp_rw [hlhs, hrhs] at h
  rw [hsq, one_div, inv_inv] at h
  have hne : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr ha).ne'
  calc (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * ((k : ℂ) + (r : ℂ)) ^ 2))
      = ((Real.sqrt a : ℝ) : ℂ)⁻¹ * (((Real.sqrt a : ℝ) : ℂ) *
          ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * ((k : ℂ) + (r : ℂ)) ^ 2)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = ((Real.sqrt a : ℝ) : ℂ)⁻¹ *
          ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * (m : ℂ) ^ 2 -
            2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ)) := by rw [← h]

def equivFin6Z : (Fin 6 → ℤ) ≃ (((((ℤ × ℤ) × ℤ) × ℤ) × ℤ) × ℤ) where
  toFun k := (((((k 0, k 1), k 2), k 3), k 4), k 5)
  invFun p i := match i.val with
    | 0 => p.1.1.1.1.1 | 1 => p.1.1.1.1.2 | 2 => p.1.1.1.2
    | 3 => p.1.1.2 | 4 => p.1.2 | 5 => p.2 | _ => 0
  left_inv k := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩; rfl

lemma tsum_fin6_prod_complex (f : Fin 6 → ℤ → ℂ)
    (hf : ∀ i : Fin 6, Summable (fun k : ℤ => ‖f i k‖)) :
    (∑' k : Fin 6 → ℤ, f 0 (k 0) * f 1 (k 1) * f 2 (k 2) * f 3 (k 3) * f 4 (k 4) * f 5 (k 5)) =
      (∑' k, f 0 k) * (∑' k, f 1 k) * (∑' k, f 2 k) * (∑' k, f 3 k) * (∑' k, f 4 k) * (∑' k, f 5 k) := by
  have h01 : Summable (fun z : ℤ × ℤ => ‖f 0 z.1 * f 1 z.2‖) := by
    simpa [norm_mul] using (hf 0).mul_of_nonneg (hf 1) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h02 : Summable (fun z : (ℤ × ℤ) × ℤ => ‖(f 0 z.1.1 * f 1 z.1.2) * f 2 z.2‖) := by
    simpa [norm_mul] using h01.mul_of_nonneg (hf 2) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h03 : Summable (fun z : ((ℤ × ℤ) × ℤ) × ℤ => ‖((f 0 z.1.1.1 * f 1 z.1.1.2) * f 2 z.1.2) * f 3 z.2‖) := by
    simpa [norm_mul] using h02.mul_of_nonneg (hf 3) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h04 : Summable (fun z : (((ℤ × ℤ) × ℤ) × ℤ) × ℤ =>
      ‖(((f 0 z.1.1.1.1 * f 1 z.1.1.1.2) * f 2 z.1.1.2) * f 3 z.1.2) * f 4 z.2‖) := by
    simpa [norm_mul] using h03.mul_of_nonneg (hf 4) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  rw [tsum_mul_tsum_of_summable_norm (hf 0) (hf 1),
    tsum_mul_tsum_of_summable_norm h01 (hf 2),
    tsum_mul_tsum_of_summable_norm h02 (hf 3),
    tsum_mul_tsum_of_summable_norm h03 (hf 4),
    tsum_mul_tsum_of_summable_norm h04 (hf 5)]
  rw [← equivFin6Z.tsum_eq]
  rfl

lemma summable_fin6_prod_norm (f : Fin 6 → ℤ → ℂ)
    (hf : ∀ i : Fin 6, Summable (fun k : ℤ => ‖f i k‖)) :
    Summable (fun k : Fin 6 → ℤ => f 0 (k 0) * f 1 (k 1) * f 2 (k 2) * f 3 (k 3) * f 4 (k 4) * f 5 (k 5)) := by
  have h01 : Summable (fun z : ℤ × ℤ => ‖f 0 z.1 * f 1 z.2‖) := by
    simpa [norm_mul] using (hf 0).mul_of_nonneg (hf 1) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h02 : Summable (fun z : (ℤ × ℤ) × ℤ => ‖(f 0 z.1.1 * f 1 z.1.2) * f 2 z.2‖) := by
    simpa [norm_mul] using h01.mul_of_nonneg (hf 2) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h03 : Summable (fun z : ((ℤ × ℤ) × ℤ) × ℤ => ‖((f 0 z.1.1.1 * f 1 z.1.1.2) * f 2 z.1.2) * f 3 z.2‖) := by
    simpa [norm_mul] using h02.mul_of_nonneg (hf 3) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h04 : Summable (fun z : (((ℤ × ℤ) × ℤ) × ℤ) × ℤ =>
      ‖(((f 0 z.1.1.1.1 * f 1 z.1.1.1.2) * f 2 z.1.1.2) * f 3 z.1.2) * f 4 z.2‖) := by
    simpa [norm_mul] using h03.mul_of_nonneg (hf 4) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h05 : Summable (fun z : (((((ℤ × ℤ) × ℤ) × ℤ) × ℤ) × ℤ) =>
      ‖((((f 0 z.1.1.1.1.1 * f 1 z.1.1.1.1.2) * f 2 z.1.1.1.2) * f 3 z.1.1.2) * f 4 z.1.2) * f 5 z.2‖) := by
    simpa [norm_mul] using h04.mul_of_nonneg (hf 5) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  exact equivFin6Z.summable_iff.mpr h05.of_norm

def inDual (m : Fin 6 → ℤ) : Prop :=
  2 ∣ (m 0 + m 1) ∧ 2 ∣ (m 4 + m 3) ∧ 2 ∣ (m 5 + m 2) ∧ 3 ∣ (m 1 + m 2 + m 3)

instance : DecidablePred inDual := fun m => by unfold inDual; infer_instance

def qDual2 (m : Fin 6 → ℤ) : ℤ :=
  3 * (m 0 ^ 2 + m 4 ^ 2 + m 5 ^ 2) + (m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2)

lemma qDual2_even {m : Fin 6 → ℤ} (hm : inDual m) : 2 ∣ qDual2 m := by
  rcases hm with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, _⟩
  have h0 : 2 ∣ (3 * m 0 ^ 2 + m 1 ^ 2) := by
    have : m 0 = 2 * a - m 1 := by omega
    rw [this]
    refine ⟨6 * a ^ 2 - 6 * a * m 1 + 2 * m 1 ^ 2, by ring⟩
  have h4 : 2 ∣ (3 * m 4 ^ 2 + m 3 ^ 2) := by
    have : m 4 = 2 * b - m 3 := by omega
    rw [this]
    refine ⟨6 * b ^ 2 - 6 * b * m 3 + 2 * m 3 ^ 2, by ring⟩
  have h5 : 2 ∣ (3 * m 5 ^ 2 + m 2 ^ 2) := by
    have : m 5 = 2 * c - m 2 := by omega
    rw [this]
    refine ⟨6 * c ^ 2 - 6 * c * m 2 + 2 * m 2 ^ 2, by ring⟩
  have htot : qDual2 m = (3 * m 0 ^ 2 + m 1 ^ 2) + (3 * m 4 ^ 2 + m 3 ^ 2) + (3 * m 5 ^ 2 + m 2 ^ 2) := by
    unfold qDual2; ring
  rw [htot]
  exact dvd_add (dvd_add h0 h4) h5

lemma sum_fin2_phase (n : ℤ) :
    (Finset.univ.sum fun t : Fin 2 =>
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (t.val : ℂ) * (n : ℂ))) =
    if (2 : ℤ) ∣ n then (2 : ℂ) else 0 := by
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul,
    Complex.exp_zero, mul_one]
  have hpi : Complex.exp (-(Real.pi : ℂ) * Complex.I * (n : ℂ)) = (-1 : ℂ) ^ n := by
    rw [show -(Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (-(Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_int_mul, show -(Real.pi : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hpi]
  split_ifs with h2
  · rcases h2 with ⟨k, rfl⟩
    rw [zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    norm_num
  · have hodd : ∃ k : ℤ, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rcases hodd with ⟨k, rfl⟩
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one]
    norm_num

lemma sum_fin3_phase (k : ℤ) :
    (Finset.univ.sum fun s : Fin 3 =>
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (s.val : ℂ) * (k : ℂ) / 3)) =
    if (3 : ℤ) ∣ k then (3 : ℂ) else 0 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
  let ω : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 3)
  have h2 : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * 2 * (k : ℂ) / 3) = ω ^ 2 := by
    dsimp only [ω]; rw [sq, ← Complex.exp_add]; congr 1; ring
  rw [h2]
  have h3 : ω ^ 3 = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have : (3 : ℕ) * (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 3) =
        ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  split_ifs with hd
  · rcases hd with ⟨r, rfl⟩
    have hω1 : ω = 1 := by
      dsimp only [ω]
      have : -2 * (Real.pi : ℂ) * Complex.I * ((3 * r : ℤ) : ℂ) / 3 =
          ((-r : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    change 1 + ω + ω ^ 2 = 3
    rw [hω1]; norm_num
  · have hωne : ω ≠ 1 := by
      intro h1
      dsimp only [ω] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        apply mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        exact Complex.I_ne_zero
      have hkn : -(k : ℂ) / 3 = (n : ℂ) := by
        have h' : (-(k : ℂ) / 3) * (2 * (Real.pi : ℂ) * Complex.I) =
            (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          linear_combination hn
        exact mul_right_cancel₀ hne h'
      have hk3 : (-k : ℤ) = 3 * n := by
        have : (-(k : ℂ)) = (3 * (n : ℂ)) := by
          have := congrArg (3 * ·) hkn
          field_simp at this
          linear_combination this
        exact_mod_cast this
      exact hd ⟨-n, by omega⟩
    have hfac : (1 - ω) * (1 + ω + ω ^ 2) = 0 := by
      calc (1 - ω) * (1 + ω + ω ^ 2) = 1 - ω ^ 3 := by ring
        _ = 1 - 1 := by rw [h3]
        _ = 0 := sub_self 1
    change 1 + ω + ω ^ 2 = 0
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hωne.symm)

lemma charSum_eq (m : Fin 6 → ℤ) :
    (Finset.univ.sum fun c : Coset =>
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((shiftR c 0 : ℂ) * (m 0 : ℂ) + (shiftR c 1 : ℂ) * (m 1 : ℂ) +
         (shiftR c 2 : ℂ) * (m 2 : ℂ) + (shiftR c 3 : ℂ) * (m 3 : ℂ) +
         (shiftR c 4 : ℂ) * (m 4 : ℂ) + (shiftR c 5 : ℂ) * (m 5 : ℂ)))) =
    if inDual m then (24 : ℂ) else 0 := by
  have h5_exp : ∀ c : Coset,
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((shiftR c 5 : ℂ) * (m 5 : ℂ))) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((((c.2.2.1.val : ℂ) + (c.1.val : ℂ)) / 2) * (m 5 : ℂ))) := by
    intro c
    have h5 : ((c.2.2.1.val + c.1.val : ℕ) : ℤ) =
        2 * ((c.2.2.1.val + c.1.val) / 2 : ℕ) + ((c.2.2.1.val + c.1.val) % 2 : ℕ) := by omega
    have h5C : ((c.2.2.1.val : ℂ) + (c.1.val : ℂ)) =
        2 * (((c.2.2.1.val + c.1.val) / 2 : ℕ) : ℂ) + (((c.2.2.1.val + c.1.val) % 2 : ℕ) : ℂ) := by
      exact_mod_cast h5
    have hshift5 : (shiftR c 5 : ℂ) = (((c.2.2.1.val + c.1.val) % 2 : ℕ) : ℂ) / 2 := by
      change (((((c.2.2.1.val + c.1.val) % 2 : ℕ) : ℝ) / 2 : ℝ) : ℂ) = _
      simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    rw [hshift5]
    have hdiff : -2 * (Real.pi : ℂ) * Complex.I *
        (((((c.2.2.1.val + c.1.val) % 2 : ℕ) : ℂ) / 2) * (m 5 : ℂ)) =
        -2 * (Real.pi : ℂ) * Complex.I * ((((c.2.2.1.val : ℂ) + (c.1.val : ℂ)) / 2) * (m 5 : ℂ)) +
        (((((c.2.2.1.val + c.1.val) / 2 : ℕ) : ℤ) * m 5 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [Int.cast_mul, Int.cast_natCast]
      linear_combination (Real.pi : ℂ) * Complex.I * (m 5 : ℂ) * h5C
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hterm : ∀ c : Coset,
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((shiftR c 0 : ℂ) * (m 0 : ℂ) + (shiftR c 1 : ℂ) * (m 1 : ℂ) +
         (shiftR c 2 : ℂ) * (m 2 : ℂ) + (shiftR c 3 : ℂ) * (m 3 : ℂ) +
         (shiftR c 4 : ℂ) * (m 4 : ℂ) + (shiftR c 5 : ℂ) * (m 5 : ℂ))) =
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (c.2.1.val : ℂ) * ((m 0 + m 1 : ℤ) : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (c.2.2.2.val : ℂ) * ((m 4 + m 3 : ℤ) : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (c.2.2.1.val : ℂ) * ((m 5 + m 2 : ℤ) : ℂ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c.1.val : ℂ) *
        (((3 * m 5 - 2 * m 1 - 2 * m 3 + m 2 : ℤ) : ℂ) / 6)) := by
    intro c
    have hsplit : -2 * (Real.pi : ℂ) * Complex.I *
        ((shiftR c 0 : ℂ) * (m 0 : ℂ) + (shiftR c 1 : ℂ) * (m 1 : ℂ) +
         (shiftR c 2 : ℂ) * (m 2 : ℂ) + (shiftR c 3 : ℂ) * (m 3 : ℂ) +
         (shiftR c 4 : ℂ) * (m 4 : ℂ) + (shiftR c 5 : ℂ) * (m 5 : ℂ)) =
        -2 * (Real.pi : ℂ) * Complex.I *
          ((shiftR c 0 : ℂ) * (m 0 : ℂ) + (shiftR c 1 : ℂ) * (m 1 : ℂ) +
           (shiftR c 2 : ℂ) * (m 2 : ℂ) + (shiftR c 3 : ℂ) * (m 3 : ℂ) +
           (shiftR c 4 : ℂ) * (m 4 : ℂ)) +
        -2 * (Real.pi : ℂ) * Complex.I * ((shiftR c 5 : ℂ) * (m 5 : ℂ)) := by ring
    rw [hsplit, Complex.exp_add, h5_exp c, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hs0 : (shiftR c 0 : ℂ) = (c.2.1.val : ℂ) / 2 := by
      change (((c.2.1.val : ℝ) / 2 : ℝ) : ℂ) = _; push_cast; rfl
    have hs1 : (shiftR c 1 : ℂ) = (3 * (c.2.1.val : ℂ) - 2 * (c.1.val : ℂ)) / 6 := by
      change (((3 * (c.2.1.val : ℝ) - 2 * (c.1.val : ℝ)) / 6 : ℝ) : ℂ) = _; push_cast; rfl
    have hs2 : (shiftR c 2 : ℂ) = (3 * (c.2.2.1.val : ℂ) + (c.1.val : ℂ)) / 6 := by
      change (((3 * (c.2.2.1.val : ℝ) + (c.1.val : ℝ)) / 6 : ℝ) : ℂ) = _; push_cast; rfl
    have hs3 : (shiftR c 3 : ℂ) = (3 * (c.2.2.2.val : ℂ) - 2 * (c.1.val : ℂ)) / 6 := by
      change (((3 * (c.2.2.2.val : ℝ) - 2 * (c.1.val : ℝ)) / 6 : ℝ) : ℂ) = _; push_cast; rfl
    have hs4 : (shiftR c 4 : ℂ) = (c.2.2.2.val : ℂ) / 2 := by
      change (((c.2.2.2.val : ℝ) / 2 : ℝ) : ℂ) = _; push_cast; rfl
    rw [hs0, hs1, hs2, hs3, hs4]
    push_cast
    ring
  simp_rw [hterm]
  simp only [Fintype.sum_prod_type]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_fin2_phase (m 0 + m 1), sum_fin2_phase (m 4 + m 3), sum_fin2_phase (m 5 + m 2)]
  by_cases h01 : (2 : ℤ) ∣ (m 0 + m 1)
  · by_cases h43 : (2 : ℤ) ∣ (m 4 + m 3)
    · by_cases h52 : (2 : ℤ) ∣ (m 5 + m 2)
      · simp only [h01, h43, h52, ↓reduceIte]
        rcases h52 with ⟨r, hr⟩
        let K : ℤ := m 5 + r - m 1 - m 3
        have hKeq : 3 * m 5 - 2 * m 1 - 2 * m 3 + m 2 = 2 * K := by dsimp [K]; omega
        have h3iff : (3 : ℤ) ∣ K ↔ (3 : ℤ) ∣ (m 1 + m 2 + m 3) := by
          dsimp [K]
          constructor
          · rintro ⟨u, hu⟩; exact ⟨r - u, by omega⟩
          · rintro ⟨u, hu⟩; exact ⟨r - u, by omega⟩
        have hs_eq : (Finset.univ.sum fun s : Fin 3 =>
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (s.val : ℂ) *
              (((3 * m 5 - 2 * m 1 - 2 * m 3 + m 2 : ℤ) : ℂ) / 6))) =
            Finset.univ.sum fun s : Fin 3 =>
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (s.val : ℂ) * (K : ℂ) / 3) := by
          apply Finset.sum_congr rfl
          intro s _
          congr 1
          rw [hKeq]; push_cast; ring
        rw [hs_eq, sum_fin3_phase K]
        by_cases h123 : (3 : ℤ) ∣ (m 1 + m 2 + m 3)
        · have hK3 : (3 : ℤ) ∣ K := h3iff.mpr h123
          have hdual : inDual m := ⟨h01, h43, ⟨r, hr⟩, h123⟩
          simp only [hK3, hdual, ↓reduceIte]; ring
        · have hK3 : ¬(3 : ℤ) ∣ K := fun h => h123 (h3iff.mp h)
          have hdual : ¬inDual m := fun h => h123 h.2.2.2
          simp only [hK3, hdual, ↓reduceIte]; ring
      · have hdual : ¬inDual m := fun h => h52 h.2.2.1
        simp only [h52, hdual, ↓reduceIte]; simp
    · have hdual : ¬inDual m := fun h => h43 h.2.1
      simp only [h43, hdual, ↓reduceIte]; simp
  · have hdual : ¬inDual m := fun h => h01 h.1
    simp only [h01, hdual, ↓reduceIte]; simp

lemma summable_primal_theta {t : ℝ} (ht : 0 < t) :
    Summable (fun v : Fin 6 → ℤ => Real.exp (-Real.pi * (b⁻¹ * t) * (q v : ℝ))) := by
  have hs_pos : 0 < b⁻¹ * t := mul_pos (inv_pos.mpr b_pos) ht
  rw [← ePrimal.summable_iff]
  dsimp only [Function.comp_def]
  rw [summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)]
  refine ⟨fun c => ?_, ?_⟩
  · have hterm : ∀ k : Fin 6 → ℤ,
        Real.exp (-Real.pi * (b⁻¹ * t) * (q (ePrimal (c, k)) : ℝ)) =
        Real.exp (-(Real.pi * (2 * (b⁻¹ * t))) * ((k 0 : ℝ) + shiftR c 0) ^ 2) *
        Real.exp (-(Real.pi * (6 * (b⁻¹ * t))) * ((k 1 : ℝ) + shiftR c 1) ^ 2) *
        Real.exp (-(Real.pi * (6 * (b⁻¹ * t))) * ((k 2 : ℝ) + shiftR c 2) ^ 2) *
        Real.exp (-(Real.pi * (6 * (b⁻¹ * t))) * ((k 3 : ℝ) + shiftR c 3) ^ 2) *
        Real.exp (-(Real.pi * (2 * (b⁻¹ * t))) * ((k 4 : ℝ) + shiftR c 4) ^ 2) *
        Real.exp (-(Real.pi * (2 * (b⁻¹ * t))) * ((k 5 : ℝ) + shiftR c 5) ^ 2) := by
      intro k
      rw [ePrimal_apply c k, q_primalFwd c k, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    simp_rw [hterm]
    have hsumC := summable_fin6_prod_norm
      (fun i k => ((Real.exp (-(Real.pi * (scaleA i * (b⁻¹ * t))) * ((k : ℝ) + shiftR c i) ^ 2) : ℝ) : ℂ))
      (fun i => by
        have hA : 0 < scaleA i := by fin_cases i <;> norm_num [scaleA]
        have hα : 0 < Real.pi * (scaleA i * (b⁻¹ * t)) := mul_pos Real.pi_pos (mul_pos hA hs_pos)
        have hnorm : ∀ k : ℤ, ‖((Real.exp (-(Real.pi * (scaleA i * (b⁻¹ * t))) * ((k : ℝ) + shiftR c i) ^ 2) : ℝ) : ℂ)‖ =
            Real.exp (-(Real.pi * (scaleA i * (b⁻¹ * t))) * ((k : ℝ) + shiftR c i) ^ 2) := fun k => by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        simp_rw [hnorm]
        exact summable_exp_neg_sq_shift hα (shiftR c i))
    have hre := Complex.reCLM.summable hsumC
    refine hre.congr fun k => ?_
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    rw [scaleA_0, scaleA_1, scaleA_2, scaleA_3, scaleA_4, scaleA_5]
  · exact (hasSum_fintype _).summable

lemma summable_dual_theta {t : ℝ} (ht : 0 < t) :
    Summable (fun m : Fin 6 → ℤ =>
      Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m : ℝ) / 6))) := by
  have hbt : 0 < b * t⁻¹ := mul_pos b_pos (inv_pos.mpr ht)
  have hterm : ∀ m : Fin 6 → ℤ,
      Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m : ℝ) / 6)) =
      Real.exp (-(Real.pi * (b * t⁻¹ / 2)) * (m 0 : ℝ) ^ 2) *
      Real.exp (-(Real.pi * (b * t⁻¹ / 6)) * (m 1 : ℝ) ^ 2) *
      Real.exp (-(Real.pi * (b * t⁻¹ / 6)) * (m 2 : ℝ) ^ 2) *
      Real.exp (-(Real.pi * (b * t⁻¹ / 6)) * (m 3 : ℝ) ^ 2) *
      Real.exp (-(Real.pi * (b * t⁻¹ / 2)) * (m 4 : ℝ) ^ 2) *
      Real.exp (-(Real.pi * (b * t⁻¹ / 2)) * (m 5 : ℝ) ^ 2) := by
    intro m
    unfold qDual2
    push_cast
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  simp_rw [hterm]
  have hsumC := summable_fin6_prod_norm
    (fun i m => ((Real.exp (-(Real.pi * ((b * t⁻¹) / scaleA i)) * (m : ℝ) ^ 2) : ℝ) : ℂ))
    (fun i => by
      have hA : 0 < scaleA i := by fin_cases i <;> norm_num [scaleA]
      have hα : 0 < Real.pi * ((b * t⁻¹) / scaleA i) := mul_pos Real.pi_pos (div_pos hbt hA)
      have hnorm : ∀ m : ℤ, ‖((Real.exp (-(Real.pi * ((b * t⁻¹) / scaleA i)) * (m : ℝ) ^ 2) : ℝ) : ℂ)‖ =
          Real.exp (-(Real.pi * ((b * t⁻¹) / scaleA i)) * ((m : ℝ) + 0) ^ 2) := fun m => by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, add_zero]
      simp_rw [hnorm]
      exact summable_exp_neg_sq_shift hα 0)
  have hre := Complex.reCLM.summable hsumC
  refine hre.congr fun m => ?_
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  rw [scaleA_0, scaleA_1, scaleA_2, scaleA_3, scaleA_4, scaleA_5]

private lemma mul6_comm (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℂ) :
    (a0 * b0) * (a1 * b1) * (a2 * b2) * (a3 * b3) * (a4 * b4) * (a5 * b5) =
    (a0 * a1 * a2 * a3 * a4 * a5) * (b0 * b1 * b2 * b3 * b4 * b5) := by ring

private lemma theta_E6_coset_lhs {s : ℝ} (hs : 0 < s) (c : Coset) :
    (∑' k : Fin 6 → ℤ, ((Real.exp (-Real.pi * s * (q (ePrimal (c, k)) : ℝ)) : ℝ) : ℂ)) =
    (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * ((2 * s : ℝ) : ℂ) * ((k : ℂ) + (shiftR c 0 : ℂ)) ^ 2)) *
    (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * ((6 * s : ℝ) : ℂ) * ((k : ℂ) + (shiftR c 1 : ℂ)) ^ 2)) *
    (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * ((6 * s : ℝ) : ℂ) * ((k : ℂ) + (shiftR c 2 : ℂ)) ^ 2)) *
    (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * ((6 * s : ℝ) : ℂ) * ((k : ℂ) + (shiftR c 3 : ℂ)) ^ 2)) *
    (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * ((2 * s : ℝ) : ℂ) * ((k : ℂ) + (shiftR c 4 : ℂ)) ^ 2)) *
    (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * ((2 * s : ℝ) : ℂ) * ((k : ℂ) + (shiftR c 5 : ℂ)) ^ 2)) := by
  let fP : Fin 6 → ℤ → ℂ := fun i k =>
    Complex.exp (-(Real.pi : ℂ) * ((scaleA i * s : ℝ) : ℂ) * ((k : ℂ) + (shiftR c i : ℂ)) ^ 2)
  have hfP : ∀ i : Fin 6, Summable (fun k : ℤ => ‖fP i k‖) := fun i => by
    have hA : 0 < scaleA i := by fin_cases i <;> norm_num [scaleA]
    have hα : 0 < Real.pi * (scaleA i * s) := mul_pos Real.pi_pos (mul_pos hA hs)
    have hnorm : ∀ k : ℤ, ‖fP i k‖ =
        Real.exp (-(Real.pi * (scaleA i * s)) * ((k : ℝ) + shiftR c i) ^ 2) := by
      intro k
      dsimp only [fP]
      rw [Complex.norm_exp]; congr 1
      have : -(Real.pi : ℂ) * ((scaleA i * s : ℝ) : ℂ) * ((k : ℂ) + (shiftR c i : ℂ)) ^ 2 =
          (((-(Real.pi * (scaleA i * s)) * ((k : ℝ) + shiftR c i) ^ 2 : ℝ)) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re]
    simp_rw [hnorm]
    exact summable_exp_neg_sq_shift hα (shiftR c i)
  have h := tsum_fin6_prod_complex fP hfP
  have hEq : (∑' k : Fin 6 → ℤ, ((Real.exp (-Real.pi * s * (q (ePrimal (c, k)) : ℝ)) : ℝ) : ℂ)) =
      ∑' k : Fin 6 → ℤ, fP 0 (k 0) * fP 1 (k 1) * fP 2 (k 2) * fP 3 (k 3) * fP 4 (k 4) * fP 5 (k 5) := by
    congr 1; ext k
    rw [ePrimal_apply c k, q_primalFwd c k]
    dsimp only [fP]
    rw [scaleA_0, scaleA_1, scaleA_2, scaleA_3, scaleA_4, scaleA_5]
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hEq, h]
  dsimp only [fP]
  rw [scaleA_0, scaleA_1, scaleA_2, scaleA_3, scaleA_4, scaleA_5]

private lemma theta_E6_coset_rhs_term (s : ℝ) (m : Fin 6 → ℤ) (r : Fin 6 → ℝ) :
    Complex.exp (-(Real.pi : ℂ) / ((2 * s : ℝ) : ℂ) * (m 0 : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (r 0 : ℂ) * (m 0 : ℂ)) *
    Complex.exp (-(Real.pi : ℂ) / ((6 * s : ℝ) : ℂ) * (m 1 : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (r 1 : ℂ) * (m 1 : ℂ)) *
    Complex.exp (-(Real.pi : ℂ) / ((6 * s : ℝ) : ℂ) * (m 2 : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (r 2 : ℂ) * (m 2 : ℂ)) *
    Complex.exp (-(Real.pi : ℂ) / ((6 * s : ℝ) : ℂ) * (m 3 : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (r 3 : ℂ) * (m 3 : ℂ)) *
    Complex.exp (-(Real.pi : ℂ) / ((2 * s : ℝ) : ℂ) * (m 4 : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (r 4 : ℂ) * (m 4 : ℂ)) *
    Complex.exp (-(Real.pi : ℂ) / ((2 * s : ℝ) : ℂ) * (m 5 : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (r 5 : ℂ) * (m 5 : ℂ)) =
    ((Real.exp (-Real.pi * s⁻¹ * ((qDual2 m : ℝ) / 6)) : ℝ) : ℂ) *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      ((r 0 : ℂ) * (m 0 : ℂ) + (r 1 : ℂ) * (m 1 : ℂ) +
       (r 2 : ℂ) * (m 2 : ℂ) + (r 3 : ℂ) * (m 3 : ℂ) +
       (r 4 : ℂ) * (m 4 : ℂ) + (r 5 : ℂ) * (m 5 : ℂ))) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold qDual2
  push_cast
  have h2 : -(Real.pi : ℂ) / (2 * (s : ℂ)) = -(Real.pi : ℂ) * ((s : ℂ)⁻¹ / 2) := by
    rw [div_eq_mul_inv, mul_inv]; ring
  have h6 : -(Real.pi : ℂ) / (6 * (s : ℂ)) = -(Real.pi : ℂ) * ((s : ℂ)⁻¹ / 6) := by
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [h2, h6]
  ring

private lemma theta_E6_coset_rhs {s : ℝ} (hs : 0 < s) (c : Coset) :
    (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / ((2 * s : ℝ) : ℂ) * (m : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (shiftR c 0 : ℂ) * (m : ℂ))) *
    (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / ((6 * s : ℝ) : ℂ) * (m : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (shiftR c 1 : ℂ) * (m : ℂ))) *
    (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / ((6 * s : ℝ) : ℂ) * (m : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (shiftR c 2 : ℂ) * (m : ℂ))) *
    (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / ((6 * s : ℝ) : ℂ) * (m : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (shiftR c 3 : ℂ) * (m : ℂ))) *
    (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / ((2 * s : ℝ) : ℂ) * (m : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (shiftR c 4 : ℂ) * (m : ℂ))) *
    (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / ((2 * s : ℝ) : ℂ) * (m : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (shiftR c 5 : ℂ) * (m : ℂ))) =
    ∑' m : Fin 6 → ℤ,
      ((Real.exp (-Real.pi * s⁻¹ * ((qDual2 m : ℝ) / 6)) : ℝ) : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((shiftR c 0 : ℂ) * (m 0 : ℂ) + (shiftR c 1 : ℂ) * (m 1 : ℂ) +
         (shiftR c 2 : ℂ) * (m 2 : ℂ) + (shiftR c 3 : ℂ) * (m 3 : ℂ) +
         (shiftR c 4 : ℂ) * (m 4 : ℂ) + (shiftR c 5 : ℂ) * (m 5 : ℂ))) := by
  let fD : Fin 6 → ℤ → ℂ := fun i m =>
    Complex.exp (-(Real.pi : ℂ) / ((scaleA i * s : ℝ) : ℂ) * (m : ℂ) ^ 2 -
      2 * (Real.pi : ℂ) * Complex.I * (shiftR c i : ℂ) * (m : ℂ))
  have haux : ∀ (a : ℝ) (ha : 0 < a) (r : ℝ),
      Summable (fun m : ℤ => ‖Complex.exp (-(Real.pi : ℂ) / ((a * s : ℝ) : ℂ) * (m : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ))‖) := fun a ha r => by
    have hα : 0 < Real.pi / (a * s) := div_pos Real.pi_pos (mul_pos ha hs)
    refine (summable_cexp_dual_1d hα r).congr fun m => ?_
    rw [Complex.ofReal_div, ← neg_div]
  have hfD : ∀ i : Fin 6, Summable (fun m : ℤ => ‖fD i m‖) := fun i => by
    have hA : 0 < scaleA i := by fin_cases i <;> norm_num [scaleA]
    exact haux (scaleA i) hA (shiftR c i)
  have h := tsum_fin6_prod_complex fD hfD
  have hEq : (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / ((2 * s : ℝ) : ℂ) * (m : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (shiftR c 0 : ℂ) * (m : ℂ))) *
      (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / ((6 * s : ℝ) : ℂ) * (m : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (shiftR c 1 : ℂ) * (m : ℂ))) *
      (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / ((6 * s : ℝ) : ℂ) * (m : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (shiftR c 2 : ℂ) * (m : ℂ))) *
      (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / ((6 * s : ℝ) : ℂ) * (m : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (shiftR c 3 : ℂ) * (m : ℂ))) *
      (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / ((2 * s : ℝ) : ℂ) * (m : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (shiftR c 4 : ℂ) * (m : ℂ))) *
      (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / ((2 * s : ℝ) : ℂ) * (m : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (shiftR c 5 : ℂ) * (m : ℂ))) =
      (∑' m, fD 0 m) * (∑' m, fD 1 m) * (∑' m, fD 2 m) *
      (∑' m, fD 3 m) * (∑' m, fD 4 m) * (∑' m, fD 5 m) := by
    dsimp only [fD]; rw [scaleA_0, scaleA_1, scaleA_2, scaleA_3, scaleA_4, scaleA_5]
  have hTerm : (∑' m : Fin 6 → ℤ, fD 0 (m 0) * fD 1 (m 1) * fD 2 (m 2) * fD 3 (m 3) * fD 4 (m 4) * fD 5 (m 5)) =
      ∑' m : Fin 6 → ℤ,
        ((Real.exp (-Real.pi * s⁻¹ * ((qDual2 m : ℝ) / 6)) : ℝ) : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((shiftR c 0 : ℂ) * (m 0 : ℂ) + (shiftR c 1 : ℂ) * (m 1 : ℂ) +
           (shiftR c 2 : ℂ) * (m 2 : ℂ) + (shiftR c 3 : ℂ) * (m 3 : ℂ) +
           (shiftR c 4 : ℂ) * (m 4 : ℂ) + (shiftR c 5 : ℂ) * (m 5 : ℂ))) := by
    apply tsum_congr; intro m
    dsimp only [fD]
    rw [scaleA_0, scaleA_1, scaleA_2, scaleA_3, scaleA_4, scaleA_5]
    exact theta_E6_coset_rhs_term s m (shiftR c)
  exact hEq.trans (h.symm.trans hTerm)

private lemma theta_E6_coset {s : ℝ} (hs : 0 < s) (c : Coset) :
    (∑' k : Fin 6 → ℤ, ((Real.exp (-Real.pi * s * (q (ePrimal (c, k)) : ℝ)) : ℝ) : ℂ)) =
    (((Real.sqrt (2 * s) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (6 * s) : ℝ) : ℂ)⁻¹ *
     ((Real.sqrt (6 * s) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (6 * s) : ℝ) : ℂ)⁻¹ *
     ((Real.sqrt (2 * s) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * s) : ℝ) : ℂ)⁻¹) *
    ∑' m : Fin 6 → ℤ,
      ((Real.exp (-Real.pi * s⁻¹ * ((qDual2 m : ℝ) / 6)) : ℝ) : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((shiftR c 0 : ℂ) * (m 0 : ℂ) + (shiftR c 1 : ℂ) * (m 1 : ℂ) +
         (shiftR c 2 : ℂ) * (m 2 : ℂ) + (shiftR c 3 : ℂ) * (m 3 : ℂ) +
         (shiftR c 4 : ℂ) * (m 4 : ℂ) + (shiftR c 5 : ℂ) * (m 5 : ℂ))) := by
  have h2s : 0 < 2 * s := by positivity
  have h6s : 0 < 6 * s := by positivity
  rw [theta_E6_coset_lhs hs c,
    tsum_shifted_gaussian_1d h2s (shiftR c 0),
    tsum_shifted_gaussian_1d h6s (shiftR c 1),
    tsum_shifted_gaussian_1d h6s (shiftR c 2),
    tsum_shifted_gaussian_1d h6s (shiftR c 3),
    tsum_shifted_gaussian_1d h2s (shiftR c 4),
    tsum_shifted_gaussian_1d h2s (shiftR c 5),
    mul6_comm, theta_E6_coset_rhs hs c]

theorem theta_E6_poisson {t : ℝ} (ht : 0 < t) :
    (∑' v : Fin 6 → ℤ, Real.exp (-Real.pi * (b⁻¹ * t) * (q v : ℝ))) =
      t⁻¹ ^ 3 * ∑' m : {m : Fin 6 → ℤ // inDual m},
        Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m.val : ℝ) / 6)) := by
  let s : ℝ := b⁻¹ * t
  have hs : 0 < s := mul_pos (inv_pos.mpr b_pos) ht
  have h2s : 0 < 2 * s := by positivity
  have h6s : 0 < 6 * s := by positivity
  have hpref :
      (((Real.sqrt (2 * s) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (6 * s) : ℝ) : ℂ)⁻¹ *
       ((Real.sqrt (6 * s) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (6 * s) : ℝ) : ℂ)⁻¹ *
       ((Real.sqrt (2 * s) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * s) : ℝ) : ℂ)⁻¹) * (24 : ℂ) =
      ((t⁻¹ ^ 3 : ℝ) : ℂ) := by
    have hR : ((Real.sqrt (2 * s))⁻¹ * (Real.sqrt (6 * s))⁻¹ *
        (Real.sqrt (6 * s))⁻¹ * (Real.sqrt (6 * s))⁻¹ *
        (Real.sqrt (2 * s))⁻¹ * (Real.sqrt (2 * s))⁻¹) * 24 = t⁻¹ ^ 3 := by
      have h12 : Real.sqrt (2 * s) * Real.sqrt (6 * s) = 2 * Real.sqrt 3 * s := by
        rw [← Real.sqrt_mul h2s.le]
        have : 2 * s * (6 * s) = (2 * s) ^ 2 * 3 := by ring
        rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * s)]
        ring
      have hprod : (Real.sqrt (2 * s) * Real.sqrt (6 * s)) ^ 3 = 24 * t ^ 3 := by
        rw [h12]
        have h3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
          rw [pow_succ, sq, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        calc (2 * Real.sqrt 3 * s) ^ 3 = 8 * Real.sqrt 3 ^ 3 * (b⁻¹ * t) ^ 3 := by dsimp only [s]; ring
          _ = 8 * (3 * Real.sqrt 3) * (b ^ 3)⁻¹ * t ^ 3 := by rw [h3]; ring
          _ = 24 * (Real.sqrt 3 * (Real.sqrt 3)⁻¹) * t ^ 3 := by rw [b_pow_three]; ring
          _ = 24 * t ^ 3 := by rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', mul_one]
      have hne : Real.sqrt (2 * s) * Real.sqrt (6 * s) ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.mpr h2s).ne' (Real.sqrt_pos.mpr h6s).ne'
      have htne : t ≠ 0 := ht.ne'
      calc ((Real.sqrt (2 * s))⁻¹ * (Real.sqrt (6 * s))⁻¹ *
            (Real.sqrt (6 * s))⁻¹ * (Real.sqrt (6 * s))⁻¹ *
            (Real.sqrt (2 * s))⁻¹ * (Real.sqrt (2 * s))⁻¹) * 24
          = ((Real.sqrt (2 * s) * Real.sqrt (6 * s)) ^ 3)⁻¹ * 24 := by
            field_simp [hne]
        _ = (24 * t ^ 3)⁻¹ * 24 := by rw [hprod]
        _ = t⁻¹ ^ 3 := by field_simp [htne]
    exact_mod_cast hR
  have hC :
      ((∑' v : Fin 6 → ℤ, Real.exp (-Real.pi * s * (q v : ℝ)) : ℝ) : ℂ) =
      ((t⁻¹ ^ 3 * ∑' m : {m : Fin 6 → ℤ // inDual m},
        Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m.val : ℝ) / 6)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    rw [← ePrimal.tsum_eq]
    have hsum_all : Summable (fun p : Coset × (Fin 6 → ℤ) =>
        ((Real.exp (-Real.pi * s * (q (ePrimal p) : ℝ)) : ℝ) : ℂ)) := by
      have hR : Summable (fun p : Coset × (Fin 6 → ℤ) => Real.exp (-Real.pi * s * (q (ePrimal p) : ℝ))) :=
        ePrimal.summable_iff.mpr (summable_primal_theta ht)
      exact Complex.ofRealCLM.summable hR
    rw [Summable.tsum_prod' hsum_all (fun c => hsum_all.comp_injective (Prod.mk_right_injective c))]
    rw [tsum_fintype]
    have hs_inv : s⁻¹ = b * t⁻¹ := by dsimp only [s]; rw [mul_inv, inv_inv]
    simp_rw [theta_E6_coset hs, hs_inv]
    rw [← Finset.mul_sum]
    have hsum_dual_c : ∀ c : Coset, Summable (fun m : Fin 6 → ℤ =>
        ((Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m : ℝ) / 6)) : ℝ) : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((shiftR c 0 : ℂ) * (m 0 : ℂ) + (shiftR c 1 : ℂ) * (m 1 : ℂ) +
           (shiftR c 2 : ℂ) * (m 2 : ℂ) + (shiftR c 3 : ℂ) * (m 3 : ℂ) +
           (shiftR c 4 : ℂ) * (m 4 : ℂ) + (shiftR c 5 : ℂ) * (m 5 : ℂ)))) := by
      intro c
      refine Summable.of_norm ?_
      have hnorm : ∀ m : Fin 6 → ℤ,
          ‖((Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m : ℝ) / 6)) : ℝ) : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              ((shiftR c 0 : ℂ) * (m 0 : ℂ) + (shiftR c 1 : ℂ) * (m 1 : ℂ) +
               (shiftR c 2 : ℂ) * (m 2 : ℂ) + (shiftR c 3 : ℂ) * (m 3 : ℂ) +
               (shiftR c 4 : ℂ) * (m 4 : ℂ) + (shiftR c 5 : ℂ) * (m 5 : ℂ)))‖ =
          Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m : ℝ) / 6)) := by
        intro m
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
        have hre0 : (-2 * (Real.pi : ℂ) * Complex.I *
            ((shiftR c 0 : ℂ) * (m 0 : ℂ) + (shiftR c 1 : ℂ) * (m 1 : ℂ) +
             (shiftR c 2 : ℂ) * (m 2 : ℂ) + (shiftR c 3 : ℂ) * (m 3 : ℂ) +
             (shiftR c 4 : ℂ) * (m 4 : ℂ) + (shiftR c 5 : ℂ) * (m 5 : ℂ))).re = 0 := by
          have : -2 * (Real.pi : ℂ) * Complex.I *
              ((shiftR c 0 : ℂ) * (m 0 : ℂ) + (shiftR c 1 : ℂ) * (m 1 : ℂ) +
               (shiftR c 2 : ℂ) * (m 2 : ℂ) + (shiftR c 3 : ℂ) * (m 3 : ℂ) +
               (shiftR c 4 : ℂ) * (m 4 : ℂ) + (shiftR c 5 : ℂ) * (m 5 : ℂ)) =
              (((-2 * Real.pi * (shiftR c 0 * (m 0 : ℝ) + shiftR c 1 * (m 1 : ℝ) +
                shiftR c 2 * (m 2 : ℝ) + shiftR c 3 * (m 3 : ℝ) +
                shiftR c 4 * (m 4 : ℝ) + shiftR c 5 * (m 5 : ℝ)) : ℝ)) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
        rw [hre0, Real.exp_zero, mul_one]
      simp_rw [hnorm]
      exact summable_dual_theta ht
    rw [← Summable.tsum_finsetSum (fun c _ => hsum_dual_c c)]
    simp_rw [← Finset.mul_sum, charSum_eq]
    have hsplit_ind : ∀ m : Fin 6 → ℤ,
        ((Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m : ℝ) / 6)) : ℝ) : ℂ) *
          (if inDual m then (24 : ℂ) else 0) =
        (24 : ℂ) * (if inDual m then ((Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m : ℝ) / 6)) : ℝ) : ℂ) else 0) := by
      intro m; split_ifs <;> ring
    simp_rw [hsplit_ind, tsum_mul_left]
    rw [← mul_assoc, hpref, Complex.ofReal_mul, Complex.ofReal_tsum]
    congr 1
    change _ = ∑' x : ↑{m : Fin 6 → ℤ | inDual m},
      ((Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 x.val : ℝ) / 6)) : ℝ) : ℂ)
    rw [tsum_subtype {m : Fin 6 → ℤ | inDual m}
      (fun m => ((Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m : ℝ) / 6)) : ℝ) : ℂ))]
    congr 1; ext m
    by_cases hm : inDual m <;> simp [Set.indicator, hm]
  exact Complex.ofReal_injective hC

-- Mellin representation for each nonzero vector v
lemma energy_eq_mellin (v : {v : Fin 6 → ℤ // v ≠ 0}) :
    energy v = (Real.pi ^ 4 / 6) *
      ∫ t in Ioi (0 : ℝ), t ^ 3 * Real.exp (-Real.pi * (b⁻¹ * t) * (q v.val : ℝ)) := by
  let A : ℝ := Real.pi * b⁻¹ * (q v.val : ℝ)
  have hqpos : (0 : ℝ) < (q v.val : ℝ) := by exact_mod_cast q_pos v.val v.property
  have hA : 0 < A := mul_pos (mul_pos Real.pi_pos (inv_pos.mpr b_pos)) hqpos
  have hcov := integral_comp_mul_left_Ioi (fun u : ℝ => u ^ 3 * Real.exp (-u)) 0 hA
  simp only [mul_zero, smul_eq_mul] at hcov
  have hpow3 : ∫ t in Ioi (0 : ℝ), (A * t) ^ 3 * Real.exp (-(A * t)) =
      A ^ 3 * ∫ t in Ioi (0 : ℝ), t ^ 3 * Real.exp (-Real.pi * (b⁻¹ * t) * (q v.val : ℝ)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only [A]
    have : -(Real.pi * b⁻¹ * (q v.val : ℝ) * t) = -Real.pi * (b⁻¹ * t) * (q v.val : ℝ) := by ring
    rw [this]; ring
  rw [hpow3, LaguerreM6Part1.integral_pow_mul_exp_neg 3] at hcov
  have h3f : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3f] at hcov
  have hval : ∫ t in Ioi (0 : ℝ), t ^ 3 * Real.exp (-Real.pi * (b⁻¹ * t) * (q v.val : ℝ)) =
      6 / A ^ 4 := by
    have hA4 : A ^ 4 ≠ 0 := pow_ne_zero 4 hA.ne'
    rw [eq_div_iff hA4]
    have h1 := congrArg (A * ·) hcov
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul] at h1
    have h2 : A * A ^ 3 = A ^ 4 := by ring
    rw [h2] at h1
    linarith
  rw [hval]
  unfold energy
  dsimp only [A]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hb : b ≠ 0 := b_pos.ne'
  have hq : (q v.val : ℝ) ≠ 0 := hqpos.ne'
  field_simp [hpi, hb, hq]

-- Primal integral on (1, ∞): ∫_1^∞ t^3 * exp(-c*t) dt = exp(-c) * (c^3 + 3c^2 + 6c + 6) / c^4
lemma integral_cube_mul_exp_Ioi_one {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (1 : ℝ), t ^ 3 * Real.exp (-c * t) =
      Real.exp (-c) * (c ^ 3 + 3 * c ^ 2 + 6 * c + 6) / c ^ 4 := by
  let g : ℝ → ℝ := fun s =>
    -((c ^ 3 * s ^ 3 + 3 * c ^ 2 * s ^ 2 + 6 * c * s + 6) / c ^ 4) * Real.exp (-c * s)
  have hd : ∀ t ∈ Ici (1 : ℝ), HasDerivAt g (t ^ 3 * Real.exp (-c * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => -((c ^ 3 * s ^ 3 + 3 * c ^ 2 * s ^ 2 + 6 * c * s + 6) / c ^ 4))
        (-((3 * c ^ 3 * t ^ 2 + 6 * c ^ 2 * t + 6 * c) / c ^ 4)) t := by
      have hp3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      have hp2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hp1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have hsum := (((hp3.const_mul (c ^ 3)).add (hp2.const_mul (3 * c ^ 2))).add
        (hp1.const_mul (6 * c))).add (hasDerivAt_const t (6 : ℝ))
      have hdiv := (hsum.div_const (c ^ 4)).neg
      convert hdiv using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-c * s)) (-c * Real.exp (-c * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -c * s) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      simpa [mul_comm] using hlin.exp
    have h3 := h1.mul h2
    convert h3 using 1
    have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc.ne'
    field_simp [hc4]
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hterm : ∀ k : ℕ, Tendsto (fun s : ℝ => s ^ k * Real.exp (-c * s)) atTop (𝓝 0) := by
      intro k
      have h := (LaguerreM6Part1.tendsto_pow_mul_exp_neg_atTop k).comp
        (Tendsto.const_mul_atTop hc tendsto_id)
      have heq : (fun s : ℝ => s ^ k * Real.exp (-c * s)) =
          fun s : ℝ => (c ^ k)⁻¹ * ((c * s) ^ k * Real.exp (-(c * s))) := by
        ext s
        have hck : c ^ k ≠ 0 := pow_ne_zero k hc.ne'
        rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hck, one_mul, neg_mul]
      rw [heq]
      simpa using h.const_mul (c ^ k)⁻¹
    have hrew : g = fun s : ℝ =>
        -(c⁻¹ * (s ^ 3 * Real.exp (-c * s))) +
        -(3 * (c ^ 2)⁻¹ * (s ^ 2 * Real.exp (-c * s))) +
        -(6 * (c ^ 3)⁻¹ * (s ^ 1 * Real.exp (-c * s))) +
        -(6 * (c ^ 4)⁻¹ * (s ^ 0 * Real.exp (-c * s))) := by
      ext s; dsimp only [g]
      have hc0 : c ≠ 0 := hc.ne'
      field_simp [hc0]; ring
    rw [hrew]
    simpa using ((((hterm 3).const_mul c⁻¹).neg.add
      (((hterm 2).const_mul (3 * (c ^ 2)⁻¹)).neg)).add
      (((hterm 1).const_mul (6 * (c ^ 3)⁻¹)).neg)).add
      (((hterm 0).const_mul (6 * (c ^ 4)⁻¹)).neg)
  have hnn : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ t ^ 3 * Real.exp (-c * t) := fun t ht => by
    have ht0 : 0 ≤ t := le_trans zero_le_one (le_of_lt ht)
    positivity
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim]
  dsimp only [g]
  simp only [one_pow, mul_one, zero_sub, neg_mul, neg_neg]
  ring

-- Change of variable on Ioc 0 1 to Ioi 1: ∫ t in Ioc 0 1, exp(-c / t) = ∫ u in Ioi 1, (u^2)⁻¹ * exp(-c * u)
lemma integral_exp_neg_div_Ioc {c : ℝ} (_hc : 0 < c) :
    ∫ t in Ioc (0 : ℝ) 1, Real.exp (-c * t⁻¹) =
      ∫ u in Ioi (1 : ℝ), (u ^ 2)⁻¹ * Real.exp (-c * u) := by
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have himg : (fun u : ℝ => u⁻¹) '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x
    simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨inv_pos.mpr (lt_trans zero_lt_one hu), inv_lt_one_of_one_lt₀ hu⟩
    · rintro ⟨hx0, hx1⟩
      exact ⟨x⁻¹, one_lt_inv₀ hx0 |>.mpr hx1, inv_inv x⟩
  rw [← himg]
  have hderiv : ∀ u ∈ Ioi (1 : ℝ),
      HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(u ^ 2)⁻¹) (Ioi 1) u := fun u hu =>
    (hasDerivAt_inv (ne_of_gt (lt_trans zero_lt_one hu))).hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ => x⁻¹) (Ioi (1 : ℝ)) := fun x _ y _ hxy => by
    simpa [inv_inv] using congrArg Inv.inv hxy
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun t : ℝ => Real.exp (-c * t⁻¹))
  rw [hcov]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  simp only [inv_inv, smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0))]

noncomputable def primalTerm (v : {v : Fin 6 → ℤ // v ≠ 0}) : ℝ :=
  let c := Real.pi * b⁻¹ * (q v.val : ℝ)
  Real.exp (-c) * (c ^ 3 + 3 * c ^ 2 + 6 * c + 6) / c ^ 4

noncomputable def dualTerm (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) : ℝ :=
  let c := Real.pi * b * ((qDual2 m.val : ℝ) / 6)
  Real.exp (-c) * ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (c + t)

lemma qDual2_pos {m : Fin 6 → ℤ} (hm : m ≠ 0) : 0 < qDual2 m := by
  unfold qDual2
  have h0 : 0 ≤ m 0 ^ 2 := sq_nonneg _
  have h1 : 0 ≤ m 1 ^ 2 := sq_nonneg _
  have h2 : 0 ≤ m 2 ^ 2 := sq_nonneg _
  have h3 : 0 ≤ m 3 ^ 2 := sq_nonneg _
  have h4 : 0 ≤ m 4 ^ 2 := sq_nonneg _
  have h5 : 0 ≤ m 5 ^ 2 := sq_nonneg _
  by_contra hle
  push Not at hle
  have hm0 : m 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hm1 : m 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hm2 : m 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hm3 : m 3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hm4 : m 4 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hm5 : m 5 = 0 := sq_eq_zero_iff.mp (by linarith)
  apply hm; funext i; fin_cases i <;> assumption

lemma primalTerm_nonneg (v : {v : Fin 6 → ℤ // v ≠ 0}) : 0 ≤ primalTerm v := by
  unfold primalTerm
  have hq : (0 : ℝ) < (q v.val : ℝ) := by exact_mod_cast q_pos v.val v.property
  have hc : 0 < Real.pi * b⁻¹ * (q v.val : ℝ) :=
    mul_pos (mul_pos Real.pi_pos (inv_pos.mpr b_pos)) hq
  positivity

lemma dualTerm_nonneg (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) : 0 ≤ dualTerm m := by
  unfold dualTerm
  have hq : (0 : ℝ) < (qDual2 m.val : ℝ) := by exact_mod_cast qDual2_pos m.property.2
  have hc : 0 < Real.pi * b * ((qDual2 m.val : ℝ) / 6) :=
    mul_pos (mul_pos Real.pi_pos b_pos) (by positivity)
  apply mul_nonneg (Real.exp_pos _).le
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  have hct : 0 < Real.pi * b * ((qDual2 m.val : ℝ) / 6) + t := add_pos hc ht
  positivity

lemma summable_primalTerm : Summable primalTerm := by
  have hb2 : b < 2 := by
    have h6 : b ^ 6 < 2 ^ 6 := by rw [b_pow_six]; norm_num
    by_contra hge
    push Not at hge
    have : (2 : ℝ) ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ (by norm_num) hge 6
    linarith
  have hbase : Summable (fun v : {v : Fin 6 → ℤ // v ≠ 0} =>
      16 * Real.exp (-Real.pi * (b⁻¹ * 1) * (q v.val : ℝ))) :=
    ((summable_primal_theta zero_lt_one).subtype _).mul_left 16
  refine Summable.of_nonneg_of_le primalTerm_nonneg ?_ hbase
  intro v
  unfold primalTerm
  dsimp only
  have hq2 : (2 : ℤ) ≤ q v.val := by
    have hpos := q_pos v.val v.property
    rcases q_even v.val with ⟨k, hk⟩
    omega
  have hqR : (2 : ℝ) ≤ (q v.val : ℝ) := by exact_mod_cast hq2
  have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hc1 : (1 : ℝ) ≤ Real.pi * b⁻¹ * (q v.val : ℝ) := by
    have h1 : (1 : ℝ) / 2 < b⁻¹ := by
      rw [one_div]; exact inv_strictAnti₀ b_pos hb2
    have h2 : (3 : ℝ) / 2 < Real.pi * b⁻¹ := by nlinarith
    nlinarith
  have hcpos : 0 < Real.pi * b⁻¹ * (q v.val : ℝ) := by linarith
  have hexp_eq : Real.exp (-(Real.pi * b⁻¹ * (q v.val : ℝ))) =
      Real.exp (-Real.pi * (b⁻¹ * 1) * (q v.val : ℝ)) := by congr 1; ring
  rw [hexp_eq]
  set c := Real.pi * b⁻¹ * (q v.val : ℝ)
  have hnum : c ^ 3 + 3 * c ^ 2 + 6 * c + 6 ≤ 16 * c ^ 4 := by
    have h2 : c ≤ c ^ 2 := by nlinarith
    have h3 : c ^ 2 ≤ c ^ 3 := by nlinarith
    have h4 : c ^ 3 ≤ c ^ 4 := by nlinarith
    nlinarith
  rw [div_le_iff₀ (pow_pos hcpos 4)]
  calc Real.exp (-Real.pi * (b⁻¹ * 1) * (q v.val : ℝ)) * (c ^ 3 + 3 * c ^ 2 + 6 * c + 6)
      ≤ Real.exp (-Real.pi * (b⁻¹ * 1) * (q v.val : ℝ)) * (16 * c ^ 4) :=
        mul_le_mul_of_nonneg_left hnum (Real.exp_pos _).le
    _ = 16 * Real.exp (-Real.pi * (b⁻¹ * 1) * (q v.val : ℝ)) * c ^ 4 := by ring

lemma summable_dualTerm : Summable dualTerm := by
  have hbase : Summable (fun m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0} =>
      Real.exp (-Real.pi * (b * 1⁻¹) * ((qDual2 m.val : ℝ) / 6))) :=
    (summable_dual_theta zero_lt_one).subtype _
  refine Summable.of_nonneg_of_le dualTerm_nonneg ?_ hbase
  intro m
  unfold dualTerm
  dsimp only
  have hq : (0 : ℝ) < (qDual2 m.val : ℝ) := by exact_mod_cast qDual2_pos m.property.2
  have hc : 0 < Real.pi * b * ((qDual2 m.val : ℝ) / 6) :=
    mul_pos (mul_pos Real.pi_pos b_pos) (by positivity)
  have hI_le : ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) /
      (Real.pi * b * ((qDual2 m.val : ℝ) / 6) + t) ≤ 1 := by
    have hint1 : IntegrableOn (fun t : ℝ => t * Real.exp (-t) /
        (Real.pi * b * ((qDual2 m.val : ℝ) / 6) + t)) (Ioi 0) volume := by
      simpa using LaguerreM6Part1.integrableOn_pow_exp_div hc 1
    have hint0 : IntegrableOn (fun t : ℝ => t ^ 0 * Real.exp (-t)) (Ioi 0) volume :=
      LaguerreM6Part1.integrableOn_pow_mul_exp_neg 0
    calc ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) /
            (Real.pi * b * ((qDual2 m.val : ℝ) / 6) + t)
        ≤ ∫ t in Ioi (0 : ℝ), t ^ 0 * Real.exp (-t) := by
          apply setIntegral_mono_on hint1 hint0 measurableSet_Ioi
          intro t ht
          have ht0 : 0 ≤ t := le_of_lt ht
          have hct : 0 < Real.pi * b * ((qDual2 m.val : ℝ) / 6) + t := add_pos hc ht
          rw [pow_zero, one_mul, div_le_iff₀ hct]
          nlinarith [Real.exp_pos (-t)]
      _ = 1 := by rw [LaguerreM6Part1.integral_pow_mul_exp_neg 0]; norm_num [Nat.factorial]
  have hexp_eq : Real.exp (-(Real.pi * b * ((qDual2 m.val : ℝ) / 6))) =
      Real.exp (-Real.pi * (b * 1⁻¹) * ((qDual2 m.val : ℝ) / 6)) := by congr 1; ring
  rw [hexp_eq]
  calc Real.exp (-Real.pi * (b * 1⁻¹) * ((qDual2 m.val : ℝ) / 6)) *
        ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (Real.pi * b * ((qDual2 m.val : ℝ) / 6) + t)
      ≤ Real.exp (-Real.pi * (b * 1⁻¹) * ((qDual2 m.val : ℝ) / 6)) * 1 :=
        mul_le_mul_of_nonneg_left hI_le (Real.exp_pos _).le
    _ = Real.exp (-Real.pi * (b * 1⁻¹) * ((qDual2 m.val : ℝ) / 6)) := mul_one _

lemma tsum_sub_zero {α : Type*} [Zero α] [DecidableEq α] {f : α → ℝ} (hf : Summable f) :
    (∑' x : α, f x) = f 0 + ∑' x : {x : α // x ≠ 0}, f x.val := by
  have h := hf.tsum_eq_add_tsum_ite 0
  rw [h]
  congr 1
  have heq : (∑' x : {x : α // x ≠ 0}, f x.val) = ∑' x : α, if x = 0 then 0 else f x := by
    have h1 := tsum_subtype (s := {x : α | x ≠ 0}) f
    change (∑' x : ↑{x : α | x ≠ 0}, f x.val) = _
    rw [h1]
    congr 1; ext x
    by_cases hx : x = 0 <;> simp [Set.indicator, hx]
  exact heq.symm

lemma tsum_dual_sub_zero {t : ℝ} (ht : 0 < t) :
    (∑' m : {m : Fin 6 → ℤ // inDual m},
      Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m.val : ℝ) / 6))) =
    1 + ∑' m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0},
      Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m.val : ℝ) / 6)) := by
  have hin0 : inDual (0 : Fin 6 → ℤ) := by
    refine ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have hsum : Summable (fun m : {m : Fin 6 → ℤ // inDual m} =>
      Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m.val : ℝ) / 6))) :=
    (summable_dual_theta ht).subtype _
  have h := hsum.tsum_eq_add_tsum_ite ⟨0, hin0⟩
  rw [h]
  have h0 : Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 (0 : Fin 6 → ℤ) : ℝ) / 6)) = 1 := by
    simp [qDual2]
  rw [h0]
  congr 1
  let e : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0} ≃
      ↑{m : {m : Fin 6 → ℤ // inDual m} | m ≠ ⟨0, hin0⟩} :=
    { toFun := fun m => ⟨⟨m.val, m.property.1⟩, fun h => m.property.2 (congrArg Subtype.val h)⟩
      invFun := fun m => ⟨m.val.val, m.val.property, fun h => m.property (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  symm
  have he_tsum : (∑' m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0},
      Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m.val : ℝ) / 6))) =
      ∑' x : ↑{m : {m : Fin 6 → ℤ // inDual m} | m ≠ ⟨0, hin0⟩},
        Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 x.val.val : ℝ) / 6)) :=
    e.tsum_eq (fun x : ↑{m : {m : Fin 6 → ℤ // inDual m} | m ≠ ⟨0, hin0⟩} =>
      Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 x.val.val : ℝ) / 6)))
  rw [he_tsum, tsum_subtype {m : {m : Fin 6 → ℤ // inDual m} | m ≠ ⟨0, hin0⟩}
    (fun n : {m : Fin 6 → ℤ // inDual m} => Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 n.val : ℝ) / 6)))]
  congr 1; ext m
  by_cases hm : m = ⟨0, hin0⟩ <;> simp [Set.indicator, hm]

theorem energy_mellin_split :
    Summable energy ∧
    tsum energy = (Real.pi ^ 4 / 6) *
      (3 / 4 + tsum primalTerm + tsum dualTerm) := by
  have hpi4 : (0 : ℝ) ≤ Real.pi ^ 4 / 6 := by positivity
  have henn : (∑' v : {v : Fin 6 → ℤ // v ≠ 0}, ENNReal.ofReal (energy v)) =
      ENNReal.ofReal ((Real.pi ^ 4 / 6) * (3 / 4 + tsum primalTerm + tsum dualTerm)) := by
    have hstep1 : ∀ v : {v : Fin 6 → ℤ // v ≠ 0},
        ENNReal.ofReal (energy v) = ENNReal.ofReal (Real.pi ^ 4 / 6) *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 3 * Real.exp (-Real.pi * (b⁻¹ * t) * (q v.val : ℝ))) := by
      intro v
      rw [energy_eq_mellin v, ENNReal.ofReal_mul hpi4]
      congr 1
      have hq : (0 : ℝ) < (q v.val : ℝ) := by exact_mod_cast q_pos v.val v.property
      have hc : 0 < Real.pi * b⁻¹ * (q v.val : ℝ) :=
        mul_pos (mul_pos Real.pi_pos (inv_pos.mpr b_pos)) hq
      have hint : IntegrableOn (fun t : ℝ => t ^ 3 * Real.exp (-Real.pi * (b⁻¹ * t) * (q v.val : ℝ)))
          (Ioi 0) volume := by
        have h1 : IntegrableOn (fun t : ℝ => (Real.pi * b⁻¹ * (q v.val : ℝ) * t) ^ 3 *
            Real.exp (-(Real.pi * b⁻¹ * (q v.val : ℝ) * t))) (Ioi 0) volume := by
          refine ((LaguerreM6Part1.integrableOn_exp_neg_mul (half_pos hc) 0).const_mul
            ((2 : ℝ) ^ 3 * (Nat.factorial 3 : ℝ))).mono' ?_ ?_
          · exact (((continuous_const.mul continuous_id).pow 3).mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have hct0 : 0 ≤ Real.pi * b⁻¹ * (q v.val : ℝ) * t := mul_nonneg hc.le ht.le
            rw [Real.norm_of_nonneg (by positivity)]
            have hle := LaguerreM6Part1.pow_mul_exp_neg_le 3 hct0
            convert hle using 2; ring
        have h2 := h1.const_mul ((Real.pi * b⁻¹ * (q v.val : ℝ)) ^ 3)⁻¹
        refine IntegrableOn.congr_fun h2 (fun t _ => ?_) measurableSet_Ioi
        set C := Real.pi * b⁻¹ * (q v.val : ℝ)
        have hc3 : C ^ 3 ≠ 0 := pow_ne_zero 3 hc.ne'
        rw [mul_pow C t 3, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc3, one_mul]
        congr 2; dsimp only [C]; ring
      rw [ofReal_integral_eq_lintegral_ofReal hint]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := le_of_lt ht
      positivity
    simp_rw [hstep1, ENNReal.tsum_mul_left]
    rw [← lintegral_tsum (fun v => by
      exact (ENNReal.continuous_ofReal.comp ((continuous_pow 3).mul
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_const.mul continuous_id)).mul continuous_const)))).aemeasurable)]
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; exact not_lt_of_ge hx1.2 hx2
    rw [hunion, lintegral_union measurableSet_Ioi hdisj]
    have hIoi1 : (∫⁻ t in Ioi (1 : ℝ), ∑' v : {v : Fin 6 → ℤ // v ≠ 0},
        ENNReal.ofReal (t ^ 3 * Real.exp (-Real.pi * (b⁻¹ * t) * (q v.val : ℝ)))) =
        ENNReal.ofReal (tsum primalTerm) := by
      rw [lintegral_tsum (fun v => by
        exact (ENNReal.continuous_ofReal.comp ((continuous_pow 3).mul
          (Real.continuous_exp.comp ((continuous_const.mul (continuous_const.mul continuous_id)).mul continuous_const)))).aemeasurable)]
      rw [ENNReal.ofReal_tsum_of_nonneg primalTerm_nonneg summable_primalTerm]
      congr 1; ext v
      have hq : (0 : ℝ) < (q v.val : ℝ) := by exact_mod_cast q_pos v.val v.property
      have hc : 0 < Real.pi * b⁻¹ * (q v.val : ℝ) :=
        mul_pos (mul_pos Real.pi_pos (inv_pos.mpr b_pos)) hq
      have hint1 : IntegrableOn (fun t : ℝ => t ^ 3 * Real.exp (-(Real.pi * b⁻¹ * (q v.val : ℝ)) * t))
          (Ioi 1) volume := by
        refine ((LaguerreM6Part1.integrableOn_exp_neg_mul (half_pos hc) 1).const_mul
          (((Real.pi * b⁻¹ * (q v.val : ℝ)) ^ 3)⁻¹ * ((2 : ℝ) ^ 3 * (Nat.factorial 3 : ℝ)))).mono' ?_ ?_
        · exact ((continuous_pow 3).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 ≤ t := le_trans zero_le_one (le_of_lt ht)
          set C := Real.pi * b⁻¹ * (q v.val : ℝ)
          have hct0 : 0 ≤ C * t := mul_nonneg hc.le ht0
          rw [Real.norm_of_nonneg (by positivity)]
          have hle := LaguerreM6Part1.pow_mul_exp_neg_le 3 hct0
          have hc3 : C ^ 3 ≠ 0 := pow_ne_zero 3 hc.ne'
          have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (pow_nonneg hc.le 3))
          have hL : (C ^ 3)⁻¹ * ((C * t) ^ 3 * Real.exp (-(C * t))) = t ^ 3 * Real.exp (-C * t) := by
            have : -(C * t) = -C * t := by ring
            rw [this, mul_pow C t 3, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc3, one_mul]
          have hR : (C ^ 3)⁻¹ * (2 ^ 3 * (Nat.factorial 3 : ℝ) * Real.exp (-(1 / 2) * (C * t))) =
              (C ^ 3)⁻¹ * (2 ^ 3 * (Nat.factorial 3 : ℝ)) * Real.exp (-(C / 2) * t) := by
            rw [← mul_assoc]
            congr 2
            ring
          linarith
      simp_rw [show ∀ t : ℝ, t ^ 3 * Real.exp (-Real.pi * (b⁻¹ * t) * (q v.val : ℝ)) =
          t ^ 3 * Real.exp (-(Real.pi * b⁻¹ * (q v.val : ℝ)) * t) from fun t => by congr 2; ring]
      rw [← ofReal_integral_eq_lintegral_ofReal hint1, integral_cube_mul_exp_Ioi_one hc]
      · rfl
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 ≤ t := le_trans zero_le_one (le_of_lt ht)
        positivity
    have hIoc : (∫⁻ t in Ioc (0 : ℝ) 1, ∑' v : {v : Fin 6 → ℤ // v ≠ 0},
        ENNReal.ofReal (t ^ 3 * Real.exp (-Real.pi * (b⁻¹ * t) * (q v.val : ℝ)))) =
        ENNReal.ofReal (3 / 4) + ENNReal.ofReal (tsum dualTerm) := by
      have hae : (fun t : ℝ => ∑' v : {v : Fin 6 → ℤ // v ≠ 0},
            ENNReal.ofReal (t ^ 3 * Real.exp (-Real.pi * (b⁻¹ * t) * (q v.val : ℝ)))) =ᵐ[volume.restrict (Ioc 0 1)]
          (fun t : ℝ => ENNReal.ofReal (1 - t ^ 3) +
            ∑' m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0},
              ENNReal.ofReal (Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m.val : ℝ) / 6)))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht0 : 0 < t := ht.1
        have ht1 : t ≤ 1 := ht.2
        have hsum_p : Summable (fun v : {v : Fin 6 → ℤ // v ≠ 0} =>
            t ^ 3 * Real.exp (-Real.pi * (b⁻¹ * t) * (q v.val : ℝ))) :=
          ((summable_primal_theta ht0).subtype _).mul_left (t ^ 3)
        have hsum_d : Summable (fun m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0} =>
            Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m.val : ℝ) / 6))) :=
          (summable_dual_theta ht0).subtype _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun v => by positivity) hsum_p,
          ← ENNReal.ofReal_tsum_of_nonneg (fun m => (Real.exp_pos _).le) hsum_d,
          ← ENNReal.ofReal_add (by nlinarith [sq_nonneg t]) (tsum_nonneg fun m => (Real.exp_pos _).le)]
        congr 1
        rw [tsum_mul_left]
        have hpois := theta_E6_poisson ht0
        rw [tsum_sub_zero (summable_primal_theta ht0), tsum_dual_sub_zero ht0] at hpois
        have hq0 : Real.exp (-Real.pi * (b⁻¹ * t) * (q 0 : ℝ)) = 1 := by simp [q]
        rw [hq0] at hpois
        have hmul := congrArg (t ^ 3 * ·) hpois
        have ht3 : t ^ 3 * t⁻¹ ^ 3 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow]
        rw [← mul_assoc (t ^ 3) (t⁻¹ ^ 3), ht3, one_mul] at hmul
        linarith
      rw [lintegral_congr_ae hae]
      have hmeas1 : Measurable (fun t : ℝ => ENNReal.ofReal (1 - t ^ 3)) :=
        ENNReal.continuous_ofReal.comp (continuous_const.sub (continuous_pow 3)) |>.measurable
      rw [lintegral_add_left hmeas1]
      congr 1
      · have hint_poly : IntegrableOn (fun t : ℝ => 1 - t ^ 3) (Ioc 0 1) volume :=
          (continuous_const.sub (continuous_pow 3)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint_poly]
        · congr 1
          rw [← intervalIntegral.integral_of_le zero_le_one]
          have h1 : (∫ t in (0 : ℝ)..1, (1 - t ^ 3)) =
              (∫ t in (0 : ℝ)..1, (1 : ℝ)) - ∫ t in (0 : ℝ)..1, t ^ 3 :=
            intervalIntegral.integral_sub intervalIntegrable_const ((continuous_pow 3).intervalIntegrable 0 1)
          rw [h1, intervalIntegral.integral_const, smul_eq_mul, integral_pow]
          norm_num
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          change 0 ≤ 1 - t ^ 3
          have ht0 : 0 ≤ t := le_of_lt ht.1
          have ht1 : t ≤ 1 := ht.2
          have : t ^ 3 ≤ 1 := by nlinarith [sq_nonneg t]
          linarith
      · rw [lintegral_tsum (fun m => by
          refine ContinuousOn.aemeasurable ?_ measurableSet_Ioc
          intro t ht
          have htne : t ≠ 0 := ne_of_gt ht.1
          exact (ENNReal.continuous_ofReal.continuousAt.comp
            (Real.continuous_exp.continuousAt.comp
              ((continuousAt_const.mul (continuousAt_const.mul (continuousAt_inv₀ htne))).mul
                continuousAt_const))).continuousWithinAt)]
        rw [ENNReal.ofReal_tsum_of_nonneg dualTerm_nonneg summable_dualTerm]
        congr 1; ext m
        have hq : (0 : ℝ) < (qDual2 m.val : ℝ) := by exact_mod_cast qDual2_pos m.property.2
        have hc : 0 < Real.pi * b * ((qDual2 m.val : ℝ) / 6) :=
          mul_pos (mul_pos Real.pi_pos b_pos) (by positivity)
        have hint_d : IntegrableOn (fun t : ℝ => Real.exp (-(Real.pi * b * ((qDual2 m.val : ℝ) / 6)) * t⁻¹))
            (Ioc 0 1) volume := by
          refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
          · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
            intro t ht
            exact (Real.continuous_exp.continuousAt.comp
              (continuousAt_const.mul (continuousAt_inv₀ (ne_of_gt ht.1)))).continuousWithinAt
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (by have : 0 < t⁻¹ := inv_pos.mpr ht.1; nlinarith)
        simp_rw [show ∀ t : ℝ, Real.exp (-Real.pi * (b * t⁻¹) * ((qDual2 m.val : ℝ) / 6)) =
            Real.exp (-(Real.pi * b * ((qDual2 m.val : ℝ) / 6)) * t⁻¹) from fun t => by congr 1; ring]
        rw [← ofReal_integral_eq_lintegral_ofReal hint_d,
          integral_exp_neg_div_Ioc hc, LaguerreM6Part1.integral_inv_sq_mul_exp hc]
        · rfl
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
          exact (Real.exp_pos _).le
    rw [hIoc, hIoi1]
    have hnn_d : 0 ≤ tsum dualTerm := tsum_nonneg dualTerm_nonneg
    have hnn_p : 0 ≤ tsum primalTerm := tsum_nonneg primalTerm_nonneg
    rw [← ENNReal.ofReal_add (by norm_num) hnn_d,
      ← ENNReal.ofReal_add (by linarith) hnn_p,
      ← ENNReal.ofReal_mul hpi4]
    congr 1; ring
  have hnn_e : ∀ v : {v : Fin 6 → ℤ // v ≠ 0}, 0 ≤ energy v := fun v => by
    unfold energy
    have hq : (0 : ℝ) < (q v.val : ℝ) := by exact_mod_cast q_pos v.val v.property
    positivity
  have hsum_nn : Summable (fun v : {v : Fin 6 → ℤ // v ≠ 0} => Real.toNNReal (energy v)) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    have hne : (∑' v : {v : Fin 6 → ℤ // v ≠ 0}, ENNReal.ofReal (energy v)) ≠ ⊤ := by
      rw [henn]; exact ENNReal.ofReal_ne_top
    simpa [ENNReal.ofReal] using hne
  have hsum_e : Summable energy :=
    (NNReal.summable_coe.mpr hsum_nn).congr (fun v => Real.coe_toNNReal _ (hnn_e v))
  refine ⟨hsum_e, ?_⟩
  have h1 : ENNReal.ofReal (tsum energy) =
      ENNReal.ofReal ((Real.pi ^ 4 / 6) * (3 / 4 + tsum primalTerm + tsum dualTerm)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnn_e hsum_e, henn]
  have hnn_rhs : 0 ≤ (Real.pi ^ 4 / 6) * (3 / 4 + tsum primalTerm + tsum dualTerm) := by
    have h1p : 0 ≤ tsum primalTerm := tsum_nonneg primalTerm_nonneg
    have h1d : 0 ≤ tsum dualTerm := tsum_nonneg dualTerm_nonneg
    exact mul_nonneg hpi4 (by linarith)
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn_e) hnn_rhs).mp h1

end LaguerreM6Part3Poisson
