import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: Basic, WaveData, FactorCount, Energy. Grouped and scoped for this proof. -/
/- Basic.lean -/
section
namespace SpectralChen

def Partner (m : ℕ) : Prop := m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q * r

def Represents (N : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p < N ∧ Partner (N - p)

def EventuallyChen : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → Represents N

theorem represents_iff {N : ℕ} : Represents N ↔
    ∃ p : ℕ, p.Prime ∧ ((∃ q : ℕ, q.Prime ∧ N = p + q) ∨
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ N = p + q * r) := by
  constructor
  · rintro ⟨p, hp, hpn, h | ⟨q, r, hq, hr, h⟩⟩
    · exact ⟨p, hp, .inl ⟨_, h, by omega⟩⟩
    · exact ⟨p, hp, .inr ⟨q, r, hq, hr, by omega⟩⟩
  · rintro ⟨p, hp, ⟨q, hq, h⟩ | ⟨q, r, hq, hr, h⟩⟩
    · exact ⟨p, hp, by have := hq.pos; omega, .inl (by simpa [h] using hq)⟩
    · have hpos := Nat.mul_pos hq.pos hr.pos
      exact ⟨p, hp, by omega, .inr ⟨q, r, hq, hr, by omega⟩⟩

end SpectralChen
end


/- WaveData.lean -/
section
namespace SpectralChen

def center (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun m => N ≤ 4 * m ∧ 4 * m ≤ 3 * N ∧ m.Coprime N)

theorem mem_center {N m : ℕ} : m ∈ center N ↔
    m < N ∧ N ≤ 4 * m ∧ 4 * m ≤ 3 * N ∧ m.Coprime N := by
  simp [center]

theorem reflect_center {N m : ℕ} (hm : m ∈ center N) : N - m ∈ center N := by
  obtain ⟨hl, h₁, h₂, hc⟩ := mem_center.mp hm
  exact mem_center.mpr ⟨by omega, by omega, by omega,
    (Nat.coprime_self_sub_left hl.le).mpr hc⟩

theorem center_gt_one {N m : ℕ} (hN : 5 ≤ N) (hm : m ∈ center N) : 1 < m := by
  have := (mem_center.mp hm).2.1
  omega

structure WaveData where
  b : ℝ
  s : ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ
  U : ℕ → ℝ
  V : ℕ → ℝ

structure LocalBounds (N : ℕ) (w : WaveData) : Prop where
  b_pos : 0 < w.b
  b_le : w.b ≤ 2/5
  s_ge : 1 ≤ w.s
  left : ∀ m ∈ center N, Partner m → w.A m * w.B m ≤ w.b
  primeU : ∀ y ∈ center N, y.Prime → w.U y ^ 2 = 3/20
  primeV : ∀ y ∈ center N, y.Prime → w.U y * w.V y = 3/20 * w.s
  low : ∀ y ∈ center N, y.primeFactorsList.length ≤ 3 → 0 ≤ w.U y * w.V y

end SpectralChen
end


/- FactorCount.lean -/
section
namespace SpectralChen

theorem prime_iff_length {n : ℕ} : n.Prime ↔ n.primeFactorsList.length = 1 := by
  refine ⟨fun hp => by simp [Nat.primeFactorsList_prime hp], fun h => ?_⟩
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have hp' := Nat.prime_of_mem_primeFactorsList (n := n) (p := p) (by simp [hp])
  have he : p = n := by simpa [hp] using Nat.prod_primeFactorsList hn
  exact he ▸ hp'

theorem semiprime_iff_length {n : ℕ} :
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n = q * r) ↔ n.primeFactorsList.length = 2 := by
  constructor
  · rintro ⟨q, r, hq, hr, rfl⟩
    simpa [Nat.primeFactorsList_prime hq, Nat.primeFactorsList_prime hr] using
      (Nat.perm_primeFactorsList_mul hq.ne_zero hr.ne_zero).length_eq
  · intro h
    have hn : n ≠ 0 := by rintro rfl; simp at h
    obtain ⟨q, r, he⟩ : ∃ q r, n.primeFactorsList = [q, r] :=
      ⟨_, _, List.eq_getElem_of_length_eq_two n.primeFactorsList h⟩
    exact ⟨q, r, Nat.prime_of_mem_primeFactorsList (n := n) (by simp [he]),
      Nat.prime_of_mem_primeFactorsList (n := n) (by simp [he]),
      by simpa [he] using (Nat.prod_primeFactorsList hn).symm⟩

theorem partner_iff_length {n : ℕ} (hn : 1 < n) :
    Partner n ↔ n.primeFactorsList.length ≤ 2 := by
  rw [Partner, prime_iff_length, semiprime_iff_length]
  have he := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil n).mpr hn)
  omega

end SpectralChen
end


/- Energy.lean -/
section
noncomputable section
namespace SpectralChen

def response (s r : ℝ) : ℝ := 2 * r / (Real.sqrt (s ^ 2 + 10*r/3) + s)

theorem response_nonneg {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) :
    0 ≤ response s r := by
  have hs' : 0 < s := by linarith
  unfold response
  positivity

theorem response_eq {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) :
    s * response s r + response s r ^ 2 * (5/6) = r := by
  have hs' : 0 < s := by linarith
  have hsq := Real.sq_sqrt (show 0 ≤ s ^ 2 + 10*r/3 by positivity)
  have he : response s r = 2 * (3/10) * (Real.sqrt (s ^ 2 + 10*r/3) - s) := by
    unfold response
    apply (div_eq_iff (by positivity)).mpr
    linarith
  rw [he]
  linarith

theorem response_cost {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) :
    r / s ≤ response s r + response s r ^ 2 * (5/6) ∧
    response s r + response s r ^ 2 * (5/6) ≤ r := by
  have he := response_eq hs hr
  constructor
  · apply (div_le_iff₀ (show 0 < s by linarith)).mpr
    linarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (response s r))]
  · linarith [mul_nonneg (sub_nonneg.mpr hs) (response_nonneg hs hr)]

namespace WaveData

def F (w : WaveData) (m : ℕ) := w.A m * w.B m

def ratio (w : WaveData) (m : ℕ) :=
  if 3 ≤ m.primeFactorsList.length then max (w.B m / w.A m) 0 else 0

def h (w : WaveData) (m : ℕ) := response w.s (w.ratio m)
def G (w : WaveData) (m : ℕ) := w.A m ^ 2 * w.h m
def G₂ (w : WaveData) (m : ℕ) := w.A m ^ 2 * w.h m ^ 2 * (5/6)
def excess (w : WaveData) (m : ℕ) :=
  if 3 ≤ m.primeFactorsList.length then max (w.F m) 0 else 0

variable (w : WaveData) (m : ℕ)

theorem ratio_nonneg : 0 ≤ w.ratio m := by
  unfold ratio
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem scaled_ratio : w.A m ^ 2 * w.ratio m = w.excess m := by
  unfold ratio excess F
  split
  · rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
    by_cases hA : w.A m = 0
    · simp [hA]
    · congr 1
      field_simp
  · exact mul_zero _

theorem calibrated (hs : 1 ≤ w.s) : w.s * w.G m + w.G₂ m = w.excess m := by
  rw [← w.scaled_ratio m]
  unfold G G₂ h
  linarith only [congrArg (fun t => w.A m ^ 2 * t) (response_eq hs (w.ratio_nonneg m))]

theorem G_nonneg (hs : 1 ≤ w.s) : 0 ≤ w.G m :=
  mul_nonneg (sq_nonneg _) (response_nonneg hs (w.ratio_nonneg m))

theorem G₂_nonneg : 0 ≤ w.G₂ m := by
  unfold G₂
  positivity

theorem cost_le (hs : 1 ≤ w.s) : w.G m + w.G₂ m ≤ |w.F m| := by
  calc
    _ ≤ w.excess m := by
      rw [← w.calibrated m hs]
      exact add_le_add_left (le_mul_of_one_le_left (w.G_nonneg m hs) hs) _
    _ ≤ _ := by
      unfold excess
      split
      · exact max_le (le_abs_self _) (abs_nonneg _)
      · exact abs_nonneg _

end WaveData

open scoped Classical

def primeWeight (n : ℕ) : ℝ := if n.Prime then 1 else 0
def partnerWeight (n : ℕ) : ℝ := if Partner n then 1 else 0

namespace WaveData

def J (w : WaveData) (m : ℕ) :=
  if Partner m then w.b - w.F m else max (-w.F m) 0

theorem left_identity {m : ℕ} (w : WaveData) (hm : 1 < m) :
    w.b * partnerWeight m = w.F m - w.excess m + w.J m := by
  unfold excess J partnerWeight
  by_cases hp : Partner m
  · have hl : ¬3 ≤ m.primeFactorsList.length := by
      have := (partner_iff_length hm).mp hp
      omega
    rw [ite_eq_left hp, ite_eq_left hp, ite_eq_right hl]
    ring
  · have hl : 3 ≤ m.primeFactorsList.length := by
      have := mt (partner_iff_length hm).mpr hp
      omega
    rw [ite_eq_right hp, ite_eq_right hp, ite_eq_left hl]
    rcases le_total (w.F m) 0 with hf | hf
    · rw [max_eq_right hf, max_eq_left (neg_nonneg.mpr hf)]
      ring
    · rw [max_eq_left hf, max_eq_right (neg_nonpos.mpr hf)]
      ring

def energy (w : WaveData) (m y : ℕ) :=
  w.G m * (w.U y * w.V y) + w.G₂ m * w.U y ^ 2

def defect (w : WaveData) (m y : ℕ) := w.G m * (w.U y * (w.V y - w.U y))

def highCost (w : WaveData) (m y : ℕ) :=
  if 4 ≤ y.primeFactorsList.length then w.A m ^ 2 * w.V y ^ 2 else 0

def layer (w : WaveData) (i m y : ℕ) :=
  if y.primeFactorsList.length = i then w.energy m y else 0

def highSquare (w : WaveData) (m y : ℕ) :=
  if 4 ≤ y.primeFactorsList.length then
    (w.A m * w.h m * w.U y + 2 * (3/10) * (w.A m * w.V y)) ^ 2 * (5/6)
  else 0

theorem energy_split (w : WaveData) (m y : ℕ) :
    w.energy m y = (w.G m + w.G₂ m) * w.U y ^ 2 + w.defect m y := by
  unfold energy defect
  ring

theorem high_square (w : WaveData) (m y : ℕ) :
    w.highSquare m y = (if 4 ≤ y.primeFactorsList.length then w.energy m y else 0) +
      (3/10) * w.highCost m y := by
  unfold highSquare highCost energy G G₂
  split <;> ring

theorem high_nonneg (w : WaveData) (m y : ℕ) : 0 ≤ w.highSquare m y := by
  unfold highSquare
  split
  · positivity
  · exact le_rfl

end WaveData
namespace LocalBounds

variable {N : ℕ} {w : WaveData}

theorem prime_layer (hw : LocalBounds N w) (m : ℕ) {y : ℕ} (hy : y ∈ center N) :
    w.layer 1 m y = (3/20) * w.excess m * primeWeight y := by
  unfold WaveData.layer primeWeight
  simp only [← prime_iff_length]
  split
  · next hp =>
      rw [WaveData.energy, hw.primeV y hy hp, hw.primeU y hy hp, ← w.calibrated m hw.s_ge]
      ring
  · ring

theorem small_layer_nonneg (hw : LocalBounds N w) {i : ℕ} (hi : i ≤ 3)
    (m : ℕ) {y : ℕ} (hy : y ∈ center N) : 0 ≤ w.layer i m y := by
  unfold WaveData.layer
  split
  · next he =>
      exact add_nonneg
        (mul_nonneg (w.G_nonneg m hw.s_ge) (hw.low y hy (he.le.trans hi)))
        (mul_nonneg (w.G₂_nonneg m) (sq_nonneg _))
  · exact le_rfl

theorem left_nonneg (hw : LocalBounds N w) {m : ℕ} (hm : m ∈ center N) :
    0 ≤ w.J m * primeWeight (N-m) := by
  apply mul_nonneg
  · unfold WaveData.J
    split
    · next hp => exact sub_nonneg.mpr (hw.left m hm hp)
    · exact le_max_right _ _
  · unfold primeWeight
    split <;> norm_num

theorem projection (hw : LocalBounds N w) (hN : 5 ≤ N)
    (m : ℕ) {y : ℕ} (hy : y ∈ center N) :
    (3/20) * w.excess m * primeWeight y + w.layer 2 m y + w.layer 3 m y +
      w.highSquare m y = w.energy m y + (3/10) * w.highCost m y := by
  rw [← hw.prime_layer m hy, w.high_square]
  have hpos := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil y).mpr
    (center_gt_one hN hy))
  unfold WaveData.layer
  by_cases h : 4 ≤ y.primeFactorsList.length
  · simp [h, show y.primeFactorsList.length ≠ 1 by omega,
      show y.primeFactorsList.length ≠ 2 by omega, show y.primeFactorsList.length ≠ 3 by omega]
  · have h' : y.primeFactorsList.length = 1 ∨ y.primeFactorsList.length = 2 ∨
        y.primeFactorsList.length = 3 := by omega
    rcases h' with e | e | e <;> norm_num [e]

theorem pointwise_energy (hw : LocalBounds N w) (hN : 5 ≤ N)
    (m : ℕ) {y : ℕ} (hy : y ∈ center N) :
    (3/20) * w.excess m * primeWeight y ≤
      (w.G m + w.G₂ m) * w.U y ^ 2 + w.defect m y + (3/10) * w.highCost m y := by
  rw [← w.energy_split, ← hw.projection hN m hy]
  exact le_trans (le_trans (le_add_of_nonneg_right
    (hw.small_layer_nonneg (i := 2) (by decide) m hy))
    (le_add_of_nonneg_right (hw.small_layer_nonneg (i := 3) (by decide) m hy)))
    (le_add_of_nonneg_right (w.high_nonneg m y))

theorem pointwise_returns (hw : LocalBounds N w) (hN : 5 ≤ N) {m : ℕ}
    (hm : m ∈ center N) :
    w.b * (3/20) * (partnerWeight m * primeWeight (N-m)) =
      (3/20) * (w.F m * primeWeight (N-m)) -
      (w.G m + w.G₂ m) * w.U (N-m) ^ 2 - w.defect m (N-m) -
      (3/10) * w.highCost m (N-m) + w.layer 2 m (N-m) + w.layer 3 m (N-m) +
      w.highSquare m (N-m) + (3/20) * (w.J m * primeWeight (N-m)) := by
  have he := hw.projection hN m (reflect_center hm)
  rw [w.energy_split] at he
  have hl := congrArg (fun x => x * primeWeight (N-m))
    (w.left_identity (center_gt_one hN hm))
  linarith only [he, hl]

end LocalBounds
end SpectralChen
end
end
