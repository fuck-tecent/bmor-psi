import Mathlib
import Conjectures.Goldbach.Ff17HankelPivot
import Conjectures.Goldbach.Ff17ReciprocalDigits
import Conjectures.Goldbach.Ff17HankelMean.FmSplit
import Conjectures.Goldbach.Ff17HankelMean.FmTail
import Conjectures.Goldbach.Ff17HankelMean.FmRec

/- OurGoldbachProofs, manuscript 17, sections 16 and 17, revision 66d7489e.
The first nonzero digit determines a pivot. After inversion the last digits
are uniform. Summing over both leading values gives a two-step recurrence. -/

namespace Fm

def Pivot : Prop := by
  classical
  exact
    ∀ (K : Type) [Field K] (n k : ℕ), 1 ≤ k → k ≤ n →
    ∀ S D : ℕ → K,
    (∀ m : ℕ, m < 2*n →
      (∑ i ∈ Finset.range (m+1), D i * S (m-i)) = if m+1 = k then 1 else 0) →
    let B := fun (l : ℕ) (Y : ℕ → K) =>
      Matrix.det (Matrix.of (fun i j : Fin l => Y (i.val+j.val)))
    D 0 ^ (2*n) * B n S =
      (-1 : K) ^ (k.choose 2) * D 0 ^ k * B (n-k) (fun r => -D (k+1+r))

def Recip : Prop := by
  classical
  exact
    ∀ (K : Type) [Field K] (m : ℕ) (a : K), a ≠ 0 →
    let X := Fin m → K
    let seq := fun (b : K) (u : X) (i : ℕ) =>
      if i = 0 then b else if h : i-1 < m then u ⟨i-1,h⟩ else 0
    ∃ e : X ≃ X, ∀ u : X, ∀ r : ℕ, r ≤ m →
      (∑ i ∈ Finset.range (r+1), seq a u i * seq a⁻¹ (e u) (r-i)) =
        if r = 0 then 1 else 0

abbrev V (n : ℕ) := Fin (2*n) → ZMod 3

noncomputable def det (n : ℕ) (Y : V n) : ZMod 3 :=
  Matrix.det (Matrix.of (fun i j : Fin n => Y ⟨i.val+j.val, by omega⟩))

noncomputable def val (n : ℕ) (Y : V n) : ℚ :=
  (legendreSym 3 (det n Y).val : ℚ)

noncomputable def C (n : ℕ) : ℚ := ∑ Y, val n Y

def digit {m : ℕ} (a : ZMod 3) (u : Fin m → ZMod 3) (i : ℕ) :=
  if i = 0 then a else if h : i-1 < m then u ⟨i-1,h⟩ else 0

def shift {m : ℕ} (k : ℕ) (a : ZMod 3) (u : Fin m → ZMod 3) (i : ℕ) :=
  if i+1 < k then 0 else digit a u (i+1-k)

theorem conv (n k : ℕ) (hk : 1 ≤ k) (a : ZMod 3)
    (u : Fin (2*n-k) → ZMod 3) (D : ℕ → ZMod 3)
    (h : ∀ r, r ≤ 2*n-k →
      (∑ i ∈ Finset.range (r+1), digit a u i * D (r-i)) = if r = 0 then 1 else 0)
    (m : ℕ) (hm : m < 2*n) :
    (∑ i ∈ Finset.range (m+1), D i * shift k a u (m-i)) = if m+1 = k then 1 else 0 := by
  by_cases lt : m+1 < k
  · rw [ite_eq_right (by omega : m+1 ≠ k)]
    apply Finset.sum_eq_zero
    intro i _
    simp [shift,show m-i+1 < k by omega]
  let r := m+1-k
  have hr : r ≤ 2*n-k := by unfold r; omega
  have hrm : r ≤ m := by unfold r; omega
  have eq : (m+1 = k) = (r = 0) := by unfold r; apply propext; omega
  simp only [eq]
  rw [← h r hr, ← Finset.sum_range_reflect (fun i => digit a u i * D (r-i))]
  calc
    _ = ∑ i ∈ Finset.range (r+1), D i * shift k a u (m-i) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro i hi hi'
      simp only [Finset.mem_range] at hi hi'
      simp [shift, show m-i+1 < k by unfold r at hi'; omega]
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [show r+1-1 = r by omega, Nat.sub_sub_self hi', mul_comm]
      unfold shift
      rw [ite_eq_right (by unfold r at hi'; omega : ¬m-i+1 < k), show m-i+1-k = r-i by unfold r; omega]

theorem first (n k : ℕ) (_hk : 1 ≤ k) (a : ZMod 3)
    (u : Fin (2*n-k) → ZMod 3) (i : Fin (2*n)) :
    put n k a u i = shift k a u i.val := by
  unfold put shift digit
  by_cases h : i.val+1 < k
  · simp [h]
  by_cases he : i.val+1 = k
  · simp [he]
  simp [h,he,show i.val+1-k ≠ 0 by omega,show i.val+1-k-1 = i.val-k by omega]

theorem form (hp : Pivot) (hc : Recip) (n k : ℕ) (hk : 1 ≤ k) (hle : k ≤ n)
    (a : ZMod 3) (ha : a ≠ 0) :
    ∃ e : (Fin (2*n-k) → ZMod 3) ≃ (Fin (2*n-k) → ZMod 3),
      ∀ u, det n (put n k a u) =
        (-1 : ZMod 3)^(k.choose 2) * a^k * det (n-k) (tail n k (e u)) := by
  obtain ⟨e,he⟩ := hc (ZMod 3) (2*n-k) a ha
  refine ⟨e,fun u => ?_⟩
  let D := digit a⁻¹ (e u)
  have h2 : a^2 = 1 := (show ∀ x : ZMod 3, x ≠ 0 → x^2 = 1 by decide) a ha
  have hD : D 0 = a := by
    change a⁻¹ = a
    exact inv_eq_of_mul_eq_one_right (by rw [← sq, h2])
  have hconv := conv n k hk a u D (he u)
  have ht : ∀ i : Fin (2*(n-k)), tail n k (e u) i = -D (k+1+i.val) := by
    intro i
    simp [tail,D,digit,show k+1+i.val-1 = k+i.val by omega,
      show k+i.val < 2*n-k by omega]
  have hh := hp (ZMod 3) n k hk hle (shift k a u) D hconv
  dsimp only at hh
  rw [hD,pow_mul,h2,one_pow,one_mul] at hh
  unfold det
  simp only [first n k hk,ht]
  exact hh

end Fm

namespace Fm

theorem part (hp : Pivot) (hc : Recip) (n k : ℕ) (hk : 1 ≤ k) (hle : k ≤ n)
    (a : ZMod 3) (ha : a ≠ 0) :
    (∑ u, val n (put n k a u)) =
    (-1 : ℚ)^(k.choose 2) * (legendreSym 3 a.val : ℚ)^k * (3^k * C (n-k)) := by
  obtain ⟨e,he⟩ := form hp hc n k hk hle a ha
  unfold C
  rw [← tailSum n k hle (val (n-k)), ← Equiv.sum_comp e (fun v => val (n-k) (tail n k v)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro u _
  unfold val
  rw [he]
  exact char k a _

theorem init : C 0 = 1 := by
  unfold C
  let _ : Unique (V 0) := ⟨⟨fun _ => 0⟩,fun _ => funext fun i => Fin.elim0 i⟩
  rw [Fintype.sum_unique]
  unfold val det
  rw [Matrix.det_isEmpty,ZMod.val_one,Nat.cast_one,legendreSym.at_one,Int.cast_one]

theorem recEq (hp : Pivot) (hc : Recip) (n : ℕ) (hn : 1 ≤ n) :
    C n = ∑ k ∈ Finset.range n, (-1 : ℚ)^((k+1).choose 2) *
      (1 + (-1 : ℚ)^(k+1)) * 3^(k+1) * C (n-(k+1)) := by
  have hz : ∀ u : V n, (∀ i : Fin (2*n), i.val < n → u i = 0) → val n u = 0 := by
    intro u hu
    have he : det n u = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero (⟨0,hn⟩ : Fin n)
      intro j
      exact hu _ (by dsimp; omega)
    simp [val, he, legendreSym.at_zero]
  unfold C
  rw [splitSum n (val n) hz]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' : i+1 ≤ n := Finset.mem_range.mp hi
  rw [part hp hc n (i+1) (by omega) hi' 1 one_ne_zero,
      part hp hc n (i+1) (by omega) hi' (-1) (by decide)]
  have hneg : legendreSym 3 ((-1:ZMod 3).val) = -1 := by
    have h : legendreSym 3 (-1) = -1 := by rw [legendreSym.at_neg_one (by decide)]; rfl
    simpa only [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_neg,
      Int.cast_one] using h
  rw [hneg,ZMod.val_one, Nat.cast_one,legendreSym.at_one,Int.cast_one,
    Int.cast_neg,Int.cast_one,one_pow]
  unfold C
  ring

end Fm



theorem Conjectures.Goldbach.Ff17HankelMean : (by
  classical
  exact
    ∀ l : ℕ, 1 ≤ l →
    let B := fun Y : Fin (2*l) → ZMod 3 =>
      Matrix.det (Matrix.of (fun i j : Fin l => Y ⟨i.val+j.val, by omega⟩))
    (∑ Y : Fin (2*l) → ZMod 3, (legendreSym 3 (B Y).val : ℚ)) / (3 : ℚ)^(2*l) =
      if Even l then (-1 : ℚ)^(l/2) * (2/3) / (3 : ℚ)^(l/2) else 0) := by
  intro l hl
  exact Fm.solve Fm.C Fm.init
    (Fm.recEq Conjectures.Goldbach.Ff17HankelPivot Conjectures.Goldbach.Ff17ReciprocalDigits) l hl
