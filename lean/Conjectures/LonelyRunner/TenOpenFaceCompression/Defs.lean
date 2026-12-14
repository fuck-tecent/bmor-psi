import Mathlib
namespace TFace
open scoped Classical
noncomputable section
def seek : ℕ → (ℕ → ℤ) → ℕ → Prop := fun n f z =>
      ∃ (m : ℕ) (lo hi : ℕ → ℕ),
        lo 0 = 0 ∧ hi 0 = n ∧ 2 ^ m < 2 * n ∧
        (∀ i ≤ m, lo i < hi i ∧ 0 < ∑ x ∈ Finset.Ico (lo i) (hi i), f x) ∧
        (∀ i < m,
          let mid := (lo i + hi i) / 2
          (lo (i + 1) = lo i ∧ hi (i + 1) = mid) ∨
          (lo (i + 1) = mid ∧ hi (i + 1) = hi i)) ∧
        lo m = z ∧ hi m = z + 1
def bad : ℕ → ℚ → ℤ := fun r y =>
      ⌊(r : ℚ) * (y + 1 / 20)⌋ + ⌊(r : ℚ) * (1 / 20 - y)⌋ + 1
abbrev Run := ℕ → (Fin 10 → ℕ) → (Fin 10 → ℚ) → Finset (Fin 10) → Option ℕ × ℕ
def cap (r : ℕ) := if r = 10 then 12100 else 10 * r / (10 - r)
def lim (r : ℕ) := if r = 10 then 7213536000000 else
          ∏ i ∈ Finset.range r, (10 * (i + 1)) / (9 - i)
def d (h : ℕ) (a : Fin 10 → ℕ) (i : Fin 10) := h / Nat.gcd h (a i)
def x (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (i : Fin 10) (k : ℕ) := φ i + (k : ℚ) * (a i : ℚ) / (h : ℚ)
def good (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (i : Fin 10) (k : ℕ) := (1 : ℚ) / 20 < Int.fract (x h a φ i k) ∧ Int.fract (x h a φ i k) < (19 : ℚ) / 20
def ok (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (S : Finset (Fin 10)) (k : ℕ) := ∀ i ∈ S, good h a φ i k
def score (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (S : Finset (Fin 10)) (k : ℕ) : ℤ := 1 - ∑ i ∈ S, bad 1 (x h a φ i k)
def Spec (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (S : Finset (Fin 10)) (out : Option ℕ) (count : ℕ) : Prop :=
  ((out = none) ↔ ¬ ∃ k < h, ok h a φ S k) ∧
  (∀ k, out = some k → k < h ∧ ok h a φ S k) ∧ count ≤ lim S.card
def Small (f : Run) (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (S : Finset (Fin 10)) (out : Option ℕ) (count : ℕ) : Prop :=
  ∃ i ∈ S, d h a i ≤ cap S.card ∧
             let shift : ℕ → Fin 10 → ℚ := fun z j => x h a φ j z
             let child : ℕ → Option ℕ := fun z =>
               if good h a φ i z then (f (h / d h a i) a (shift z) (S.erase i)).1 else none
             ((out = none) ↔ ∀ z < d h a i, child z = none) ∧
             (∀ k, out = some k → ∃ z < d h a i, ∃ t,
               child z = some t ∧ k = z + d h a i * t) ∧
             count = ∑ z ∈ Finset.range (d h a i),
               if good h a φ i z then (f (h / d h a i) a (shift z) (S.erase i)).2 else 1
def Gap (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (S : Finset (Fin 10)) (out : Option ℕ) : Prop :=
  (∃ i ∈ S,
             let D := d h a i
             let E := h / D
             ∃ w < D, (w * (a i / E)) % D = 1 % D ∧
               let gap : ℕ → ℤ := fun z =>
                 if good h a φ i (w * z) then (E : ℤ) - ∑ j ∈ S.erase i,
                   let p := E / Nat.gcd E (a j)
                   ((E / p : ℕ) : ℤ) * bad p (x h a φ j (w * z))
                 else 0
               ∃ z l : ℕ, seek D gap z ∧
                 seek E (fun t => score h a φ S (w * z + D * t)) l ∧
                 out = some ((w * z + D * l) % h))
def Common (h : ℕ) (a : Fin 10 → ℕ) (S : Finset (Fin 10)) : Prop :=
  ∃ (R : Fin 10 → ℤ) (q u w : ℕ),
              0 < q ∧ q ∣ h ∧ u < q ∧ w < q ∧ (u * w) % q = 1 % q ∧
              (∀ i ∈ S, 0 < (R i).natAbs ∧ (R i).natAbs ≤ 60 ∧
                Int.fract (60 * (a i : ℚ) / (h : ℚ)) =
                Int.fract ((R i : ℚ) * (u : ℚ) / (q : ℚ)))
def Dense (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (S : Finset (Fin 10)) (out : Option ℕ) : Prop :=
  ∃ (R : Fin 10 → ℤ) (q u w : ℕ),
              0 < q ∧ q ∣ h ∧ u < q ∧ w < q ∧ (u * w) % q = 1 % q ∧
              (∀ i ∈ S, 0 < (R i).natAbs ∧ (R i).natAbs ≤ 60 ∧
                Int.fract (60 * (a i : ℚ) / (h : ℚ)) =
                Int.fract ((R i : ℚ) * (u : ℚ) / (q : ℚ))) ∧
              let cand : ℕ → Finset ℕ := fun z =>
                insert 0 ((S.biUnion (fun i =>
                  let m := (R i).natAbs
                  let y := Int.fract ((if R i < 0 then -x h a φ i z else x h a φ i z) + 1 / 20)
                  (Finset.range (m + 1)).image (fun n =>
                    (⌊(q : ℚ) * ((n : ℚ) + 1 / 10 - y) / (m : ℚ)⌋ + 1).toNat)
                  )).filter (fun t => t < q))
              let C := (Finset.range (Nat.gcd 60 h)).biUnion (fun z =>
                (cand z).image (fun t => (z + 60 * (w * t)) % h))
              (∀ z, (cand z).card ≤ 611) ∧ C.card ≤ 60 * 611 ∧
              ((out = none) ↔ ∀ k ∈ C, ¬ ok h a φ S k) ∧
              (∀ k, out = some k → k ∈ C)
end
end TFace
