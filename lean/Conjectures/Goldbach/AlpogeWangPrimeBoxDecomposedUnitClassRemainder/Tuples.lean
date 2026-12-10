import Mathlib

open Finset
open scoped Classical
noncomputable section
namespace BoxClasses

def ordered (k : ℕ) (t : ℝ) :=
  {x : Fin k → ℝ | Monotone x ∧ (∀ i, t ≤ x i) ∧ (∑ i, x i)=1}

def same (k : ℕ) (W : Finset (Finset (Fin k) × ℚ)) (x y : Fin k → ℝ) :=
  ∀ wall ∈ W,
    (((∑ i ∈ wall.1, x i) < (wall.2 : ℝ)) ↔ ((∑ i ∈ wall.1, y i) < (wall.2 : ℝ))) ∧
    (((∑ i ∈ wall.1, x i) = (wall.2 : ℝ)) ↔ ((∑ i ∈ wall.1, y i) = (wall.2 : ℝ)))

def box (k : ℕ) (P : Finset ℕ) := Fintype.piFinset (fun _ : Fin k => P)

def primes (X Z : ℕ) := (Icc Z X).filter Nat.Prime

def value (k X Z : ℕ) (score : (Fin k → ℝ) → ℝ) (n : ℕ) :=
  Real.log (X : ℝ) * ∑ p ∈ (box k (primes X Z)).filter
    (fun p => StrictMono p ∧ (∏ i, p i)=n),
      score (fun i => Real.log (p i : ℝ)/Real.log (n : ℝ))

def append {k : ℕ} (p : Fin k → ℕ) (a : ℕ) := Fin.snoc (α := fun _ => ℕ) p a
def mult {k : ℕ} (p : Fin k → ℕ) := ∏ i, p i
def coord {k : ℕ} (p : Fin k → ℕ) (a : ℕ) (i : Fin (k+1)) :=
  Real.log (append p a i : ℝ) / Real.log ((mult p * a : ℕ) : ℝ)

variable {k : ℕ}

lemma prod_append (p : Fin k → ℕ) (a : ℕ) : ∏ i, append p a i = mult p * a := by
  rw [Fin.prod_univ_castSucc]
  simp only [append, Fin.snoc_castSucc, Fin.snoc_last, mult]

lemma mono_append {p : Fin k → ℕ} {a b : ℕ} (h : StrictMono (append p a)) (hab : a ≤ b) :
    StrictMono (append p b) := by
  intro i j hij
  have h' := h hij
  induction i using Fin.lastCases with
  | last => exact (not_lt_of_ge (Fin.le_last j) hij).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [append, Fin.snoc_castSucc, Fin.snoc_last] at h' ⊢
      exact h'.trans_le hab
    | cast j => simpa only [append, Fin.snoc_castSucc] using h'

lemma mem_box_append {p : Fin k → ℕ} {P : Finset ℕ} {a : ℕ} :
    append p a ∈ box (k+1) P ↔ p ∈ box k P ∧ a ∈ P := by
  simp only [box, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i => by simpa [append] using h i.castSucc, by simpa [append] using h (Fin.last k)⟩
  · rintro ⟨hp, ha⟩ i
    induction i using Fin.lastCases with
    | last => simpa [append] using ha
    | cast j => simpa [append] using hp j

lemma sum_box (P : Finset ℕ) (f : (Fin (k+1) → ℕ) → ℂ) :
    ∑ p ∈ box (k+1) P, f p = ∑ p ∈ box k P, ∑ b ∈ P, f (append p b) := by
  let e := (Equiv.prodComm (Fin k → ℕ) ℕ).trans (Fin.snocEquiv (n := k) (fun _ => ℕ))
  rw [← Finset.sum_product' (box k P) P (fun p b => f (append p b))]
  symm
  exact Finset.sum_equiv e (fun v => by
    change v ∈ box k P ×ˢ P ↔ append v.1 v.2 ∈ _
    rw [mem_product, mem_box_append]) (fun v _ => rfl)

lemma mult_pos {p : Fin k → ℕ} {X Z : ℕ} (hp : p ∈ box k (primes X Z)) : 0 < mult p := by
  apply Finset.prod_pos
  intro i _
  exact (mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2.pos

lemma in_order {p : Fin k → ℕ} {a X Z : ℕ} {t : ℝ}
    (hp : p ∈ box k (primes X Z)) (ha : a ∈ primes X Z)
    (hx : 1 < (X:ℝ)) (ht : 0 < t) (hz : (X:ℝ)^t ≤ Z)
    (hs : StrictMono (append p a)) (hm : mult p*a ≤ X) :
    coord p a ∈ ordered (k+1) t := by
  have hmem := Fintype.mem_piFinset.mp (mem_box_append.mpr ⟨hp,ha⟩)
  have hb (i : Fin (k+1)) := mem_filter.mp (hmem i)
  have hi (i : Fin (k+1)) : 0 < (append p a i:ℝ) := by exact_mod_cast (hb i).2.pos
  have hpa : 1 < ((mult p*a:ℕ):ℝ) := by
    have hm' := mult_pos hp
    have h2 := (mem_filter.mp ha).2.two_le
    exact_mod_cast (show 1 < mult p * a by nlinarith)
  have hlog := Real.log_pos hpa
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact div_le_div_of_nonneg_right (Real.log_le_log (hi i)
      (by exact_mod_cast hs.monotone hij)) hlog.le
  · intro i
    apply (le_div_iff₀ hlog).mpr
    have hw : (X:ℝ)^t ≤ append p a i :=
      hz.trans (by exact_mod_cast (mem_Icc.mp (hb i).1).1)
    have hw' := Real.log_le_log (Real.rpow_pos_of_pos (by linarith : 0 < (X:ℝ)) t) hw
    rw [Real.log_rpow (by linarith : 0 < (X:ℝ))] at hw'
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by exact_mod_cast hm)) ht.le).trans hw'
  · unfold coord
    rw [← Finset.sum_div, ← Real.log_prod (fun i _ => (hi i).ne'), ← Nat.cast_prod,
      prod_append, div_self hlog.ne']

end BoxClasses
end
