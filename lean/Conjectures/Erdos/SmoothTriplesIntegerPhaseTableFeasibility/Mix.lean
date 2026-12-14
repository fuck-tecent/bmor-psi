import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Parts
import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Key
import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Potential
import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Data
namespace Phase

def J : Finset ℕ := {1, 2, 3, 4, 6}
def D : Finset ℕ := {2, 3}

def sumJ (a : ℕ → Row) := block [1,2,3,4,6] a
def sumD (a : ℕ → Row) := block [2,3] a
lemma sumJ_ok (a : ℕ → Row) (f : ℕ → ℕ → ℤ)
    (h : ∀ i ∈ J, Sound (a i) (f i)) :
    Sound (sumJ a) (fun t => ∑ i ∈ J, f i t) := by
  rw [show J = [1,2,3,4,6].toFinset by decide] at h ⊢
  exact block_ok _ (by decide) _ _ h
lemma sumD_ok (a : ℕ → Row) (f : ℕ → ℕ → ℤ)
    (h : ∀ i ∈ D, Sound (a i) (f i)) :
    Sound (sumD a) (fun t => ∑ i ∈ D, f i t) := by
  rw [show D = [2,3].toFinset by decide] at h ⊢
  exact block_ok _ (by decide) _ _ h

def zrow (a d b r : ℕ) : Row :=
  if a*d ∈ J then
    plus (if a≤b ∧ r % d=0 then tab d d (T a d (r/d)) else nil)
      (if a*d ≤ b then tab d 1 (fun k => -T a d (r % (12/d)) k) else nil)
  else nil
def zval (a d b r t : ℕ) : ℤ :=
  if a*d ∈ J then
    (if a≤b ∧ r % d=0 then T a d (r/d) (key t d d) else 0) -
    (if a*d ≤ b then T a d (r % (12/d)) (key t d 1) else 0)
  else 0

lemma zrow_ok (a d b r : ℕ) (hd : d=2 ∨ d=3) : Sound (zrow a d b r) (zval a d b r) := by
  unfold zrow zval
  by_cases ad : a*d ∈ J
  · simp only [ad, ite_true, sub_eq_add_neg]
    apply plus_ok
    · by_cases ar : a≤b ∧ r % d=0
      · simp only [ar, and_self, ite_true]; exact tab_ok hd (Or.inr rfl) _
      · simp only [ar, ite_false]; exact nil_ok
    · by_cases ab : a*d ≤ b
      · simp only [ab, ite_true]; exact tab_ok hd (Or.inl rfl) _
      · simp only [ab, ite_false,neg_zero]; exact nil_ok
  · simp only [ad, ite_false]; exact nil_ok

def flowRow (a d b r : ℕ) : Row :=
  plus (zrow a d b r)
    (plus (if a≤b ∧ r % d=0 then triple d (U a d * (↑(a*d:ℕ):ℤ)) else nil)
      (triple 1 (-U a d)))

def flowVal (a d b r t : ℕ) : ℤ :=
  zval a d b r t + U a d * ((if a ≤ b ∧ r % d = 0 then
    ((a * d : ℕ) : ℤ) * tri t d else 0) - tri t 1)

lemma flow_ok (a d b r : ℕ) (hd : d ∈ D) : Sound (flowRow a d b r) (flowVal a d b r) := by
  have hd' : d=2 ∨ d=3 := by simpa [D] using hd
  unfold flowVal flowRow
  apply plus_ok (zrow_ok a d b r hd')
  by_cases hr : a≤b ∧ r % d=0
  · simp only [hr, and_self, ite_true]
    apply sound_congr (plus_ok (triple_ok (by omega : d ≤ 3) _) (triple_ok (by decide : 1 ≤ 3) _))
    intro t _
    ring
  · simp only [hr, ite_false]
    apply sound_congr (plus_ok nil_ok (triple_ok (by decide : 1 ≤ 3) _))
    intro t _
    ring

def row (b r : ℕ) : Row :=
  plus (plus (plus
    (sumJ (fun a => if a≤b then ca (C a r) (A a r) else nil))
    (sumJ (fun a => sumD (fun d => flowRow a d b r))))
    (triple 1 (-10000000000))) (potential (v b ((r+1) % 12)) (v b r))

def value (b r t : ℕ) : ℤ :=
  (∑ a ∈ J, if a≤b then C a r + ∑ i ∈ Finset.range 11, A a r i * w t 0 * w t i else 0) +
  (∑ a ∈ J, ∑ d ∈ D, flowVal a d b r t) - 10000000000 * tri t 1 +
  V (v b ((r+1) % 12)) (t % 1024) - V (v b r) (t/2)

lemma row_ok (b r : ℕ) : Sound (row b r) (value b r) := by
  have h := sumJ_ok (fun a => if a≤b then ca (C a r) (A a r) else nil)
    (fun a t => if a≤b then C a r + ∑ i ∈ Finset.range 11, A a r i * w t 0 * w t i else 0)
    (by
      intro a _
      by_cases ab : a≤b
      · simp only [ab,ite_true]; exact ca_ok _ _
      · simp only [ab,ite_false]; exact nil_ok)
  have g := sumJ_ok (fun a => sumD (fun d => flowRow a d b r))
    (fun a t => ∑ d ∈ D, flowVal a d b r t)
    (fun a _ => sumD_ok _ (fun d => flowVal a d b r) (fun d hd => flow_ok a d b r hd))
  refine sound_congr (plus_ok (plus_ok (plus_ok h g)
    (triple_ok (by decide : 1 ≤ 3) (-10000000000))) (potential_ok _ _)) ?_
  intro t _
  unfold value
  ring

lemma table {b r : ℕ} (h : verify (row b r) = true) :
    (∀ t < 1024, |V (v b r) t| ≤ 100000000000) ∧ ∀ t < 2048, 0 ≤ value b r t := by
  refine ⟨?_,fun t ht => verify_ok (row_ok b r) h ht⟩
  intro t ht
  simp only [verify, row, plus, Bool.and_eq_true] at h
  exact potential_bound h.1.1.2 ht
end Phase
