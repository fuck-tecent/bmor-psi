import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.OdBasis
/- Represent α^n in the integral power basis after multiplying by the nth
   power of the leading coefficient. No division is needed. -/
noncomputable section
namespace Od13

open Finset Primrec AP.Q

def tab (m : ℕ) (f : ℕ → ℤ) := (List.range m).map f

theorem tab_at {i m : ℕ} (hi : i < m) (f : ℕ → ℤ) : (tab m f).getD i 0 = f i := by
  unfold tab
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem pr_tab {X : Type} [Primcodable X] {m : X → ℕ} {f : X → ℕ → ℤ}
    (hm : Primrec m) (hf : Primrec₂ f) : Primrec fun x => tab (m x) (f x) :=
  list_map (list_range.comp hm) hf

theorem pr_sum {X : Type} [Primcodable X] {m : X → ℕ} {f : X → ℕ → ℤ}
    (hm : Primrec m) (hf : Primrec₂ f) : Primrec fun x => ∑ i ∈ range (m x), f x i := by
  have hs : Primrec₂ (fun x : X => fun p : ℕ × ℤ => p.2 + f x p.1) :=
    (pr_zadd.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂
  have ha : Primrec₂ (fun x : X => fun k : ℕ => ∑ i ∈ range k, f x i) := by
    refine (nat_rec (const (0 : ℤ)) hs).of_eq fun x n => ?_
    induction n with
    | zero => simp
    | succ n ih => simp only [ih, sum_range_succ]
  exact ha.comp Primrec.id hm

theorem pr_zpow : Primrec₂ fun z : ℤ => fun n : ℕ => z ^ n := by
  have hs : Primrec₂ (fun x : ℤ => fun p : ℕ × ℤ => p.2 * x) :=
    (pr_zmul.comp (snd.comp snd) fst).to₂
  refine (nat_rec (const (1 : ℤ)) hs).of_eq fun x n => ?_
  induction n with
  | zero => simp
  | succ n ih => simp only [ih, pow_succ]

def rotate (P w : List ℤ) (i : ℕ) : ℤ :=
  (if i = 0 then 0 else h P * w.getD (i-1) 0) - w.getD (k P-1) 0 * P.getD i 0

def powers (P : List ℤ) (n : ℕ) : List ℤ :=
  n.rec (motive := fun _ => List ℤ) [1] fun _ w => tab (k P) (rotate P w)

theorem pr_powers : Primrec₂ powers := by
  have ht : Primrec₂ fun t : List ℤ × (ℕ × List ℤ) => rotate t.1 t.2.2 := by
    have p : Primrec (fun t : (List ℤ × (ℕ × List ℤ)) × ℕ => t.1.1) := fst.comp fst
    have w : Primrec (fun t : (List ℤ × (ℕ × List ℤ)) × ℕ => t.1.2.2) := snd.comp (snd.comp fst)
    exact (pr_zsub.comp
      (Primrec.ite (Primrec.eq.comp snd (const 0)) (const 0)
        (pr_zmul.comp (pr_h.comp p) ((list_getD 0).comp w (nat_sub.comp snd (const 1)))))
      (pr_zmul.comp ((list_getD 0).comp w (nat_sub.comp (pr_k.comp p) (const 1)))
        ((list_getD 0).comp p snd))).to₂
  exact nat_rec (const [1]) (g := fun P s => tab (k P) (rotate P s.2))
    (pr_tab (pr_k.comp fst) ht).to₂

noncomputable def reprZ (α : ℂ) (m : ℕ) (f : ℕ → ℤ) :=
  ∑ i ∈ range m, (f i : ℂ) * α^i

theorem tab_eval (α : ℂ) (m : ℕ) (f : ℕ → ℤ) :
    reprZ α m (fun i => (tab m f).getD i 0) = reprZ α m f := by
  apply sum_congr rfl
  intro i hi
  simp only [tab_at (mem_range.mp hi)]

theorem rotate_eval {P : List ℤ} {α : ℂ} (hk : 0 < k P) (hz : val α P = 0)
    (w : List ℤ) :
    reprZ α (k P) (rotate P w) =
      (h P : ℂ) * α * reprZ α (k P) (fun i => w.getD i 0) := by
  have hs := shift hz
  obtain ⟨d,he⟩ : ∃ d, k P = d+1 := ⟨k P - 1, by omega⟩
  unfold reprZ rotate
  simp only [Int.cast_sub, Int.cast_mul, sub_mul, sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum]
  rw [(neg_eq_iff_eq_neg.mpr hs).symm]
  rw [he, Nat.add_sub_cancel]
  rw [sum_range_succ', sum_range_succ _ d]
  simp only [ite_true, Int.cast_zero, zero_mul, add_zero, Nat.succ_ne_zero, ite_false,
    Nat.add_sub_cancel, Int.cast_mul, pow_succ]
  have hsum : (∑ i ∈ range d, (h P : ℂ) * (w.getD i 0 : ℂ) * (α^i * α)) =
      (h P : ℂ) * α * ∑ i ∈ range d, (w.getD i 0 : ℂ) * α^i := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

theorem powers_eval {P : List ℤ} {α : ℂ} (hk : 0 < k P) (hz : val α P = 0)
    (n : ℕ) :
    reprZ α (k P) (fun i => (powers P n).getD i 0) = (h P : ℂ)^n * α^n := by
  induction n with
  | zero =>
    simp only [reprZ, pow_zero, mul_one]
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hk)]
    · simp [powers, List.getD]
    · intro i _ hi
      cases i with
      | zero => contradiction
      | succ i => simp [powers, List.getD]
  | succ n ih =>
    change reprZ α (k P) (fun i => (tab (k P) (rotate P (powers P n))).getD i 0) = _
    rw [tab_eval, rotate_eval hk hz, ih, pow_succ, pow_succ]
    ring

end Od13
end
