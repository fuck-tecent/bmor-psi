import Conjectures.Goldbach.Ogp13DominantTail.OgMatrix

/-! Based on CobaltSkolem.merge from Conjectures.Erdos.SkolemMergedTail.
We use the factorial period of AP, and retain the source of each frequency
in the roots of the rational characteristic polynomial. -/

namespace OG

open Polynomial Finset CobaltSkolem

private theorem separate_pow {K : ℕ} {p : ℚ[X]} (hp : p.natDegree = K)
    {x y : ℂ} (hx : x ∈ rootsC p) (hy : y ∈ rootsC p) (hy0 : y ≠ 0)
    {n : ℕ} (hn : 0 < n) (h : (x ^ AP.period K)^n = (y ^ AP.period K)^n) :
    x ^ AP.period K = y ^ AP.period K := by
  have hd : CobaltSkolem.period K ∣ AP.period K := by
    apply Finset.lcm_dvd
    intro j hj
    exact Nat.dvd_factorial (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  obtain ⟨m, hm⟩ := hd
  have hm0 : 0 < m := by
    have hpos : 0 < AP.period K := Nat.factorial_pos _
    rw [hm] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  rw [hm, pow_mul, pow_mul] at h ⊢
  have hs := CobaltSkolem.separate hp hx hy hy0 (Nat.mul_pos hm0 hn)
    (by rw [pow_mul, pow_mul]; exact h)
  rw [hs]

private theorem matrix_canon {K : ℕ} {u : ℕ → ℝ} (M : Matrix (Fin K) (Fin K) ℚ)
    (w : V K) (i : Fin K) (hu : ∀ n : ℕ, (op M ^ n) w i = (u n : ℂ)) (r : ℕ) :
    ∃ (s : ℕ) (z : Fin s → ℂ) (Q : Fin s → Polynomial ℂ), Canon u K r z Q := by
  classical
  obtain ⟨P, hP, hraw⟩ := raw M w i r (AP.period K)
  have hdeg : M.charpoly.natDegree = K := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let S := (rootsC M.charpoly).erase 0
  let f := fun x : ℂ => x ^ AP.period K
  let R := fun z : ℂ => ∑ x ∈ S with f x = z, P x
  let B := (S.image f).filter (fun z => R z ≠ 0)
  let e := B.equivFin.symm
  have src (j : Fin B.card) : ∃ x ∈ S, f x = (e j).val :=
    mem_image.mp (mem_filter.mp (e j).property).1
  refine ⟨B.card, fun j => (e j).val, fun j => R (e j).val, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (card_filter_le ..).trans (card_image_le.trans
      ((card_le_card (erase_subset _ _)).trans ((cardC M.charpoly).trans_eq hdeg)))
  · intro j
    obtain ⟨x, hx, he⟩ := src j
    dsimp only
    rw [← he]
    exact pow_ne_zero _ (mem_erase.mp hx).1
  · intro j l hjl n hn he
    obtain ⟨x, hx, hxe⟩ := src j
    obtain ⟨y, hy, hye⟩ := src l
    dsimp only at he
    rw [← hxe, ← hye] at he
    apply hjl
    apply e.injective
    apply Subtype.ext
    rw [← hxe, ← hye]
    exact separate_pow hdeg (mem_erase.mp hx).2 (mem_erase.mp hy).2 (mem_erase.mp hy).1 hn he
  · intro j
    obtain ⟨x, hx, he⟩ := src j
    have ha : IsAlgebraic ℚ x := ⟨M.charpoly,
      mem_aroots.mp (Multiset.mem_toFinset.mp (mem_erase.mp hx).2)⟩
    dsimp only
    rw [← he]
    exact ha.pow _
  · intro j
    have hk : 0 < K := Nat.zero_lt_of_lt i.isLt
    exact ⟨(mem_filter.mp (e j).property).2,
      (natDegree_sum_le_of_forall_le _ P (fun x _ => hP x)).trans_lt (by omega)⟩
  · intro n
    let G := fun z : ℂ => (R z).eval (n : ℂ) * z ^ n
    rw [seq, ← hu, hraw]
    symm
    calc
      expSum _ _ n = ∑ z ∈ B, G z :=
        (Equiv.sum_comp e (fun z : B => G z)).trans (sum_coe_sort B G)
      _ = ∑ z ∈ S.image f, G z := by
        refine sum_subset (filter_subset _ _) fun z hz hz' => ?_
        have h : R z = 0 := by simpa [B, hz] using hz'
        simp [G, h]
      _ = ∑ x ∈ S, (P x).eval (n : ℂ) * (f x) ^ n := by
        apply sum_image'
        intro x _
        unfold G R
        rw [eval_finsetSum, sum_mul]
        exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]

theorem canonical {P : List ℤ} {α : ℝ} {d : ℕ} {c v : Data} {u : ℕ → ℝ}
    (hp : Irreducible (poly P)) (ha : val α P = 0)
    (hd : 0 < d) (hk : 0 < c.length) (hu : Rec α d c v u) (r : ℕ) :
    ∃ (s : ℕ) (z : Fin s → ℂ) (Q : Fin s → Polynomial ℂ), Canon u (width P c) r z Q := by
  obtain ⟨M, w, i, hm⟩ := matrix_rep hp ha hd hk hu
  exact matrix_canon M w i hm r

end OG
