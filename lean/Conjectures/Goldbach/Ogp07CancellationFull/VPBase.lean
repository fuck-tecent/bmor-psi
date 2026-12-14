import Conjectures.Goldbach.Ogp07CancellationFull.VPPET

/- Adapted from meredith2328, 599c62b32, PeluseBase.lean.
   A common multiple replaces the common leading coefficient. -/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.Ogp07.Peluse.Varied
/-! ## Section 1: `Polynomial ℤ → ZPoly d 0` Embedding & `DescendsFrom` -/

/-- Embed a `Polynomial ℤ` (ignoring its constant term) into `ZPoly d 0`. -/
def polyToZPoly (d : ℕ) (p : Polynomial ℤ) : ZPoly d 0 :=
  fun i _ => p.coeff (i.val + 1)

lemma evalZ_polyToZPoly {d : ℕ} {p : Polynomial ℤ} (hp0 : p.eval 0 = 0) (hdeg : p.natDegree ≤ d)
    (z : ℤ) : evalZ (polyToZPoly d p) z Fin.elim0 = p.eval z := by
  unfold evalZ polyToZPoly evalMPoly
  have huniv : (Finset.univ : Finset (Fin 0 → Fin (d + 1))) = {Fin.elim0} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact funext fun i => Fin.elim0 i
  simp_rw [huniv, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ']
  have hc0 : p.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  rw [hc0, zero_mul, add_zero, Fin.sum_univ_eq_sum_range (fun k => p.coeff (k + 1) * z ^ (k + 1)) d]

lemma degZ_leadZ_polyToZPoly {d : ℕ} {p : Polynomial ℤ} (hdeg1 : 1 ≤ p.natDegree) (hdeg : p.natDegree ≤ d) :
    degZ (polyToZPoly d p) = p.natDegree ∧
    leadZ (polyToZPoly d p) = fun _ => p.leadingCoeff := by
  let k : Fin d := ⟨p.natDegree - 1, by omega⟩
  have hne_p : p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg1; omega
  have hlead_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne_p
  have hk_eq : polyToZPoly d p k = fun _ => p.leadingCoeff := by
    ext u
    dsimp only [polyToZPoly, k]
    have h1 : p.natDegree - 1 + 1 = p.natDegree := by omega
    rw [h1, Polynomial.coeff_natDegree]
  have hk_ne : polyToZPoly d p k ≠ 0 := by
    rw [hk_eq]
    intro h0
    exact hlead_ne (congrFun h0 Fin.elim0)
  have hgt : ∀ j : Fin d, k.val < j.val → polyToZPoly d p j = 0 := by
    intro j hj
    ext u
    dsimp only [polyToZPoly, Pi.zero_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp only [k] at hj; omega)
  have ⟨hd, hl⟩ := degZ_eq_of_coeff hk_ne hgt
  exact ⟨by dsimp only [k] at hd; omega, hl.trans hk_eq⟩

/-- Index map `Fin ℓ → Fin (ℓ + 1)` placing `Fin.last ℓ` at `0` and covering all nonzero slots. -/
def topFirst (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j : Fin ℓ) : Fin (ℓ + 1) :=
  (Equiv.swap (⟨0, hℓ⟩ : Fin ℓ) ⟨ℓ - 1, by omega⟩ j).succ

lemma topFirst_zero (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : topFirst ℓ hℓ ⟨0, hℓ⟩ = Fin.last ℓ := by
  unfold topFirst
  rw [Equiv.swap_apply_left]
  ext; simp [Fin.last]; omega

lemma topFirst_ne_zero (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j : Fin ℓ) : topFirst ℓ hℓ j ≠ 0 :=
  Fin.succ_ne_zero _

lemma topFirst_injective (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Function.Injective (topFirst ℓ hℓ) :=
  (Fin.succ_injective _).comp (Equiv.injective _)

lemma topFirst_lt_last (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {j : Fin ℓ} (hj : j ≠ ⟨0, hℓ⟩) :
    topFirst ℓ hℓ j < Fin.last ℓ := by
  have hne : topFirst ℓ hℓ j ≠ Fin.last ℓ := fun heq =>
    hj (topFirst_injective ℓ hℓ (heq.trans (topFirst_zero ℓ hℓ).symm))
  exact lt_of_le_of_ne (Fin.le_last _) hne

lemma prod_univ_topFirst {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (G : Fin (ℓ + 1) → ℂ) :
    ∏ i : Fin (ℓ + 1), G i = G 0 * ∏ j : Fin ℓ, G (topFirst ℓ hℓ j) := by
  rw [Fin.prod_univ_succ]
  congr 1
  exact (Equiv.prod_comp (Equiv.swap (⟨0, hℓ⟩ : Fin ℓ) ⟨ℓ - 1, by omega⟩) (fun j : Fin ℓ => G j.succ)).symm

lemma varied_descends {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (P : Fin (ℓ + 1) → Polynomial ℤ)
    (hP0 : P 0 = 0) (hP : Function.Injective P) (hev : ∀ i, (P i).eval 0 = 0)
    (hdeg : ∀ i, (P i).natDegree ≤ (P (Fin.last ℓ)).natDegree)
    (hdiff : ∀ i, i ≠ Fin.last ℓ → (P (Fin.last ℓ) - P i).natDegree = (P (Fin.last ℓ)).natDegree) :
    let d := (P (Fin.last ℓ)).natDegree
    ∃ c : ℤ, DescendsFrom d c (fun j => polyToZPoly d (P (topFirst ℓ hℓ j))) := by
  intro d
  let e := Fin.last ℓ
  let T := Finset.univ.erase e
  let a := fun i => (P e - P i).leadingCoeff
  let c := ∏ i ∈ T, a i
  have han : ∀ i, i ≠ e → a i ≠ 0 := fun i hi =>
    Polynomial.leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr (hP.ne hi.symm))
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => han i (Finset.mem_erase.mp hi).1
  have hp : ∀ i, i ≠ 0 → 1 ≤ (P i).natDegree := by
    intro i hi
    by_contra! h
    have hz := Polynomial.eq_C_of_natDegree_eq_zero (show (P i).natDegree = 0 by omega)
    rw [Polynomial.coeff_zero_eq_eval_zero, hev, map_zero] at hz
    exact hi (hP (hz.trans hP0.symm))
  have he : e ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [e,Fin.last] at this
    omega
  have hd : 1 ≤ d := hp e he
  let Q : Fin ℓ → ZPoly d 0 := fun j => polyToZPoly d (P (topFirst ℓ hℓ j))
  have hq : ∀ j, degZ (Q j) = (P (topFirst ℓ hℓ j)).natDegree := fun j =>
    (degZ_leadZ_polyToZPoly (hp _ (topFirst_ne_zero ℓ hℓ j)) (hdeg _)).1
  have good (i) (hi : i ≠ e) :
      let R := polyToZPoly d (P e - P i)
      IsPureMultilinearHomog (((d.factorial / (degZ R).factorial : ℕ) : ℤ) * c)
        (d - degZ R) (leadZ R) := by
    intro R
    have ht : (P e - P i).natDegree = d := hdiff i hi
    obtain ⟨h₁,h₂⟩ := degZ_leadZ_polyToZPoly (hd.trans ht.ge) ht.le
    unfold R
    rw [h₁,h₂,ht,Nat.div_self (Nat.factorial_pos d),Nat.cast_one,one_mul,Nat.sub_self]
    refine ⟨fun h => han i hi (congrFun h Fin.elim0), fun u _ => ?_⟩
    exact ⟨fun j => Fin.elim0 j, by simp, Finset.dvd_prod_of_mem a (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)⟩
  refine ⟨c, hℓ, hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (degZ_pos_iff (Q j)).mp (by rw [hq]; exact hp _ (topFirst_ne_zero ℓ hℓ j))
  · intro i j hij
    apply topFirst_injective ℓ hℓ
    apply hP
    apply Polynomial.funext
    intro x
    rw [← evalZ_polyToZPoly (hev _) (hdeg _) x, ← evalZ_polyToZPoly (hev (topFirst ℓ hℓ j)) (hdeg _) x]
    exact congrArg (fun q : ZPoly d 0 => evalZ q x Fin.elim0) hij
  · intro i
    change degZ (Q i) ≤ degZ (Q ⟨0,hℓ⟩)
    rw [hq,hq,topFirst_zero]
    exact hdeg _
  · rw [topFirst_zero]
    simpa only [hP0,sub_zero] using good 0 he.symm
  · intro i hi
    rw [topFirst_zero]
    have ht : topFirst ℓ hℓ i ≠ e := ne_of_lt (topFirst_lt_last ℓ hℓ hi)
    have eq : polyToZPoly d (P e - P (topFirst ℓ hℓ i)) =
        polyToZPoly d (P (Fin.last ℓ)) - polyToZPoly d (P (topFirst ℓ hℓ i)) := by
      ext u v
      simp [e, polyToZPoly]
    have hg := good _ ht
    dsimp only at hg
    rw [eq] at hg
    exact hg

end Conjectures.Goldbach.Ogp07.Peluse.Varied
