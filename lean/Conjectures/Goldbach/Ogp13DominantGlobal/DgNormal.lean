import Conjectures.Goldbach.Ogp13DominantTail.OgCanon
import Conjectures.Goldbach.Ogp13DominantTail.OgSequence
import Conjectures.Goldbach.Ogp13DominantTail.OgIdentify

namespace DG.Normal

open OG Polynomial

private theorem eval_at (P : List ℤ) (z : ℂ) :
    aeval z (poly P) = val z P := by
  simp only [poly, val, map_sum, map_mul, map_pow, map_intCast, aeval_X]

private theorem integer_list (q : Polynomial ℚ) (n : ℕ) (hq : q.natDegree < n) :
    ∃ S : List ℤ, S.length = n ∧ ∃ M : ℚ, M ≠ 0 ∧ poly S = C M * q := by
  let d : ℕ := ∏ i ∈ Finset.range n, (q.coeff i).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => Rat.den_ne_zero _)
  let f (i : ℕ) : ℤ := (q.coeff i).num * (d / (q.coeff i).den : ℕ)
  have hf (i : ℕ) (hi : i < n) : (f i : ℚ) = d * q.coeff i := by
    have hi' : (q.coeff i).den ∣ d :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
    have hnum : ((q.coeff i).num : ℚ) = q.coeff i * (q.coeff i).den :=
      (div_eq_iff (Nat.cast_ne_zero.mpr (Rat.den_ne_zero _))).mp (Rat.num_div_den _)
    unfold f
    rw [Int.cast_mul, Int.cast_natCast, hnum, mul_assoc, ← Nat.cast_mul,
      Nat.mul_div_cancel' hi', mul_comm]
  let S := (List.range n).map f
  have hs : S.length = n := by simp [S]
  refine ⟨S, hs, d, Nat.cast_ne_zero.mpr hd, ?_⟩
  unfold poly
  rw [hs, q.as_sum_range_C_mul_X_pow' hq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hget : S.getD i 0 = f i := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [S]
  rw [hget, hf i hi', map_mul, mul_assoc]

theorem normalize {P : List ℤ} {z : ℂ} (hp : poly P ≠ 0) (hz : val z P = 0) :
    ∃ S : List ℤ, S.length = P.length ∧ Irreducible (poly S) ∧ val z S = 0 := by
  have hpz := (eval_at P z).trans hz
  have hα : IsAlgebraic ℚ z := ⟨poly P, hp, hpz⟩
  have hlen : 0 < P.length := by
    by_contra! h
    have he : P.length = 0 := Nat.eq_zero_of_le_zero h
    apply hp
    simp [poly, he]
  have hdeg : (poly P).natDegree < P.length := by
    apply lt_of_le_of_lt _ (Nat.sub_lt hlen Nat.one_pos)
    unfold poly
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact natDegree_mul_le.trans (by simpa using Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
  have hmin : (minpoly ℚ z).natDegree < P.length :=
    lt_of_le_of_lt (natDegree_le_of_dvd (minpoly.dvd ℚ z hpz) hp) hdeg
  obtain ⟨S, hs, M, hM, he⟩ := integer_list _ _ hmin
  refine ⟨S, hs, ?_, ?_⟩
  · rw [he, irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hM))]
    exact minpoly.irreducible hα.isIntegral
  · rw [← eval_at, he, map_mul, minpoly.aeval, mul_zero]

end DG.Normal

namespace DG.Normal

open OG

theorem rec_exists (α : ℝ) (d : ℕ) (hd : 0 < d) (c v : Data) :
    ∃ g : ℕ → ℝ, Rec α d c v g := by
  let R (t : List ℤ) := ∑ i ∈ Finset.range t.length, ((t.getD i 0 : ℤ) : ℝ) * α^i
  have hR (t : List ℤ) : (R t : ℂ) = val α t := by
    simp only [R, val, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_pow]
  let step (n : ℕ) (f : ∀ i : ℕ, i < n → ℝ) : ℝ :=
    if hn : n < c.length then R (v.getD n []) / d
    else (∑ i : Fin c.length, R (c.getD i.val []) *
      f (n - c.length + i.val) (by omega)) / d
  let g (n : ℕ) := Nat.strongRecOn (motive := fun _ => ℝ) n step
  have hg (n : ℕ) : g n = step n (fun i _ => g i) := Nat.strongRecOn_eq step n
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ⟨g, ?_, ?_⟩
  · intro i hi
    rw [hg, show step i (fun j _ => g j) = R (v.getD i []) / d from dite_eq_left hi,
      Complex.ofReal_div, hR, Complex.ofReal_natCast, mul_div_cancel₀ _ hdc]
  · intro n
    have he : g (n + c.length) =
        (∑ i : Fin c.length, R (c.getD i.val []) * g (n + i.val)) / d := by
      rw [hg (n + c.length)]
      unfold step
      rw [dite_eq_right (by omega)]
      simp only [Nat.add_sub_cancel]
    rw [he, Complex.ofReal_div, Complex.ofReal_natCast, mul_div_cancel₀ _ hdc,
      Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_mul, hR]

end DG.Normal

namespace DG

theorem alg {P : List ℤ} {l r : ℤ} {d : ℕ} {c v : OG.Data} {j m t : ℕ}
    {α : ℝ} {u : ℕ → ℂ} {ρ : ℝ} {a w : Fin m → ℂ} {b : Fin t → Polynomial ℂ}
    {y : Fin t → ℂ} (hp : OG.poly P ≠ 0) (hd : 0 < d) (hk : 0 < c.length)
    (hj : j < AP.period (OG.width P c)) (hu : OG.Pre (P,l,r,d,c,v) α u)
    (hm : m ≤ OG.width P c) (ht : t ≤ OG.width P c)
    (hb : OG.Block (OG.width P c) (OG.sub u (OG.width P c) j) ρ a w b y) :
    (∀ i, IsAlgebraic ℚ (a i)) ∧ (∀ i, IsAlgebraic ℚ (w i)) := by
  obtain ⟨S, hS, hs, hz⟩ := Normal.normalize hp hu.1.1
  obtain ⟨g, hg⟩ := Normal.rec_exists α d hd c v
  have hpre := OG.pre_eq hd hg hu
  have he : ∀ n < OG.bound (OG.width P c),
      OG.sub u (OG.width P c) j n = OG.seq g (OG.width P c) j n :=
    fun n hn => hpre _ (OG.idx_lt hj hn)
  have hb' : OG.Block (OG.width P c) (OG.seq g (OG.width P c) j) ρ a w b y := by
    simpa (config := { contextual := true }) only [OG.Block, he] using hb
  have hw : OG.width S c = OG.width P c := by rw [OG.width, OG.width, hS]
  have hK : 0 < OG.width P c := Nat.mul_pos (Nat.succ_pos _) hk
  obtain ⟨s, z, Q, hcan⟩ := OG.canonical hs hz hd hk hg j
  rw [hw] at hcan
  obtain ⟨_, hw', ha, _⟩ := OG.identify hK hcan hm ht hb' (OG.seq_alg hs hz hd hg _ j)
  exact ⟨ha, hw'⟩

end DG
