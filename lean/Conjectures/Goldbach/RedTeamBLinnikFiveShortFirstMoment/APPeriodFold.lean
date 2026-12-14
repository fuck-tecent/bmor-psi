import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APPeriodCoeff

/-!
Split each squarefree modulus as the product of its gcd with M and a
complement coprime to M. At a unit input the first factor of the Ramanujan
sum is just the Möbius value, independent of the input residue.
-/

noncomputable section
namespace Five.AP
open GBLin.ShiftDisp GBLin.ShiftSel GBLin.Fiber Finset

def modes (M R : ℕ) : Finset ℕ :=
  (Icc 1 (R^2)).filter fun q => Squarefree q ∧ q.Coprime M

private theorem ram_split {e q n : ℕ} (hc : e.Coprime q) (hn : e.Coprime n) :
    ramSum (e*q) n = (ArithmeticFunction.moebius e : ℤ) * ramSum q n := by
  rw [ramSum, ramSum, hn.gcd_mul_left_cancel, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left q n)
  have he := Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hd') hc
  rw [Nat.mul_div_assoc e hd',
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime he, mul_assoc]

private theorem reindex {M R : ℕ} (hM : Squarefree M) (f : ℕ → ℝ) :
    (∑ d ∈ (Icc 1 (R^2)).filter Squarefree, f d) =
    ∑ q ∈ modes M R, ∑ e ∈ M.divisors, if e*q ≤ R^2 then f (e*q) else 0 := by
  rw [← sum_product', ← sum_filter]
  refine sum_nbij' (fun d => (d / d.gcd M, d.gcd M)) (fun z => z.2*z.1) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨h,hs⟩ := mem_filter.mp hd
    have hu := (mem_Icc.mp h).2
    have eq : d.gcd M * (d / d.gcd M) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d M)
    have sq : Squarefree (d / d.gcd M) := hs.squarefree_of_dvd
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d M))
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero sq.ne_zero, (Nat.div_le_self _ _).trans hu⟩, sq,
          Nat.coprime_div_gcd_of_squarefree hs⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d M, hM.ne_zero⟩⟩, eq.trans_le hu⟩
  · rintro ⟨q,e⟩ he
    obtain ⟨he,hu⟩ := mem_filter.mp he
    obtain ⟨hq,he⟩ := mem_product.mp he
    obtain ⟨-,sq,hq⟩ := mem_filter.mp hq
    have hd := Nat.dvd_of_mem_divisors he
    have hs := Nat.squarefree_mul_iff.mpr
      ⟨Nat.Coprime.coprime_dvd_left hd hq.symm, hM.squarefree_of_dvd hd, sq⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero, hu⟩,hs⟩
  · intro d _
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left d M)
  · rintro ⟨q,e⟩ he
    obtain ⟨hq,he⟩ := mem_product.mp (mem_filter.mp he).1
    have hc := (mem_filter.mp hq).2.2
    have hd := Nat.dvd_of_mem_divisors he
    have ep := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hM.ne_zero)
    have eq : (e*q).gcd M = e := by
      rw [hc.gcd_mul_right_cancel, Nat.gcd_eq_left_iff_dvd.mpr hd]
    change ((e*q)/((e*q).gcd M), (e*q).gcd M) = (q,e)
    rw [eq, Nat.mul_div_cancel_left q ep]
  · intro d _
    exact congrArg f (Nat.mul_div_cancel' (Nat.gcd_dvd_left d M)).symm

theorem folded_expand {u : ℝ → ℝ} {M R : ℕ} (hM : Squarefree M)
    (h0 : ∀ x : ℝ, 1 ≤ x → u x = 0) (hR : 2 ≤ R) (hG : 1 ≤ G u R 2)
    (n : ℤ) (hn : n.natAbs.Coprime M) :
    normW M * F u R n =
      ∑ q ∈ modes M R, folded u M R q * (ramSum q n.natAbs:ℝ) := by
  rw [(localCoeff_expansion hR h0 hG).1, reindex hM, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have hc := (mem_filter.mp hq).2.2
  rw [folded, mul_assoc, sum_mul]
  refine congrArg (normW M * ·) (sum_congr rfl fun e he => ?_)
  have he' := Nat.dvd_of_mem_divisors he
  have cp := Nat.Coprime.coprime_dvd_left he' hc.symm
  have ce := Nat.Coprime.coprime_dvd_left he' hn.symm
  rw [ram_split cp ce, Int.cast_mul]
  split <;> ring

theorem modes_eq {M R : ℕ} (hR : 2 ≤ R) : modes M R = insert 1 (active M R) := by
  have h : 1 ≤ R^2 := by exact Nat.one_le_pow 2 R (by omega)
  ext q
  simp only [modes, active, mem_filter, mem_Icc, mem_insert]
  by_cases hq : q = 1
  · subst q
    simp [h]
  · rw [or_iff_right hq, show 1 ≤ q ↔ 2 ≤ q by omega]

end Five.AP
