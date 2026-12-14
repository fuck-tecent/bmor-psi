import Mathlib

namespace TFace

private lemma cancelShort {h a : ℕ} (hh : 0<h) (ha : 12100<h/Nat.gcd h a)
    {k : ℤ} (hk : k.natAbs ≤ 12100) (hz : (h:ℤ) ∣ k*a) : k = 0 := by
  have hz' : k • (a : ZMod h) = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    simpa only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast] using hz
  have dv := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz'
  rw [ZMod.addOrderOf_coe a hh.ne'] at dv
  have hn : h / Nat.gcd h a ∣ k.natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dv
  by_contra ne
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) hn
  omega

private lemma mul3Bound {a b c : ℤ} (ha : a.natAbs ≤ 10)
    (hb : b.natAbs ≤ 10) (hc : c.natAbs ≤ 10) :
    (a*b*c).natAbs ≤ 1000 := by
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc

theorem unitPivot (h : ℕ) (a : Fin 10 → ℕ) (hh : 0<h)
    (hd : ∀ i, 12100 < h / Nat.gcd h (a i))
    (hs : ∀ i j, i ≠ j → ∃ p q : ℤ, 0 < p.natAbs ∧ 0 < q.natAbs ∧
        p.natAbs + q.natAbs ≤ 10 ∧ (h:ℤ) ∣ p*a i+q*a j) :
    ∃ P Q : Fin 10 → ℤ, (∀ i, 0 < (P i).natAbs ∧ (P i).natAbs ≤ (Q i).natAbs ∧
      (P i).natAbs + (Q i).natAbs ≤ 10) ∧
      ∀ i j, ∃ p q : ℤ, 0 < p.natAbs ∧ 0 < q.natAbs ∧
        p.natAbs + q.natAbs ≤ 10 ∧ (h:ℤ) ∣ q*a j - p*a i ∧
        p*P i*Q j = q*P j*Q i := by
  classical
  have hh' (i j : Fin 10) : ∃ p q : ℤ, 0 < p.natAbs ∧ 0 < q.natAbs ∧
      p.natAbs + q.natAbs ≤ 10 ∧ (h:ℤ) ∣ q*a j - p*a i := by
    by_cases e : i = j
    · exact ⟨1,1,by decide,by decide,by decide,by simp [e]⟩
    obtain ⟨p,q,hp,hq,ub,dv⟩ := hs i j e
    exact ⟨-p,q,by simpa using hp,hq,by simpa using ub,by
      rw [neg_mul, sub_neg_eq_add, add_comm]; exact dv⟩
  choose p q he using hh'
  have det (i j k : Fin 10) :
      p i j * p j k * q i k = p i k * q i j * q j k := by
    obtain ⟨_,_,uij,dij⟩ := he i j
    obtain ⟨_,_,uik,dik⟩ := he i k
    obtain ⟨_,_,ujk,djk⟩ := he j k
    apply sub_eq_zero.mp
    apply cancelShort hh (hd i)
    · have h1 := mul3Bound (a:=p i j) (b:=p j k) (c:=q i k)
        (by omega) (by omega) (by omega)
      have h2 := mul3Bound (a:=p i k) (b:=q i j) (c:=q j k)
        (by omega) (by omega) (by omega)
      omega
    · convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right dik (q i j * q j k))
        (dvd_mul_of_dvd_right djk (q i j * q i k)))
        (dvd_mul_of_dvd_right dij (p j k * q i k)) using 1
      ring
  let f (j : Fin 10) : ℚ := ((p 0 j).natAbs : ℚ) / (q 0 j).natAbs
  obtain ⟨r,_,hr⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  refine ⟨p r,q r,?_,?_⟩
  · intro i
    refine ⟨(he r i).1,?_,(he r i).2.2.1⟩
    have h1 := (he 0 i).2.1
    have h2 := (he 0 r).2.1
    have hu := (div_le_div_iff₀ (by exact_mod_cast h1 : 0 < ((q 0 i).natAbs : ℚ))
      (by exact_mod_cast h2 : 0 < ((q 0 r).natAbs : ℚ))).mp (hr i (Finset.mem_univ _))
    have heq := congrArg Int.natAbs (det 0 r i)
    simp only [Int.natAbs_mul] at heq
    have hub : (p 0 i).natAbs * (q 0 r).natAbs ≤ (p 0 r).natAbs * (q 0 i).natAbs := by
      exact_mod_cast hu
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (he 0 r).1 h1)
    rw [Nat.mul_right_comm _ _ (p r i).natAbs, heq]
    exact Nat.mul_le_mul_right _ hub
  · intro i j
    obtain ⟨hp,hq,ub,dv⟩ := he i j
    refine ⟨p i j,q i j,hp,hq,ub,dv,?_⟩
    linear_combination det r i j

end TFace
