import Conjectures.Goldbach.Anon16Fermat5p11.Part064
import Conjectures.Goldbach.Anon16Fermat5p11.Part034

namespace F511Half
open Polynomial F511Coeffs

theorem hs_fZ : Model fZ := ⟨fZ_monic,fZ_deg,fZ_mod_two⟩

theorem split_nat {W : ℤ[X]} {m : ℕ} (hs : Shape m (W.map rat)) :
    ∃ u v : ℤ, (Odd (W.coeff 0) → Odd u) ∧
    W.coeff 1 = 2^(2*m)*u ∧ W.coeff 2 = 2^(4*m)*v := by
  obtain ⟨_,a,c,d,ha,hc,h1,h2⟩ := hs
  simp only [coeff_map, rat, Int.coe_castRingHom] at h1 h2
  have h1' : a*W.coeff 1 = W.coeff 0*c*2^(2*m) := by exact_mod_cast h1
  have h2' : a*W.coeff 2 = W.coeff 0*d*2^(4*m) := by exact_mod_cast h2
  have hco : IsCoprime (2:ℤ) a := by
    obtain ⟨n, hn⟩ := ha
    exact ⟨-n,1,by rw [hn];ring⟩
  have hd1 : 2^(2*m) ∣ W.coeff 1 := hco.pow_left.dvd_of_dvd_mul_left
    (by rw [h1']; exact dvd_mul_left _ _)
  have hd2 : 2^(4*m) ∣ W.coeff 2 := hco.pow_left.dvd_of_dvd_mul_left
    (by rw [h2']; exact dvd_mul_left _ _)
  obtain ⟨u,hu⟩ := hd1
  obtain ⟨v,hv⟩ := hd2
  refine ⟨u,v,?_,hu,hv⟩
  intro h0
  have hu' : a*u = W.coeff 0*c := by
    apply mul_right_cancel₀ (by positivity : (2:ℤ)^(2*m) ≠ 0)
    rw [←h1',hu]
    ring
  by_contra h
  have hev : Even u := by by_contra hne; exact h (Int.not_even_iff_odd.mp hne)
  have hodd := h0.mul hc
  rw [← hu'] at hodd
  exact (Int.not_even_iff_odd.mpr hodd) (hev.mul_left _)

theorem root_unity {U : ℤ[X]} (hd : U.natDegree < 5) (hn : U.map two ≠ 0)
    {W : ℤ[X]} (hW : W = U^2 %ₘ fZ) (hc : W.natDegree ≤ 2)
    (h1 : 2 ∣ W.coeff 1) (h2 : 2 ∣ W.coeff 2) :
    U.map two = 1 ∧ Odd (W.coeff 0) := by
  let c : ZMod 2 := W.coeff 0
  have h : W.map two = C c := by
    ext i
    rw [coeff_map,coeff_C]
    rcases i with _|i
    · simp [c,two]
    rcases i with _|i
    · rw [ite_eq_right (by decide)]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h1
    rcases i with _|i
    · rw [ite_eq_right (by decide)]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
    rw [coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree < i.succ.succ.succ)]
    simp
  have hdv : fZ.map two ∣ U.map two ^2 - C c := by
    rw [←h,hW,←Polynomial.map_pow,←Polynomial.map_sub]
    exact Polynomial.map_dvd two (dvd_sub_comm.mp (dvd_modByMonic_sub _ _))
  have hsq : (U.map two - C c)^2 = U.map two ^2-C c := by
    rw [sub_sq,← map_pow,(show ∀ t : ZMod 2, t^2=t by decide) c,
      show (2 : (ZMod 2)[X]) = 0 by simpa only [map_ofNat,map_zero] using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (2:ZMod 2)=0 by decide)]
    simp [sub_eq_add_neg, ←map_neg, (show ∀ t : ZMod 2, -t=t by decide) c]
  rw [←hsq] at hdv
  have hdiv := irreducible_two.prime.dvd_of_dvd_pow hdv
  have hu : U.map two = C c := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_natDegree_lt hdiv
    rw [fZ_monic.natDegree_map, fZ_deg]
    exact (natDegree_sub_le _ _).trans_lt (max_lt (natDegree_map_le.trans_lt hd)
      (by rw [natDegree_C];decide))
  have hc0 : c ≠ 0 := fun e => hn (by rw [hu,e,map_zero])
  exact ⟨by rw [hu,(show ∀ a : ZMod 2, a≠0 → a=1 by decide) c hc0,map_one],
    odd_of_nonzero hc0⟩

theorem root_repr {U : ℤ[X]} (hd : U.natDegree < 5) (hu : U.map two = 1) :
    ∃ s a b c d : ℤ, Odd s ∧ U = rootPoly s a b c d := by
  have he (i : ℕ) (hi : i ≠ 0) : 2 ∣ U.coeff i := by
    have h := congrArg (fun p : (ZMod 2)[X] => p.coeff i) hu
    simp only [coeff_map,coeff_one,ite_eq_right hi] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  have ho : Odd (U.coeff 0) := by
    apply odd_of_nonzero
    have h := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) hu
    simp only [coeff_map, coeff_one] at h
    exact ne_zero_of_eq_one h
  obtain ⟨a,ha⟩ := he 1 (by decide)
  obtain ⟨b,hb⟩ := he 2 (by decide)
  obtain ⟨c,hc⟩ := he 3 (by decide)
  obtain ⟨d,hd'⟩ := he 4 (by decide)
  refine ⟨U.coeff 0,a,b,c,d,ho,?_⟩
  ext i
  unfold rootPoly
  rw [←show C (2:ℤ) = (2:ℤ[X]) by simp]
  simp only [coeff_add,coeff_C_mul,coeff_X,coeff_X_pow,coeff_C]
  by_cases h : i < 5
  · interval_cases i <;> simp [ha,hb,hc,hd']
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_le (le_of_not_gt h))]
    simp [show i ≠ 0 by omega,show 1 ≠ i by omega,show i ≠ 2 by omega,
      show i ≠ 3 by omega, show i ≠ 4 by omega]

end F511Half
