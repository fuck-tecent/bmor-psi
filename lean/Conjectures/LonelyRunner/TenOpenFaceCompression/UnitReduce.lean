import Mathlib

/- Adapted from the slope reduction for ElevenOpenFaceReduction. -/
namespace TFace

private theorem unitSlope {h B a r : ℕ} {s : ℤ} (hh : 0<h)
    (hd : (h:ℤ) ∣ (B:ℤ)*a - s*r) :
    Int.fract ((B:ℚ)*a/h) = Int.fract ((s:ℚ)*r/h) := by
  obtain ⟨z,hz⟩ := hd
  have hz' : (B:ℚ)*a - (s:ℚ)*r = (h:ℚ)*z := by exact_mod_cast hz
  have hp : 0 < (h:ℚ) := by exact_mod_cast hh
  have e : (B:ℚ)*a/h = (s:ℚ)*r/h + z := by
    field_simp
    linarith
  rw [e, Int.fract_add_intCast]

private theorem unitReduceNat (h a : ℕ) (hh : 0<h) :
    ∃ q u w : ℕ, (0 < q ∧ q ∣ h ∧ u < q ∧ w < q ∧ Nat.Coprime u q ∧
      u*w % q = 1 % q ∧ (a=0 → q=1)) ∧
      ∀ s : ℤ, Int.fract ((s:ℚ)*a/h) = Int.fract ((s:ℚ)*u/q) := by
  let g := Nat.gcd a h
  let q := h / g
  let b := a / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hh
  have hq : q * g = h := Nat.div_mul_cancel (Nat.gcd_dvd_right a h)
  have hb : b * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a h)
  have qp : 0 < q := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at hq; omega)
  have cp : Nat.Coprime b q := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨w,hw,hi⟩ := Nat.exists_mul_mod_eq_of_coprime 1 cp qp.ne'
  have inv : (b % q)*w % q = 1 % q := by rw [Nat.mod_mul_mod, hi]
  refine ⟨q,b % q,w,⟨qp,⟨g,hq.symm⟩,Nat.mod_lt _ qp,hw,
    Nat.coprime_of_mul_modEq_one w inv,inv,?_⟩,?_⟩
  · intro e
    simp [q,g,e, Nat.div_self hh]
  · intro s
    have he : (b : ℚ) = (b % q : ℕ) + (q:ℚ)*((b / q : ℕ):ℚ) := by
      exact_mod_cast (Nat.mod_add_div b q).symm
    have hq' : (q:ℚ)*g = h := by exact_mod_cast hq
    have hb' : (b:ℚ)*g = a := by exact_mod_cast hb
    have gp : 0 < (g:ℚ) := by exact_mod_cast hg
    have qr : 0 < (q:ℚ) := by exact_mod_cast qp
    have e : (s:ℚ)*a/h = (s:ℚ)*((b % q : ℕ):ℚ)/q + ((s * (b/q:ℕ) : ℤ):ℚ) := by
      rw [← hq', ← hb', he]
      rw [Int.cast_mul, Int.cast_natCast]
      field_simp
    rw [e, Int.fract_add_intCast]

theorem unitReduce (h : ℕ) (a : Fin 10 → ℕ) (hh : 0 < h) (r : ℤ) (R : Fin 10 → ℤ)
    (he : ∀ i, (h:ℤ) ∣ 60*a i - R i*r) :
    ∃ q u w : ℕ, 0 < q ∧ q ∣ h ∧ u < q ∧ w < q ∧ u*w % q = 1 % q ∧
      ∀ i, Int.fract (60*(a i:ℚ)/h) = Int.fract ((R i:ℚ)*u/q) := by
  let t := (r % h).toNat
  have e : (t : ℤ) = r % h :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  obtain ⟨q,u,w,⟨h1,h2,h3,h4,_,h5,_⟩,hs⟩ := unitReduceNat h t hh
  refine ⟨q,u,w,h1,h2,h3,h4,h5,fun i => ?_⟩
  rw [← hs]
  have hd : (h:ℤ) ∣ (60:ℤ)*a i - R i*t := by
    rw [e,Int.emod_def]
    convert dvd_add (he i) (dvd_mul_of_dvd_left (dvd_refl (h:ℤ)) (R i * (r / h))) using 1
    ring
  have ht := unitSlope (B:=60) (a:=a i) (s:=R i) (r:=t) hh (by simpa using hd)
  simpa using ht

end TFace
