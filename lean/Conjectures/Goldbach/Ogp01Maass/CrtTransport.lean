import Conjectures.Goldbach.Ogp01Maass.CuspGradient

noncomputable section
namespace MaassReduction.Harcos.Crt
open Finset
open scoped ComplexConjugate

variable {N q d b A j m : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}

lemma prime_coprime {x : ℕ} (hq : q.Prime) (hx : 0 < x) (hxq : x < q) :
    q.Coprime x := hq.coprime_iff_not_dvd.mpr fun h => hxq.not_ge (Nat.le_of_dvd hx h)

lemma choose_shift (hd : 0 < d) (hc : d.Coprime N) (hqd : q.Coprime d) (hb : b.Coprime d) :
    ∃ A : ℕ, (N:ZMod d)*q^2*b*A = -1 := by
  let : NeZero d := ⟨hd.ne'⟩
  have h : IsUnit ((N:ZMod d)*q^2*b) :=
    (((ZMod.isUnit_iff_coprime N d).mpr hc.symm).mul
      (((ZMod.isUnit_iff_coprime q d).mpr hqd).pow 2)).mul
        ((ZMod.isUnit_iff_coprime b d).mpr hb)
  obtain ⟨u,hu⟩ := h
  refine ⟨(-(↑u⁻¹ : ZMod d)).val, ?_⟩
  rw [ZMod.natCast_val,ZMod.cast_id,← hu,mul_neg,Units.mul_inv]

lemma permutation [Fact q.Prime] (hn : q.Coprime N) (hd : q.Coprime d) :
    ∃ e : Equiv.Perm (ZMod q), ∀ x : ZMod q, x ≠ 0 → (N:ZMod q)*d^2*x*e x = -1 := by
  have hn' := ((ZMod.isUnit_iff_coprime N q).mpr hn.symm).ne_zero
  have hd' := ((ZMod.isUnit_iff_coprime d q).mpr hd.symm).ne_zero
  refine ⟨(Equiv.mulLeft₀ (-((N:ZMod q)*d^2)) (neg_ne_zero.mpr
    (mul_ne_zero hn' (pow_ne_zero 2 hd')))).trans (Equiv.inv _), ?_⟩
  intro x hx
  change (N:ZMod q)*d^2*x*(-((N:ZMod q)*d^2)*x)⁻¹ = -1
  rw [neg_mul, inv_neg, mul_neg, mul_inv_cancel₀ (mul_ne_zero
    (mul_ne_zero hn' (pow_ne_zero 2 hd')) hx)]

lemma congruences (hqd : q.Coprime d)
    (ha : (N:ZMod d)*q^2*b*A = -1) (hj : (N:ZMod q)*d^2*m*j = -1) :
    (N*(d*j+q*A:ℤ))*(1*(m*d+b*q)) ≡ -1 [ZMOD ((q*d:ℕ):ℤ)] ∧
      (N*(d*(d*j+q*A):ℤ))*(1*m) ≡ -1 [ZMOD (q:ℤ)] := by
  have hcop : IsCoprime (q:ℤ) d := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hqd)
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,Nat.cast_mul]
  refine ⟨hcop.mul_dvd ?_ ?_,?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_self]
    linear_combination -hj
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_self]
    linear_combination -ha
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_self]
    linear_combination -hj

def product (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ) (q d : ℕ)
    (z w : ℂ) (x : ℝ) : ℂ :=
  (χ ((q*d:ℕ) : ZMod N) * horocycle N f (cuspZero (q*d) 1 0 z) x) *
    conj (χ (q:ZMod N) * horocycle N f (cuspZero q 1 0 w) ((d:ℝ)^2*x))

lemma argument_id (hq : 0 < q) (hd : 0 < d) (N j A : ℕ) (z w : ℂ) :
    cuspZero (q*d) 1 (N*(d*j+q*A:ℤ)) z =
      cuspZero (q*d) 1 0 z + N*(((j:ℝ)/q + (A:ℝ)/d : ℝ):ℂ) ∧
    cuspZero q 1 (N*(d*(d*j+q*A):ℤ)) w =
      cuspZero q 1 0 w + N*(((d:ℝ)^2*((j:ℝ)/q + (A:ℝ)/d) : ℝ):ℂ) := by
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [cuspZero,Int.cast_zero,zero_div,zero_sub]
  push_cast
  constructor
  · rw [sub_eq_neg_add]
    congr 1
    field_simp
  · rw [sub_eq_neg_add]
    congr 1
    field_simp

set_option maxHeartbeats 600000 in
lemma transport (H : Form χ f a) (hq : 0 < q) (hd : 0 < d) (hqd : q.Coprime d)
    (ha : (N:ZMod d)*q^2*b*A = -1) (hj : (N:ZMod q)*d^2*m*j = -1)
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    f ((m:ℂ)/q + (b:ℂ)/d + z) * conj (f ((m:ℂ)/q + w)) =
      product χ f q d z w ((j:ℝ)/q + (A:ℝ)/d) := by
  obtain ⟨h1,h2⟩ := congruences hqd ha hj
  have h1' := cusp_single H (mul_pos hq hd) one_pos (dvd_mul_right _ _) h1 hz
  have h2' := cusp_single H hq one_pos (dvd_mul_right _ _) h2 hw
  obtain ⟨he1,he2⟩ := argument_id hq hd N j A z w
  have he : ((↑(m*d+b*q:ℤ)):ℂ)/↑(q*d:ℕ) = (m:ℂ)/q + (b:ℂ)/d := by
    have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    field_simp
  rw [Nat.cast_one,one_mul,he,he1] at h1'
  rw [Nat.cast_one,one_mul,Int.cast_natCast,he2] at h2'
  rw [h1',h2']
  rfl

end MaassReduction.Harcos.Crt
end
