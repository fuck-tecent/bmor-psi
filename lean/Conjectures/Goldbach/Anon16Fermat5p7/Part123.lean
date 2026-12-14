import Conjectures.Goldbach.Anon16Fermat5p7.Part110

namespace F57Half.COverlap
open CLocalTwo F57Profile
noncomputable section

private theorem pow_modulo {R : Type*} [CommRing R] {A B L : Ideal R}
    (h : A ≤ B ⊔ L) (n : ℕ) : A^n ≤ B^n ⊔ L := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact le_sup_left
  | succ n ih =>
    rw [pow_succ,pow_succ]
    apply le_trans (Ideal.mul_mono ih h)
    rw [Ideal.sup_mul,Ideal.mul_sup]
    exact sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
      (Ideal.mul_le_left.trans le_sup_right)

theorem retarget {P I : Ideal Integral} {k : ℕ} {F : Integral}
    (h : P ≤ I ⊔ Ideal.span {(2:Integral)^k}) (ha : F57Lattice.Approx (P^11) 1 F)
    (m : ℕ) : F57Lattice.Approx ((I*P^m)^11) (depth k (m+1)) (F^(m+1)) := by
  have h' : P^(m+1) ≤ I*P^m ⊔ Ideal.span {(2:Integral)^k} := by
    rw [pow_succ' P m]
    apply le_trans (Ideal.mul_mono h le_rfl)
    rw [Ideal.sup_mul]
    exact sup_le le_sup_left (Ideal.mul_le_left.trans le_sup_right)
  obtain ⟨t,ht,e,he⟩ := CPole.seed_power ha k (m+1)
  obtain ⟨y,hy,r,hr,hy'⟩ := Submodule.mem_sup.mp (pow_modulo h' 11 ht)
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp hr
  obtain ⟨v,hv⟩ := pow_dvd_pow (2:Integral) (depth_le k (m+1))
  refine ⟨y,hy,v*d+e,?_⟩
  rw [he,←hy',hd,hv]
  ring


end
end F57Half.COverlap
