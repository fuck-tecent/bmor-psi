import Conjectures.OddPerfect.RedASoleHubAndWindow.RedAEuler

/-!
If every odd exponent in s is one, every residual target also gives
a square row. None of these columns can receive a cubic factor. The
only remaining outlet for each such row is the prime r.
-/
namespace RedAMulti
open Finset RedAOneStep
noncomputable section
variable {j n r s p q : ℕ} {Z : Finset ℕ}

def Thin (s : ℕ) : Prop := ∀ q ∈ s.primeFactors, Odd (s.factorization q) → s.factorization q = 1

theorem cover_val (hp : p ∈ s.primeFactors) :
    (sqCover s).factorization p = 2*((s.factorization p+1)/2) := by
  unfold sqCover
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  rw [sum_eq_single_of_mem p hp]
  · rw [(Nat.prime_of_mem_primeFactors hp).factorization_pow,Finsupp.single_eq_same]
  · intro q hq hne
    rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow,Finsupp.single_eq_of_ne hne.symm]

theorem low_row (hp : p ∈ s.primeFactors) (hval : s.factorization p ≤ 2) :
    phi p ∣ sig (sqCover s) := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have hs := (Nat.mem_primeFactors.mp hp).2.2
  have hlo := pp.factorization_pos_of_dvd hs (Nat.dvd_of_mem_primeFactors hp)
  have h2 : (sqCover s).factorization p = 2 := by rw [cover_val hp]; omega
  have hb : p ∈ (sqCover s).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp,(Nat.dvd_of_mem_primeFactors hp).trans
      (dvd_trans (dvd_mul_right s (residual s)) (cover_eq (Nat.pos_of_ne_zero hs)).symm.dvd),
      (cover_pos _).ne'⟩
  change phi p ∣ ∑ x ∈ (sqCover s).divisors, x
  rw [Nat.sum_divisors (cover_pos s).ne']
  refine dvd_trans ?_ (dvd_prod_of_mem (fun a => ∑ i ∈ range ((sqCover s).factorization a + 1), a^i) hb)
  rw [h2, show (∑ i ∈ range (2+1), p^i) = phi p by simp [sum_range_succ,phi]; ring]

theorem phi_coprime (d : Seed j n r s) (t : Thin s) (f : Fresh n s Z)
    (c : Closed n s Z) (x : ℕ) : (phi x).Coprime (residual s * squares Z) := by
  apply Nat.Coprime.mul_right
  · refine Nat.Coprime.prod_right ?_
    intro q hq
    obtain ⟨hq',hod⟩ := mem_filter.mp hq
    have pp := Nat.prime_of_mem_primeFactors hq'
    apply Nat.Coprime.symm
    apply pp.coprime_iff_not_dvd.mpr
    intro hd
    have hh := hit_three (p := x) pp (d.hj.trans_lt (d.rough q hq')) hd
    have hrow := low_row hq' (t q hq' hod ▸ (by decide : 1 ≤ 2))
    exact avoid_three d f c (dvd_mul_of_dvd_left (dvd_trans (show 3 ∣ phi q from hh) hrow) _)
  · exact Nat.Coprime.prod_right fun q hq =>
      ((f q hq).1.coprime_iff_not_dvd.mpr (no_cross d f c hq x)).symm.pow_right _

theorem sole_target (d : Seed j n r s) (t : Thin s) (f : Fresh n s Z)
    (c : Closed n s Z) (hp : p.Prime) (hd : phi p ∣ sig (sqCover s)*rows Z) :
    phi p = r := by
  rw [normalized d f c,mul_assoc] at hd
  have h := (phi_coprime d t f c p).dvd_of_dvd_mul_right hd
  exact (d.hr.eq_one_or_self_of_dvd _ h).resolve_left (by unfold phi; have := hp.pos; omega)

theorem phi_inj (h : phi p = phi q) : p = q := by
  unfold phi at h
  rcases lt_trichotomy p q with hlt|he|hgt
  · have := Nat.pow_le_pow_left hlt.le 2
    omega
  · exact he
  · have := Nat.pow_le_pow_left hgt.le 2
    omega

theorem singleton (d : Seed j n r s) (t : Thin s) (f : Fresh n s Z)
    (c : Closed n s Z) (hp : p ∈ Z) : Z = {p} ∧ phi p = r := by
  have h : ∀ q ∈ Z, phi q = r := fun q hq => sole_target d t f c (f q hq).1
    (dvd_mul_of_dvd_right (dvd_prod_of_mem phi hq) _)
  exact ⟨eq_singleton_iff_unique_mem.mpr ⟨hp,fun q hq => phi_inj ((h q hq).trans
    (h p hp).symm)⟩,h p hp⟩

theorem large_exponents (d : Seed j n r s) (t : Thin s) (f : Fresh n s Z)
    (c : Closed n s Z) (hp : p ∈ Z) (hq : q ∈ s.primeFactors) :
    Even (s.factorization q) ∧ 4 ≤ s.factorization q := by
  have h3 : 2 < s.factorization q := by
    by_contra! hv
    have he := sole_target d t f c (Nat.prime_of_mem_primeFactors hq)
      (dvd_mul_of_dvd_left (low_row hq hv) _)
    have hqp := phi_inj (he.trans (singleton d t f c hp).2.symm)
    have hqs : p ∣ s := hqp ▸ Nat.dvd_of_mem_primeFactors hq
    exact (f p hp).1.not_dvd_one (((Nat.coprime_mul_iff_right.mp (f p hp).2.2).2.eq_one_of_dvd hqs).dvd)
  have hev : Even (s.factorization q) := Nat.not_odd_iff_even.mp fun ho => by
    have := t q hq ho
    omega
  refine ⟨hev,?_⟩
  obtain ⟨k,hk⟩ := hev
  omega

theorem forced_square (d : Seed j n r s) (t : Thin s) (f : Fresh n s Z)
    (c : Closed n s Z) (hp : p ∈ Z) :
    sqCover s = s ∧ sig s = p^2 := by
  have hem : oddSet s = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨hq',ho⟩ := mem_filter.mp hq
    exact (Nat.not_odd_iff_even.mpr (large_exponents d t f c hp hq').1) ho
  have hres : residual s = 1 := by simp [residual,hem]
  have hcover : sqCover s = s := by rw [cover_eq d.hs,hres,mul_one]
  have hn := normalized d f c
  obtain ⟨he,hphi⟩ := singleton d t f c hp
  rw [hcover,hres,he] at hn
  simp only [rows,squares,prod_singleton,hphi,mul_one] at hn
  exact ⟨hcover,mul_left_cancel₀ d.hr.ne_zero ((mul_comm r _).trans hn)⟩

theorem small_square (d : Seed j n r s) (t : Thin s) (f : Fresh n s Z)
    (c : Closed n s Z) (hd : CloseSeed j n) (room : Room j r s) :
    ∃ p ∈ Z, p < 24*j ∧ sqCover s = s ∧ sig s = p^2 := by
  obtain ⟨p,hp,hl⟩ := small_prime d hd room f c
  obtain ⟨he,_⟩ := singleton d t f c hp
  rw [he,card_singleton,mul_one] at hl
  exact ⟨p,hp,hl,forced_square d t f c hp⟩

end
end RedAMulti

