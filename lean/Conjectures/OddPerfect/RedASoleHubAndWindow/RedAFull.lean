import Conjectures.OddPerfect.RedASoleHubAndWindow.RedATail

/-! Necessary conditions for arbitrary coprime square repairs, even when
old primes of the seed cofactor have their exponents raised further. -/
namespace RedAMulti
open Finset RedAOneStep
noncomputable section
variable {j n r s m p q : ℕ}

structure Completion (n m : ℕ) : Prop where
  pos : 0 < m
  cop : n.Coprime m
  even : ∀ p, Even (m.factorization p)
  perf : (n*m).Perfect

theorem complete_eq (d : Seed j n r s) (a : Completion n m) :
    s * sig m = r*m := by
  have h : sig (n*m) = 2*(n*m) := (Nat.perfect_iff_sum_divisors_eq_two_mul a.perf.2).mp a.perf
  rw [sig_mul a.cop,d.balance] at h
  have hq := Nat.div_pos (Nat.le_of_dvd d.hn d.hrn) d.hr.pos
  apply mul_left_cancel₀ (show 2*(n/r) ≠ 0 by positivity)
  calc
    _ = 2*(n/r)*s*sig m := by ring
    _ = 2*(n*m) := h
    _ = 2*(n/r*r*m) := by rw [Nat.div_mul_cancel d.hrn]
    _ = _ := by ring

theorem s_dvd (d : Seed j n r s) (a : Completion n m) : s ∣ m := by
  apply (d.cop.coprime_dvd_right d.hrn).dvd_of_dvd_mul_left
  rw [← complete_eq d a]
  exact dvd_mul_right _ _

theorem full_ratio (d : Seed j n r s) (a : Completion n m) :
    abund (sqCover s) / abund m = (sig (sqCover s):ℚ)*s / ((r:ℚ)*sqCover s) := by
  have h1 : (0:ℚ) < m := by exact_mod_cast a.pos
  have h2 : (0:ℚ) < sig m := by exact_mod_cast sig_pos a.pos
  have h3 : (0:ℚ) < sqCover s := by exact_mod_cast cover_pos s
  have h4 : (0:ℚ) < r := by exact_mod_cast d.hr.pos
  have he : (s:ℚ)*sig m = (r:ℚ)*m := by exact_mod_cast complete_eq d a
  unfold abund
  field_simp
  nlinarith only [he,congrArg (fun x : ℚ => x*sig (sqCover s)) he]

theorem mass_all (d : Seed j n r s) (hd : CloseSeed j n) (room : Room j r s)
    (a : Completion n m) :
    1/(24*(j:ℚ)) - 1/(2*(j:ℚ)^2) < mass (freshSet s m) := by
  have h := global_loss a.pos (s_dvd d a)
  rw [full_ratio d a] at h
  have hj : (0:ℚ) < j := by exact_mod_cast (show 0 < j by have := d.hj; omega)
  have hr : (0:ℚ) < r := by exact_mod_cast d.hr.pos
  have hb : (0:ℚ) < sqCover s := by exact_mod_cast cover_pos s
  have hroom : (20:ℚ)*j*sig (sqCover s)*s + s*sqCover s ≤ 20*j*r*sqCover s := by
    unfold Room at room
    exact_mod_cast room
  have hc : (5:ℚ)*r < 6*s := by exact_mod_cast close_bound d hd
  have hratio : (sig (sqCover s) : ℚ)*s / ((r:ℚ)*sqCover s) < 1 - 1/(24*(j:ℚ)) := by
    field_simp
    nlinarith only [hroom,mul_lt_mul_of_pos_right hc hb]
  linarith only [h,hratio,tail_bound d]

theorem mass_large (d : Seed j n r s) (hd : CloseSeed j n) (room : Room j r s)
    (a : Completion n m) (hj : 24 ≤ j) :
    1/(48*(j:ℚ)) < mass (freshSet s m) := by
  have hh : (24:ℚ) ≤ j := by exact_mod_cast hj
  have hpos : (0:ℚ) < j := by linarith
  apply lt_of_le_of_lt _ (mass_all d hd room a)
  field_simp
  linarith

theorem fresh_needed (d : Seed j n r s) (hd : CloseSeed j n) (room : Room j r s)
    (a : Completion n m) (hj : 12 ≤ j) :
    (freshSet s m).Nonempty := by
  by_contra h
  have ha := mass_all d hd room a
  rw [not_nonempty_iff_eq_empty.mp h] at ha
  simp only [mass,sum_empty] at ha
  have hh : (12:ℚ) ≤ j := by exact_mod_cast hj
  have hpos : (0:ℚ) < j := by linarith
  field_simp at ha
  linarith

theorem prime_bound (d : Seed j n r s) (hd : CloseSeed j n) (a : Completion n m)
    (hp : p ∈ m.primeFactors) : 5 < p := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have hpm := Nat.dvd_of_mem_primeFactors hp
  have hmp := Nat.div_mul_cancel hpm
  have hlt : m + m/p ≤ sig m := by
    have hsmall : m/p < m := Nat.div_lt_self a.pos pp.one_lt
    have hsub : ({m,m/p} : Finset ℕ) ⊆ m.divisors := by
      simp only [insert_subset_iff,singleton_subset_iff,Nat.mem_divisors]
      exact ⟨⟨dvd_refl _,a.pos.ne'⟩,Nat.div_dvd_of_dvd hpm,a.pos.ne'⟩
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x) hsub
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using hsmall.ne'),sum_singleton] at hle
    exact hle
  have hratio : 5 * sig m < 6 * m := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le s)
    nlinarith only [complete_eq d a,Nat.mul_lt_mul_of_pos_right (close_bound d hd) a.pos]
  by_contra! bad
  have h1 := Nat.mul_le_mul_left (m/p) bad
  nlinarith only [h1,hlt,hmp,hratio]

theorem square_input (hp : p ∈ m.primeFactors) (h2 : m.factorization p = 2) :
    phi p ∣ sig m := by
  change phi p ∣ ∑ x ∈ m.divisors, x
  rw [Nat.sum_divisors (Nat.mem_primeFactors.mp hp).2.2]
  refine dvd_trans ?_ (dvd_prod_of_mem (fun a => ∑ i ∈ range (m.factorization a + 1), a^i) hp)
  rw [h2,show (∑ i ∈ range (2+1), p^i) = phi p by simp [sum_range_succ,phi]; ring]

theorem paid_balance (d : Seed j n r s) (a : Completion n m) :
    sig m = r*(m/s) := by
  apply Nat.mul_left_cancel d.hs
  rw [complete_eq d a,← mul_assoc,mul_comm s, mul_assoc,Nat.mul_div_cancel' (s_dvd d a)]

theorem receiver (d : Seed j n r s) (hd : CloseSeed j n) (a : Completion n m)
    (hq : q.Prime) (hqm : q ∣ m/s) (hh : q ∣ phi p) :
    q ∈ m.primeFactors ∧ q % 3 = 1 ∧ s.factorization q < m.factorization q ∧
      4 ≤ m.factorization q := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hq,hqm.trans (Nat.div_dvd_of_dvd (s_dvd d a)),a.pos.ne'⟩
  have h5 := prime_bound d hd a hmem
  have h3 := hit_three (p := p) hq (by omega) hh
  have hm : q % 3 = 1 := by
    have h0 : ¬3 ∣ q := fun hh => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hh
      omega
    by_contra bad
    have he : q % 3 = 2 := by omega
    have hmod : (q^2+q+1) % 3 = 1 := by
      rw [Nat.add_mod,Nat.add_mod (q^2) q,Nat.pow_mod,he]
    omega
  have hval : s.factorization q < m.factorization q := by
    have hn : 0 < m/s := Nat.div_pos (Nat.le_of_dvd a.pos (s_dvd d a)) d.hs
    have hpos := hq.factorization_pos_of_dvd hn.ne' hqm
    rw [Nat.factorization_div (s_dvd d a),Finsupp.tsub_apply] at hpos
    omega
  refine ⟨hmem,hm,hval,?_⟩
  by_contra! bad
  obtain ⟨k,hk⟩ := a.even q
  have he : m.factorization q = 2 := by omega
  have ht : 3 ∣ sig m := h3.trans (square_input hmem he)
  rw [paid_balance d a] at ht
  rcases Nat.prime_three.dvd_mul.mp ht with h|h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three d.hr).mp h
    have := d.hjr
    have := d.hj
    omega
  · have hh := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h.trans
      (Nat.div_dvd_of_dvd (s_dvd d a)),a.pos.ne'⟩
    have := prime_bound d hd a hh
    omega

/-- A raised old exponent can be forced to receive a cubic edge from a fresh
prime. The first branch allows a fresh prime with exponent at least four. -/
theorem overflow (d : Seed j n r s) (hd : CloseSeed j n) (room : Room j r s)
    (a : Completion n m) (hj : 24 ≤ j) (hr : (48*j)^2 ≤ r) :
    (∃ p ∈ freshSet s m, 4 ≤ m.factorization p) ∨
    ∃ p ∈ freshSet s m, m.factorization p = 2 ∧
      ∃ q ∈ s.primeFactors, q % 3 = 1 ∧ q ∣ phi p ∧
        s.factorization q < m.factorization q ∧ 4 ≤ m.factorization q := by
  by_contra! bad
  have hlow (p : ℕ) (hp : p ∈ freshSet s m) : m.factorization p = 2 := by
    have hmem := (mem_sdiff.mp hp).1
    have hpos := (Nat.prime_of_mem_primeFactors hmem).factorization_pos_of_dvd
      a.pos.ne' (Nat.dvd_of_mem_primeFactors hmem)
    have hlt := bad.1 p hp
    obtain ⟨k,hk⟩ := a.even p
    omega
  have hforced (p : ℕ) (hp : p ∈ freshSet s m) : phi p = r := by
    have hmem := (mem_sdiff.mp hp).1
    have hphi := square_input hmem (hlow p hp)
    rw [paid_balance d a] at hphi
    have hcop : (phi p).Coprime (m/s) := by
      apply Nat.coprime_of_dvd
      intro q hq hh hqm
      obtain ⟨hmem',hmod,hval,h4⟩ := receiver d hd a hq hqm hh
      by_cases hqs : q ∈ s.primeFactors
      · exact (not_lt_of_ge h4) (bad.2 p hp (hlow p hp) q hqs hmod hh hval)
      · exact (not_lt_of_ge h4) (bad.1 q (mem_sdiff.mpr ⟨hmem',hqs⟩))
    apply (d.hr.eq_one_or_self_of_dvd _ (hcop.dvd_of_dvd_mul_right hphi)).resolve_left
    have := (Nat.prime_of_mem_primeFactors hmem).pos
    unfold phi
    omega
  obtain ⟨p,hp⟩ := fresh_needed d hd room a (by omega)
  have he : freshSet s m = {p} := eq_singleton_iff_unique_mem.mpr
    ⟨hp,fun q hq => phi_inj ((hforced q hq).trans (hforced p hp).symm)⟩
  have hmass := mass_large d hd room a hj
  rw [he,mass,sum_singleton] at hmass
  have hp0 := (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos
  have hlt : p < 48*j := by
    by_contra! hle
    have hj0 : 0 < j := by omega
    exact (not_le_of_gt hmass) (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle))
  have hsq := Nat.pow_le_pow_left (show p+1 ≤ 48*j from hlt) 2
  have hx := hforced p hp
  unfold phi at hx
  nlinarith only [hsq,hx,hr,hp0]

theorem of_square {u : ℕ} (hu : 0 < u) (hcop : n.Coprime u)
    (hperfect : (n*u^2).Perfect) : Completion n (u^2) := by
  refine ⟨by positivity,hcop.pow_right 2,?_,hperfect⟩
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,two_mul]
  exact ⟨_,rfl⟩

/-- Under the exponent pattern of the constructed seeds, an old receiver
must be raised strictly past the minimal square multiple. -/
theorem raised_past_cover {u : ℕ} (d : Seed j n r s) (hd : CloseSeed j n)
    (room : Room j r s) (t : Thin s) (hj : 24 ≤ j) (hr : (48*j)^2 ≤ r)
    (hu : 0 < u) (hcop : n.Coprime u) (hperfect : (n*u^2).Perfect) :
    (∃ p ∈ freshSet s (u^2), 4 ≤ (u^2).factorization p) ∨
    ∃ p ∈ freshSet s (u^2), (u^2).factorization p = 2 ∧
      ∃ q ∈ s.primeFactors, q % 3 = 1 ∧ q ∣ phi p ∧
        (sqCover s).factorization q < (u^2).factorization q ∧ 4 ≤ (u^2).factorization q := by
  rcases overflow d hd room (of_square hu hcop hperfect) hj hr with h|h
  · exact Or.inl h
  obtain ⟨p,hp,he,q,hq,hmod,hdiv,hv,h4⟩ := h
  refine Or.inr ⟨p,hp,he,q,hq,hmod,hdiv,?_,h4⟩
  rw [cover_val hq]
  by_cases ho : Odd (s.factorization q)
  · have := t q hq ho
    omega
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp ho
  omega

end
end RedAMulti

