import Mathlib

namespace PortFrob

open Polynomial

noncomputable section

abbrev R := Polynomial (ZMod 2)

lemma two_zero : (2 : R) = 0 := by
  have h : ((2 : ℕ) : R) = 0 := CharP.cast_eq_zero R 2
  exact_mod_cast h

lemma sq_eq (c d : R) (h : c ^ 2 = X * d ^ 2) : c = 0 ∧ d = 0 := by
  by_cases hd : d = 0
  · rw [hd] at h
    simp at h
    exact ⟨h, hd⟩
  · exfalso
    have hc : c ≠ 0 := by
      intro hc
      rw [hc] at h
      simp at h
      exact hd h
    have h1 := congrArg natDegree h
    rw [natDegree_pow, natDegree_X_mul (pow_ne_zero 2 hd), natDegree_pow] at h1
    omega

lemma maps (m : ℕ) (a b : R) (ha : a.Monic) (ham : a.natDegree = m) (hb : b.degree < m)
    (hm : 1 ≤ m) : (a ^ 2 + X * b ^ 2).Monic ∧ (a ^ 2 + X * b ^ 2).natDegree = 2 * m := by
  have ha2 : (a ^ 2).Monic := ha.pow 2
  have hn : (a ^ 2).natDegree = 2 * m := by rw [ha.natDegree_pow, ham]
  have hlt : (X * b ^ 2).degree < (a ^ 2).degree := by
    by_cases hb0 : b = 0
    · rw [hb0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, degree_zero]
      rw [degree_eq_natDegree ha2.ne_zero]
      exact WithBot.bot_lt_coe _
    · apply degree_lt_degree
      rw [natDegree_X_mul (pow_ne_zero 2 hb0), natDegree_pow, hn]
      have : b.natDegree < m := (natDegree_lt_iff_degree_lt hb0).mpr hb
      omega
  exact ⟨ha2.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, hn]⟩

lemma sq_expand (a : R) : a ^ 2 = expand (ZMod 2) 2 a := (ZMod.expand_card a).symm

lemma decomp (f : R) :
    f = (contract 2 f) ^ 2 + X * (contract 2 (divX f)) ^ 2 := by
  rw [sq_expand, sq_expand]
  ext n
  rw [coeff_add, coeff_expand (by norm_num)]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [if_pos (dvd_mul_right 2 k), Nat.mul_div_cancel_left k (by norm_num),
      coeff_contract (by norm_num), mul_comm k 2]
    rcases k with _ | k
    · simp
    · have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [e, coeff_X_mul, coeff_expand (by norm_num), if_neg (by omega), add_zero]
  · rw [if_neg (by omega), zero_add, coeff_X_mul, coeff_expand (by norm_num),
      if_pos (dvd_mul_right 2 k), Nat.mul_div_cancel_left k (by norm_num),
      coeff_contract (by norm_num), coeff_divX, mul_comm k 2]

lemma contract_le (f : R) (m : ℕ) (hfd : f.natDegree = 2 * m) :
    (contract 2 f).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_contract (by norm_num)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma contract_top (f : R) (m : ℕ) (hf : f.Monic) (hfd : f.natDegree = 2 * m) :
    (contract 2 f).coeff m = 1 := by
  rw [coeff_contract (by norm_num)]
  have := hf.coeff_natDegree
  rw [hfd, mul_comm] at this
  exact this

end

end PortFrob

theorem Conjectures.Goldbach.PortCharTwoMonicFrobeniusBijection : (by
  classical
  exact
    ∀ m : ℕ, 1 ≤ m →
      let monicDeg : ℕ → Set (Polynomial (ZMod 2)) := fun j =>
        {f | f.Monic ∧ f.natDegree = j}
      let input : Set (Polynomial (ZMod 2) × Polynomial (ZMod 2)) :=
        (monicDeg m).prod {g | g ∈ Polynomial.degreeLT (ZMod 2) m}
      Set.BijOn (fun p : Polynomial (ZMod 2) × Polynomial (ZMod 2) =>
        p.1^2 + Polynomial.X * p.2^2) input (monicDeg (2*m))) := by
  intro m hm monicDeg input
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨⟨ha, ham⟩, hb⟩
    exact PortFrob.maps m a b ha ham (Polynomial.mem_degreeLT.mp hb) hm
  · rintro ⟨a, b⟩ ⟨⟨_, _⟩, _⟩ ⟨a', b'⟩ ⟨⟨_, _⟩, _⟩ h
    have h' : a ^ 2 + Polynomial.X * b ^ 2 = a' ^ 2 + Polynomial.X * b' ^ 2 := h
    have hcd : (a + a') ^ 2 = Polynomial.X * (b + b') ^ 2 := by
      linear_combination h' + (a * a' + a' ^ 2 - Polynomial.X * b ^ 2
        - Polynomial.X * b * b') * PortFrob.two_zero
    obtain ⟨hc, hd⟩ := PortFrob.sq_eq _ _ hcd
    have e1 : a = a' := by linear_combination hc - a' * PortFrob.two_zero
    have e2 : b = b' := by linear_combination hd - b' * PortFrob.two_zero
    rw [e1, e2]
  · intro f ⟨hf, hfd⟩
    refine ⟨(Polynomial.contract 2 f, Polynomial.contract 2 (Polynomial.divX f)), ⟨⟨?_, ?_⟩, ?_⟩,
      (PortFrob.decomp f).symm⟩
    · exact Polynomial.monic_of_natDegree_le_of_coeff_eq_one m (PortFrob.contract_le f m hfd)
        (PortFrob.contract_top f m hf hfd)
    · refine le_antisymm (PortFrob.contract_le f m hfd) ?_
      apply Polynomial.le_natDegree_of_ne_zero
      rw [PortFrob.contract_top f m hf hfd]
      exact one_ne_zero
    · show Polynomial.contract 2 (Polynomial.divX f) ∈ Polynomial.degreeLT (ZMod 2) m
      rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      rw [Polynomial.coeff_contract (by norm_num), Polynomial.coeff_divX]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
