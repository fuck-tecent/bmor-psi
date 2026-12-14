import Mathlib

theorem Conjectures.PrimeCertificateComplexity.CmRadicalInterface : (by
  classical
  exact
    ∀ p t D v : ℕ, p.Prime → Odd p → 0 < t → 0 < D → 0 < v →
     ¬ p ∣ t*D*v → t^2+D*v^2=4*p →
     let g := Nat.gcd (t^2) (D*v^2)
     let x := t^2/g
     let y := (D*v^2)/g
     let z := (4*p)/g
     x.Coprime y ∧ x+y=z ∧ p ∣ z ∧ z ≤ 4*p ∧
     z ≤ 4*(x*y*z).primeFactors.prod id) := by
  classical
  intro p t D v hp _ ht hD hv havoid heq g x y z
  have ha : 0 < t ^ 2 := pow_pos ht _
  have hb : 0 < D * v ^ 2 := mul_pos hD (pow_pos hv _)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hga : g ∣ t ^ 2 := Nat.gcd_dvd_left _ _
  have hgb : g ∣ D * v ^ 2 := Nat.gcd_dvd_right _ _
  have hgc : g ∣ 4 * p := heq ▸ Nat.dvd_add hga hgb
  have hx : g * x = t ^ 2 := Nat.mul_div_cancel' hga
  have hy : g * y = D * v ^ 2 := Nat.mul_div_cancel' hgb
  have hz : g * z = 4 * p := Nat.mul_div_cancel' hgc
  have hcoprime : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg
  have hadd : x + y = z := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.mul_add, hx, hy, hz, heq]
  have hpg : ¬ p ∣ g := by
    intro h
    have hpt : p ∣ t := hp.dvd_of_dvd_pow (h.trans hga)
    exact havoid (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpt D) v)
  have hpz : p ∣ z := by
    have h : p ∣ g * z := by
      rw [hz]
      exact dvd_mul_left p 4
    exact (hp.dvd_mul.mp h).resolve_left hpg
  have hzle : z ≤ 4 * p := Nat.div_le_self _ _
  have hxpos : 0 < x := Nat.div_pos (Nat.le_of_dvd ha hga) hg
  have hypos : 0 < y := Nat.div_pos (Nat.le_of_dvd hb hgb) hg
  have hzpos : 0 < z := by omega
  have hmem : p ∈ (x * y * z).primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨hp, dvd_mul_of_dvd_right hpz _, (mul_pos (mul_pos hxpos hypos) hzpos).ne'⟩
  have hrad : p ≤ (x * y * z).primeFactors.prod id := by
    apply Nat.le_of_dvd
    · exact Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
    · exact Finset.dvd_prod_of_mem id hmem
  exact ⟨hcoprime, hadd, hpz, hzle, hzle.trans (Nat.mul_le_mul_left 4 hrad)⟩
