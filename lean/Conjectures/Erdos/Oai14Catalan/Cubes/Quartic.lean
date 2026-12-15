import Conjectures.Erdos.Oai14Catalan.Cubes.Factor

namespace CatalanCubes

theorem fourth_co {r t : ℕ} (co : (r^4).Coprime (3*t^4)) :
    r.Coprime t ∧ ¬3 ∣ r := by
  constructor
  · apply Nat.coprime_of_dvd
    intro p pr dr dt
    have rr : p ∣ r^4 := dvd_pow dr (by decide : 4 ≠ 0)
    have tt : p ∣ t^4 := dvd_pow dt (by decide : 4 ≠ 0)
    exact absurd_common co pr rr (dvd_mul_of_dvd_right tt 3)
  · intro h
    exact absurd_common co Nat.prime_three (dvd_pow h (by decide : 4 ≠ 0)) (dvd_mul_right _ _)

theorem first_turn {w c : ℕ} {s u : ℤ} (co : w.Coprime c) (nd : ¬ 3 ∣ w)
    (hc : 0 < c) (hp : 0 < u)
    (eq : u^2-((w:ℤ)^2 + 6*s*c^2)^2 = 12*(c:ℤ)^4) :
    ∃ d e : ℕ, c = d*e ∧ d.Coprime e ∧ ¬3 ∣ d ∧
    (w:ℤ)^2 = (d:ℤ)^4 - 6*s*d^2*e^2 - 3*e^4 := by
  obtain ⟨A,B,_,hd,hm⟩ := int_factors hc hp eq
  have cab : A.Coprime B := by
    apply pair_coprime co nd hm (k := -1) (r := 2*s)
    linear_combination -hd
  obtain ⟨d,e,h,de⟩ := split_power cab hm
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [h1,h2] at cab hd
    obtain ⟨cd,d3⟩ := fourth_co cab
    refine ⟨d,e,de,cd,d3,?_⟩
    rw [de] at hd
    push_cast at hd
    linear_combination hd
  · rw [h1,h2] at hd
    push_cast at hd
    exfalso
    apply not_other (e := d) nd (k := (e:ℤ)^4 - 2*s*c^2)
    linear_combination hd


theorem second_turn {d e w : ℕ} {s : ℤ} (sg : s^2 = 1)
    (co : d.Coprime e) (nd : ¬3 ∣ d) (he : 0 < e)
    (eq : (w:ℤ)^2 = (d:ℤ)^4 - 6*s*d^2*e^2 - 3*e^4) :
    ∃ r t : ℕ, e = r*t ∧ r.Coprime t ∧ ¬3 ∣ r ∧
    (d:ℤ)^2 = (r:ℤ)^4 + 3*s*r^2*t^2 + 3*t^4 := by
  let u := (d:ℤ)^2 - 3*s*e^2
  have h : u^2-(w:ℤ)^2 = 12*(e:ℤ)^4 := by
    dsimp [u]
    linear_combination -eq + 9*(e:ℤ)^4*sg
  have up : 0 < u := by
    have s1 : s ≤ 1 := by nlinarith
    have lo : -3*(e:ℤ)^2 ≤ u := by
      dsimp [u]
      nlinarith [mul_nonneg (sub_nonneg.mpr s1) (sq_nonneg (e:ℤ))]
    by_contra! h0
    have l := mul_nonpos_of_nonpos_of_nonneg h0 (sub_nonneg.mpr lo)
    have l' := mul_nonpos_of_nonpos_of_nonneg
      (show -3*(e:ℤ)^2 ≤ 0 by nlinarith) (sub_nonneg.mpr lo)
    have ep : 0 < (e:ℤ)^4 := by positivity
    nlinarith [sq_nonneg (w:ℤ)]
  obtain ⟨A,B,hs,_,hm⟩ := int_factors he up h
  have cab : A.Coprime B := by
    apply pair_coprime co nd hm (k := 1) (r := -s)
    dsimp [u] at hs
    linear_combination -hs
  obtain ⟨r,t,h2,rt⟩ := split_power cab hm
  have cf : (r^4).Coprime (3*t^4) ∧ (d:ℤ)^2 - 3*s*e^2 = (r:ℤ)^4 + 3*t^4 := by
    dsimp [u] at hs
    rcases h2 with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h1,h2] at cab hs
      push_cast at hs
      exact ⟨cab,hs⟩
    · rw [h1,h2] at cab hs
      push_cast at hs
      exact ⟨cab.symm, hs.trans (add_comm _ _)⟩
  obtain ⟨cr,r3⟩ := fourth_co cf.1
  refine ⟨r,t,rt,cr,r3,?_⟩
  have c := cf.2
  rw [rt] at c
  push_cast at c
  linear_combination c

theorem normalize {a b : ℕ} {s C : ℤ} (sg : s^2 = 1)
    (co : a.Coprime b) (nd : ¬3 ∣ a) (bp : 0 < b) (cp : 0 < C)
    (eq : C^2 = (a:ℤ)^4 + 3*s*a^2*b^2 + 3*b^4) :
    ∃ (w c : ℕ) (u : ℤ), w.Coprime c ∧ ¬3 ∣ w ∧ 0 < c ∧ 0 < u ∧
      (w = a ∧ b = 2*c ∨ w = 2*a ∧ b = c) ∧
      u^2 - ((w:ℤ)^2 + 6*s*c^2)^2 = 12*(c:ℤ)^4 := by
  by_cases hb : 2 ∣ b
  · obtain ⟨c,bc⟩ := hb
    have ww : a.Coprime c := by
      apply Nat.coprime_of_dvd
      intro p pr pa pc
      exact absurd_common co pr pa (by rw [bc]; exact dvd_mul_of_dvd_right pc _)
    refine ⟨a,c,C,ww,nd,by omega,cp,Or.inl ⟨rfl,bc⟩,?_⟩
    rw [bc] at eq
    push_cast at eq
    linear_combination eq - 36*(c:ℤ)^4*sg
  · have ww : (2*a).Coprime b := by
      apply Nat.coprime_of_dvd
      intro p pr pa pb
      rcases pr.dvd_mul.mp pa with h|h
      · have e : p = 2 := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h
        exact hb (e ▸ pb)
      · exact absurd_common co pr h pb
    have not3 : ¬3 ∣ 2*a := by
      intro h
      rcases Nat.prime_three.dvd_mul.mp h with h|h
      · omega
      · exact nd h
    refine ⟨2*a,b,4*C,ww,not3,bp,by positivity,Or.inr ⟨rfl,rfl⟩,?_⟩
    push_cast
    linear_combination 16*eq - 36*(b:ℤ)^4*sg

theorem self_case {t : ℕ} {s : ℤ} (sg : s^2 = 1) (ht : 0 < t)
    (eq : 1 = 1 + 3*s*(t:ℤ)^2 + 3*(t:ℤ)^4) :
    s = -1 ∧ t = 1 := by
  have f : ((t:ℤ)^2+s)*(t:ℤ)^2 = 0 := by nlinarith
  have ts : (t:ℤ)^2+s = 0 := (mul_eq_zero.mp f).resolve_right (by positivity)
  have t1 : 1 ≤ (t:ℤ) := by omega
  have se : s = -1 := by nlinarith
  have te : (t:ℤ) = 1 := by nlinarith
  exact ⟨se,by omega⟩


theorem quartic {a b : ℕ} {s C : ℤ} (sg : s^2 = 1)
    (co : a.Coprime b) (nd : ¬3 ∣ a) (bp : 0 < b) (cp : 0 < C)
    (eq : C^2 = (a:ℤ)^4 + 3*s*a^2*b^2 + 3*b^4) :
    s = -1 ∧ a = 1 ∧ b = 1 := by
  induction b using Nat.strong_induction_on generalizing a C with
  | ind b ih =>
    obtain ⟨w,c,u,wc,w3,hc,hu,pair,q⟩ := normalize sg co nd bp cp eq
    obtain ⟨d,e,de,cd,d3,h1⟩ := first_turn wc w3 hc hu q
    have hd : 0 < d := Nat.pos_of_dvd_of_pos (by rw [de]; exact dvd_mul_right _ _) hc
    have he : 0 < e := Nat.pos_of_dvd_of_pos (by rw [de]; exact dvd_mul_left _ _) hc
    obtain ⟨r,t,rt,cr,r3,h2⟩ := second_turn sg cd d3 he h1
    have hr : 0 < r := Nat.pos_of_dvd_of_pos (by rw [rt]; exact dvd_mul_right _ _) he
    have ht : 0 < t := Nat.pos_of_dvd_of_pos (by rw [rt]; exact dvd_mul_left _ _) he
    have ec : e ≤ c := Nat.le_of_dvd hc (by rw [de]; exact dvd_mul_left _ _)
    have te : t ≤ e := Nat.le_of_dvd he (by rw [rt]; exact dvd_mul_left _ _)
    have cb : c ≤ b := by omega
    have finals : s = -1 ∧ r = 1 ∧ t = 1 := by
      by_cases lt : t < b
      · exact ih t lt (a := r) (C := (d:ℤ)) cr r3 ht (by exact_mod_cast hd) h2
      · have ed : d = 1 := by
          apply Nat.eq_of_mul_eq_mul_left he
          rw [mul_comm e d, mul_one]
          omega
        have er : r = 1 := by
          apply Nat.eq_of_mul_eq_mul_left ht
          rw [mul_comm t r, mul_one]
          omega
        rw [ed,er] at h2
        norm_num at h2
        obtain ⟨se,et⟩ := self_case sg ht (by linarith [h2])
        exact ⟨se,er,et⟩
    obtain ⟨se,er,et⟩ := finals
    rw [se,er,et] at h2
    norm_num at h2
    have ed : d = 1 := by
      have dz : (d:ℤ) = 1 := by nlinarith [show (1:ℤ) ≤ d by omega]
      omega
    have ee : e = 1 := by rw [rt,er,et]
    rw [ed,ee,se] at h1
    norm_num at h1
    have ew : w = 2 := by
      have wz : (w:ℤ) = 2 := by nlinarith [show (0:ℤ) ≤ w by omega]
      omega
    have ec1 : c = 1 := by rw [de,ed,ee]
    rcases pair with ⟨e1,e2⟩|⟨e1,e2⟩
    · exfalso
      exact absurd_common co Nat.prime_two (by omega) (by omega)
    · exact ⟨se,by omega,by omega⟩

end CatalanCubes
