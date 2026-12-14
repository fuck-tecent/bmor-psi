import Mathlib.Tactic

theorem Conjectures.Goldbach.RedWeakChenFixedPrimeLabelCrtProgression : (∀ S : Finset ℕ, (∀ r ∈ S, Nat.Prime r) →
  ∃ A M : ℕ, 0 < A ∧ 0 < M ∧ Even A ∧ Even M ∧ ∀ k : ℕ,
    ∀ r ∈ S, r ∣ A+k*M ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ A+k*M=p+r*q) := by
  classical
  intro S hS
  let B := 6 * S.prod id
  let u := fun r => 6 * (S.erase r).prod id
  let d := fun r => u r - 1
  let T := S.prod d
  have hprod (s : Finset ℕ) (hs : s ⊆ S) : 0 < s.prod id :=
    Finset.prod_pos fun p hp => (hS p (hs hp)).pos
  have hu (r : ℕ) : 5 < u r := by
    have h := hprod (S.erase r) (Finset.erase_subset _ _)
    dsimp [u]
    omega
  have hd (r : ℕ) : 1 < d r := by have := hu r; dsimp [d]; omega
  have ht : 0 < T := Finset.prod_pos fun r _ => Nat.zero_lt_one.trans (hd r)
  have hb : 0 < B := Nat.mul_pos (by decide) (hprod S (by rfl))
  have hev : Even B := Even.mul_right (by decide : Even 6) _
  refine ⟨B*(1+T), B*T, Nat.mul_pos hb (by omega), Nat.mul_pos hb ht,
    hev.mul_right _, hev.mul_right _, ?_⟩
  intro k r hr
  have hb' : B = r * u r := by
    dsimp [B,u]
    rw [← Finset.mul_prod_erase S id hr]
    simp only [id_eq]
    ring
  let v := (k+1)*T
  have hv : 0 < v := Nat.mul_pos (by omega) ht
  have hn : B*(1+T)+k*(B*T) = r*(u r*(1+v)) := by rw [hb']; dsimp [v]; ring
  rw [hn]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rintro ⟨p,q,hp,hq,he⟩
  have hdiv : r ∣ p := (Nat.dvd_add_iff_left (dvd_mul_right r q)).mpr (he ▸ dvd_mul_right r _)
  have hpr := (Nat.dvd_prime hp).mp hdiv
  have eqrp : r = p := hpr.resolve_left (hS r hr).ne_one
  subst p
  have eq : u r*(1+v) = 1+q := by
    apply Nat.eq_of_mul_eq_mul_left (hS r hr).pos
    simpa [Nat.mul_add] using he
  obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem d hr
  have hdv : u r = d r + 1 := by have := hu r; dsimp [d]; omega
  have hvw : v = d r * ((k+1)*w) := by dsimp [v,T]; rw [hw]; ring
  have eq' : q = d r * (1 + u r*((k+1)*w)) := by
    rw [Nat.mul_add, Nat.mul_one, hvw] at eq
    rw [Nat.mul_add, Nat.mul_one]
    nlinarith only [eq,hdv, Nat.mul_assoc (d r) (u r) ((k+1)*w), Nat.mul_comm (d r) (u r)]
  have hqd := (Nat.dvd_prime hq).mp (show d r ∣ q from ⟨_,eq'⟩)
  have hlt : d r < q := by nlinarith [eq, hdv, Nat.mul_le_mul_left (u r) (show 1 ≤ v by omega)]
  have := hd r
  omega
