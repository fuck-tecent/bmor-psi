import Mathlib

lemma blockDet (A b x y z u v w : ℤ) (N : ℕ)
    (hb : 5 ≤ b) (ho : b % 2 = 1) (hn : (N : ℤ) = b^2 + 2)
    (ha : 4 * (N : ℤ) ≤ A) (hf : (N.factorial : ℤ) ∣ A)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hv : 0 < v)
    (sx : x + u = A) (sy : y + v = b) (sz : z + w = A)
    (ht : x*z-y^2 = 2) (hp : (u*w-v^2).natAbs.Prime) : False := by
  let q := x*z-v^2
  have hq : q = 2 + b*(y-v) := by unfold q; rw [← sy]; nlinarith
  have lo : 2 < q.natAbs := by
    rcases lt_or_gt_of_ne (show y ≠ v by omega) with h|h
    · have := mul_le_mul_of_nonneg_left (show y-v ≤ -1 by omega) (show 0 ≤ b by omega)
      omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ y-v by omega) (show 0 ≤ b by omega)
      omega
  have yy : y^2 ≤ b^2 := by nlinarith
  have vv : v^2 ≤ b^2 := by nlinarith
  have hi : q.natAbs ≤ N := by
    have h1 := sq_nonneg v
    have h2 := sq_nonneg y
    have h3 : -(N:ℤ) ≤ q ∧ q ≤ (N:ℤ) := by unfold q; constructor <;> linarith
    omega
  have hd : q ∣ A := by
    apply dvd_trans _ hf
    apply Int.natAbs_dvd_natAbs.mp
    simpa using Nat.dvd_factorial (by omega : 0 < q.natAbs) hi
  have hd' : q ∣ u*w-v^2 := by
    rw [show u*w-v^2 = q + A*(A-x-z) by unfold q; rw [show u = A-x by omega, show w = A-z by omega]; ring]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_left hd _)
  have xx : x ≤ x*z := by nlinarith
  have zz : z ≤ x*z := by nlinarith
  have hh := mul_le_mul (show 3*(N:ℤ) ≤ u by omega) (show 3*(N:ℤ) ≤ w by omega) (by omega) (by omega)
  have hu : (N : ℤ) < u*w-v^2 := by nlinarith
  have := hp.eq_one_or_self_of_dvd _ (Int.natAbs_dvd_natAbs.mpr hd')
  omega


theorem Conjectures.Cuts.Refutea655ca55924f527e5a495559 : ¬ (by
  classical
  exact ∃ M₀ : ℕ, ∀ a b d : ℤ,
    (M₀ : ℤ) ≤ a → (M₀ : ℤ) ≤ b → (M₀ : ℤ) ≤ d →
    2 * b ^ 2 ≤ a * d →
    ∃ a₁ b₁ d₁ a₂ b₂ d₂ : ℤ,
      0 < a₁ ∧ 0 < b₁ ∧ 0 < d₁ ∧ 0 < a₂ ∧ 0 < b₂ ∧ 0 < d₂ ∧
      0 < a₁ * d₁ - b₁ ^ 2 ∧ (a₁ * d₁ - b₁ ^ 2).natAbs.Prime ∧
      0 < a₂ * d₂ - b₂ ^ 2 ∧ (a₂ * d₂ - b₂ ^ 2).natAbs.Prime ∧
      a₁ + a₂ = a ∧ b₁ + b₂ = b ∧ d₁ + d₂ = d) := by
  rintro ⟨m, H⟩
  let b : ℤ := 2*m+5
  let N := (b^2+2).toNat
  let k : ℤ := 2*N*N.factorial
  let A := 2*k
  have hb : 5 ≤ b := by unfold b; omega
  have ho : b % 2 = 1 := by unfold b; omega
  have hn : (N : ℤ) = b^2+2 := Int.toNat_of_nonneg (by positivity)
  have ha : 4*(N:ℤ) ≤ A := by
    have h : (1:ℤ) ≤ N.factorial := by exact_mod_cast Nat.factorial_pos N
    unfold A k
    nlinarith
  have hf : (N.factorial : ℤ) ∣ A := by unfold A k; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hm : (m:ℤ) ≤ b := by unfold b; omega
  have ma : (m:ℤ) ≤ A := by nlinarith
  obtain ⟨x,y,z,u,v,w,hx,hy,hz,hu,hv,hw,ht,hp,hs,hr,sx,sy,sz⟩ :=
    H A b A ma hm ma (by nlinarith)
  have par : x*z-y^2 - (u*w-v^2) = 2*(k*(x+z-2*k) + (m+2-y)*b + m + 2) + 1 := by
    rw [show u = 2*k-x by unfold A at sx; omega, show w = 2*k-z by unfold A at sz; omega,
      show v = b-y by omega]
    unfold b
    ring
  have alt : x*z-y^2 = 2 ∨ u*w-v^2 = 2 := by
    have := hp.eq_two_or_odd
    have := hr.eq_two_or_odd
    omega
  rcases alt with h|h
  · exact blockDet A b x y z u v w N hb ho hn ha hf hx hy hz hv sx sy sz h hr
  · exact blockDet A b u v w x y z N hb ho hn ha hf hu hv hw hy (by omega) (by omega) (by omega) h hp

