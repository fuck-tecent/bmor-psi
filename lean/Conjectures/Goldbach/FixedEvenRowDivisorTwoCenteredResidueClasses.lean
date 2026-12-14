import Mathlib

private theorem row_class (a b j E N : ℤ) (ha : a ≠ 0) (_hj : j ≠ 0)
    (hcop : IsCoprime (b*j) E) :
    ∃ μ : ℤ, ∀ v : ℤ,
      ((a*j) ∣ v-N ∧ (a*E) ∣ b*v - N*(b-a)) ↔ (a*j*E) ∣ v-μ := by
  obtain ⟨u,w,huw⟩ := hcop
  let k := -u * N
  let μ := N + a*j*k
  have hk : E ∣ N + b*j*k := by
    refine ⟨w*N, ?_⟩
    dsimp [k]
    linear_combination -N*huw
  refine ⟨μ, fun v => ?_⟩
  constructor
  · rintro ⟨⟨z,hz⟩,⟨t,ht⟩⟩
    have hv : v = N+a*j*z := by linarith
    have hz' : E ∣ N + b*j*z := by
      refine ⟨t, ?_⟩
      apply mul_left_cancel₀ ha
      rw [hv] at ht
      linear_combination ht
    have hd := dvd_sub hz' hk
    have hd' : E ∣ (b*j)*(z-k) := by
      convert hd using 1; ring
    have he : E ∣ z-k := by
      obtain ⟨y,hy⟩ := hd'
      refine ⟨u*y+w*(z-k), ?_⟩
      linear_combination -(z-k)*huw + u*hy
    obtain ⟨m,hm⟩ := he
    refine ⟨m, ?_⟩
    dsimp [μ]
    rw [hv]
    linear_combination (a*j)*hm
  · rintro ⟨m,hm⟩
    have hv : v = N + a*j*(k+E*m) := by
      dsimp [μ] at hm
      linear_combination hm
    constructor
    · refine ⟨k+E*m, ?_⟩
      rw [hv]; ring
    · obtain ⟨t,ht⟩ := hk
      refine ⟨t+b*j*m, ?_⟩
      rw [hv]
      linear_combination a*ht

private theorem row_param (a b D j e N v : ℤ) (ha : a ≠ 0) :
    ((a*j) ∣ v-N ∧ (a*(D*e)) ∣ b*v-N*(b-a)) ↔
    ∃ r : ℤ, v = N-a*r ∧ j ∣ r ∧ (D*e) ∣ N-b*r := by
  constructor
  · rintro ⟨⟨z,hz⟩,⟨t,ht⟩⟩
    have hv : v=N-a*(-j*z) := by linear_combination hz
    refine ⟨-j*z,hv,⟨-z,by ring⟩,⟨t,?_⟩⟩
    apply mul_left_cancel₀ ha
    rw [hv] at ht
    linear_combination ht
  · rintro ⟨r,hv,⟨z,hz⟩,⟨t,ht⟩⟩
    refine ⟨⟨-z,?_⟩,⟨t,?_⟩⟩
    · rw [hv,hz]; ring
    · rw [hv]; linear_combination a*ht

theorem Conjectures.Goldbach.FixedEvenRowDivisorTwoCenteredResidueClasses : (by
  classical
  exact ∀ (a b D j s : ℕ) (N : ℤ),
    0 < a → 0 < b → 0 < D → 0 < j → 0 < s → Nat.Coprime (b*j) (D*s) →
    let A := N*((b : ℤ)-a)
    let T := fun (e : ℕ) (v : ℤ) =>
      (↑(a*j) : ℤ) ∣ v-N ∧ (↑(a*D*e) : ℤ) ∣ (b : ℤ)*v-A
    ∃ μ ν : ℤ, (↑(a*j*D) : ℤ) ∣ ν-μ ∧
      (∀ v : ℤ, (T 1 v ↔ (↑(a*j*D) : ℤ) ∣ v-μ) ∧
        (T s v ↔ (↑(a*j*D*s) : ℤ) ∣ v-ν)) ∧
      ∀ (e : ℕ) (v : ℤ), (T e v ↔
        ∃ r : ℤ, v=N-(a : ℤ)*r ∧ (j : ℤ) ∣ r ∧ (↑(D*e) : ℤ) ∣ N-(b : ℤ)*r)) := by
  classical
  intro a b D j s N ha hb hD hj hs hc A T
  have ha' : (a:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have hj' : (j:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hj)
  have E : ∀ (u : ℕ), (b*j).Coprime u → IsCoprime ((b:ℤ)*j) (u:ℤ) := by
    intro u h
    refine ⟨Nat.gcdA (b*j) u, Nat.gcdB (b*j) u, ?_⟩
    have h' := Nat.gcd_eq_gcd_ab (b*j) u
    rw [h.gcd_eq_one] at h'
    push_cast at h'
    linear_combination -h'
  obtain ⟨μ,hμ⟩ := row_class a b j D N ha' hj'
    (E D (hc.of_dvd_right (dvd_mul_right D s)))
  obtain ⟨ν,hν⟩ := row_class a b j ((D:ℤ)*s) N ha' hj'
    (by simpa [Nat.cast_mul] using E (D*s) hc)
  have μspec (v : ℤ) : T 1 v ↔ (↑(a*j*D):ℤ) ∣ v-μ := by
    simpa [T,A,Nat.cast_mul] using hμ v
  have νspec (v : ℤ) : T s v ↔ (↑(a*j*D*s):ℤ) ∣ v-ν := by
    simpa [T,A,Nat.cast_mul,mul_assoc] using hν v
  have hv := (νspec ν).2 (by simp)
  have hv1 : T 1 ν := by
    change (↑(a*j):ℤ) ∣ ν-N ∧ (↑(a*D*s):ℤ) ∣ (b:ℤ)*ν-A at hv
    change (↑(a*j):ℤ) ∣ ν-N ∧ (↑(a*D*1):ℤ) ∣ (b:ℤ)*ν-A
    exact ⟨hv.1, (by simp : (↑(a*D*1):ℤ) ∣ (↑(a*D*s):ℤ)).trans hv.2⟩
  refine ⟨μ,ν,(μspec ν).1 hv1,fun v => ⟨μspec v,νspec v⟩,fun e v => ?_⟩
  simpa [T,A,Nat.cast_mul,mul_assoc] using row_param a b D j e N v ha'
