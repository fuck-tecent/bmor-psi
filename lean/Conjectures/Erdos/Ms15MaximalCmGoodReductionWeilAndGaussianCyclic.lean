import Mathlib
namespace MsGauss
variable {n : ℕ}
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

theorem expansion (T : M n) (k : ℕ) :
    ∃ C : M n, (2:ℤ) • (1 + T)^k =
      (2:ℤ) • (1 : M n) + (2*(k:ℤ)) • T +
      ((k:ℤ)*(k-1:ℤ)) • (T*T) + (T*T*T)*C := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨C * (1 + T) + ((k:ℤ)*(k-1:ℤ)) • (1:M n), ?_⟩
    rw [pow_succ, ← smul_mul_assoc, hC]
    simp only [Nat.cast_succ, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, ← mul_assoc]
    module

theorem congrpow (B : M n) (a : ℤ) (k : ℕ) :
    ∃ C : M n, (1 + a • B)^k = 1 + a • C := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    exact ⟨C + (1 + a • C) * B, by rw [pow_succ,hC,mul_add,mul_one,mul_smul_comm,smul_add,add_assoc]⟩
end MsGauss
namespace MsGauss
variable {n : ℕ}

theorem scaleDvd {N p x y z : ℤ} (hn : N ≠ 0) (hp : Prime p)
    (h : 2 * p * (N*x) + p*(p-1)*(N*(N*y)) + N*(N*(N*z)) = 0) :
    N ∣ 2*x := by
  have hh : p * (2*x+N*(p-1)*y) = -N*(N*z) := by
    apply mul_left_cancel₀ hn
    linear_combination h
  have hd : p ∣ N*(N*z) := by
    exact ⟨-(2*x+N*(p-1)*y), by linear_combination hh⟩
  have hz : p ∣ N*z := by
    rcases hp.dvd_or_dvd hd with h|h
    · exact dvd_mul_of_dvd_left h _
    · exact h
  obtain ⟨w,hw⟩ := hz
  refine ⟨-w-(p-1)*y, ?_⟩
  apply mul_left_cancel₀ hp.ne_zero
  linear_combination hh - N*hw

theorem improve {N p : ℕ} (hN : 3 ≤ N) (hp : p.Prime) (B : M n)
    (h : (1 + (N:ℤ) • B)^p = 1) :
    ∃ m : ℕ, N < m ∧ ∃ C : M n, (N:ℤ) • B = (m:ℤ) • C := by
  have hn : (N:ℤ) ≠ 0 := by omega
  obtain ⟨C,hC⟩ := expansion ((N:ℤ) • B) p
  rw [h] at hC
  have hd (i j : Fin n) : (N:ℤ) ∣ 2*B i j := by
    have he := congrArg (fun U : M n => U i j) hC
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] at he
    apply scaleDvd (x := B i j) (y := (B*B) i j) (z := (B*B*B*C) i j)
      hn (Nat.prime_iff_prime_int.mp hp)
    linear_combination -he
  have hl : ∃ q : ℕ, 2 ≤ q ∧ ∀ i j, (q:ℤ) ∣ B i j := by
    by_cases h2 : 2 ∣ N
    · obtain ⟨q,hq⟩ := h2
      refine ⟨q, by omega, ?_⟩
      intro i j
      obtain ⟨w,hw⟩ := hd i j
      rw [hq] at hw
      push_cast at hw
      exact ⟨w, by linarith⟩
    · refine ⟨N,by omega,?_⟩
      intro i j
      obtain ⟨w,hw⟩ := hd i j
      have ht : (2:ℤ) ∣ (N:ℤ)*w := ⟨_,hw.symm⟩
      have ht' : Prime (2:ℤ) := by simpa using Nat.prime_iff_prime_int.mp Nat.prime_two
      have hn' : ¬(2:ℤ) ∣ (N:ℤ) := by exact_mod_cast h2
      obtain ⟨v,hv⟩ := (ht'.dvd_or_dvd ht).resolve_left hn'
      exact ⟨v,by rw [hv] at hw; linarith⟩
  obtain ⟨q,hq,hdiv⟩ := hl
  choose W hW using hdiv
  refine ⟨N*q, by nlinarith, Matrix.of W, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Nat.cast_mul, hW, mul_assoc]
end MsGauss
namespace MsGauss
variable {n : ℕ}
theorem prime_case {N p : ℕ} (hN : 3 ≤ N) (hp : p.Prime) (B : M n)
    (h : (1 + (N:ℤ) • B)^p = 1) : 1 + (N:ℤ) • B = 1 := by
  have aux (t : ℕ) : ∃ m : ℕ, 3 ≤ m ∧ t ≤ m ∧ ∃ C : M n, (N:ℤ) • B = (m:ℤ) • C := by
    induction t with
    | zero => exact ⟨N,hN,Nat.zero_le _,B,rfl⟩
    | succ t ih =>
      obtain ⟨m,hm,ht,C,hC⟩ := ih
      have h' := h
      rw [hC] at h'
      obtain ⟨l,hl,D,hD⟩ := improve hm hp C h'
      exact ⟨l,by omega,by omega,D,hC.trans hD⟩
  have hz : (N:ℤ) • B = 0 := by
    ext i j
    let x := ((N:ℤ) • B) i j
    obtain ⟨m,_,hm,C,hC⟩ := aux (x.natAbs+1)
    have hd : (m:ℤ) ∣ x := by
      unfold x
      rw [hC,Matrix.smul_apply,smul_eq_mul]
      exact dvd_mul_right _ _
    change x = 0
    by_contra hn
    have := Int.natAbs_le_of_dvd_ne_zero hd hn
    omega
  rw [hz]
  simp

theorem torsion {N k : ℕ} (hN : 3 ≤ N) (hk : 1 ≤ k) (B : M n)
    (h : (1 + (N:ℤ) • B)^k = 1) : 1 + (N:ℤ) • B = 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases he : k = 1
    · simpa [he] using h
    obtain ⟨p,hp,q,hq⟩ := Nat.exists_prime_and_dvd he
    have hq0 : 1 ≤ q := Nat.pos_of_ne_zero (by intro ht; rw [ht,mul_zero] at hq;omega)
    have hqk : q < k := by have := hp.two_le; nlinarith
    rw [hq,mul_comm p q,pow_mul] at h
    obtain ⟨C,hC⟩ := congrpow B N q
    rw [hC] at h
    exact ih q hqk hq0 (hC.trans (prime_case hN hp C h))
end MsGauss
namespace MsGauss

theorem liftRoot (k : ℕ) :
    ∃ r : ℤ, 5 ∣ 2 + r ∧ 5^(k+1) ∣ r*r + 1 := by
  induction k with
  | zero => exact ⟨-2, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨r,⟨x,hx⟩,⟨y,hy⟩⟩ := ih
    have hf : r*r + 1 = 5 * (5^k*y) := by rw [hy,pow_succ]; ring
    refine ⟨r + 3*r*(r*r+1), ⟨x + 3*r*(5^k*y), ?_⟩, ?_⟩
    · linear_combination hx + 3*r*hf
    · refine ⟨y * (-1 + (6+9*r*r)*(5^k*y)), ?_⟩
      calc
        _ = (r*r+1) * (-5+(6+9*r*r)*(r*r+1)) := by ring
        _ = _ := by rw [hy, pow_succ (5:ℤ) (k+1), pow_succ (5:ℤ) k]; ring

theorem weilBound {m : ℕ} (f : Fin m → ℂ) (r : ℝ) (h : ∀ j, ‖f j‖ = r) :
    ‖∏ j, ((1:ℂ)-f j)‖ ≤ (1+r)^m := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _j : Fin m, (1+r) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      simpa only [norm_one, h] using norm_sub_le (1:ℂ) (f i)
    _ = _ := by simp
end MsGauss


theorem Conjectures.Erdos.Ms15MaximalCmGoodReductionWeilAndGaussianCyclic : ((∀ (n N k : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ),
  3 ≤ N → 1 ≤ k → A = 1 + (N : ℤ) • B → A ^ k = 1 → A = 1) ∧
(∀ (a : ℕ),
  1 ≤ a →
  let alpha5 : Zsqrtd (-1) := ⟨2, 1⟩
  ∃ φ : Zsqrtd (-1) →+* ZMod (5 ^ a),
    Function.Surjective φ ∧
    φ (alpha5 ^ a) = 0 ∧
    IsAddCyclic (ZMod (5 ^ a)) ∧
    Nat.card (ZMod (5 ^ a)) = 5 ^ a) ∧
(∀ (α : Type) (varDim baseDeg nD d0 torsCard torsOdd torsTwo : α → ℕ)
   (isGeomSimple : α → Prop) (toricRank : α → ℕ → ℕ),
  (∀ A : α, 1 ≤ varDim A → isGeomSimple A → nD A * d0 A = 1 →
    ∀ v : ℕ, toricRank A v ≤ varDim A ∧ ∃ m_v : ℕ, toricRank A v = 2 * varDim A * m_v) →
  (∀ A : α, 1 ≤ varDim A → isGeomSimple A → nD A * d0 A = 1 →
    (∀ v : ℕ, toricRank A v = 0) →
    let g := varDim A
    let d'' := baseDeg A * (Finset.univ : Finset (Fin (2 * g))).prod (fun i => 5 ^ (2 * g) - 5 ^ (i : ℕ))
    torsCard A = torsOdd A * torsTwo A ∧
    ∃ (d₂ d₃ : ℕ) (eig₂ eig₃ : Fin (2 * g) → ℂ),
      d₂ ≤ d'' ∧ d₃ ≤ d'' ∧
      (∀ j : Fin (2 * g), ‖eig₂ j‖ = (2 : ℝ) ^ ((d₂ : ℝ) / 2)) ∧
      (∀ j : Fin (2 * g), ‖eig₃ j‖ = (3 : ℝ) ^ ((d₃ : ℝ) / 2)) ∧
      (torsOdd A : ℝ) ≤ ‖(Finset.univ : Finset (Fin (2 * g))).prod (fun j => (1 : ℂ) - eig₂ j)‖ ∧
      (torsTwo A : ℝ) ≤ ‖(Finset.univ : Finset (Fin (2 * g))).prod (fun j => (1 : ℂ) - eig₃ j)‖) →
  ∀ A : α, 1 ≤ varDim A → isGeomSimple A → nD A * d0 A = 1 →
    (∀ v : ℕ, toricRank A v ≤ varDim A ∧ (2 * varDim A) ∣ toricRank A v) ∧
    ((∀ v : ℕ, toricRank A v = 0) →
      let g := varDim A
      let d'' := baseDeg A * (Finset.univ : Finset (Fin (2 * g))).prod (fun i => 5 ^ (2 * g) - 5 ^ (i : ℕ))
      torsCard A = torsOdd A * torsTwo A ∧
      ∃ d₂ d₃ : ℕ, d₂ ≤ d'' ∧ d₃ ≤ d'' ∧
        (torsOdd A : ℝ) ≤ (1 + (2 : ℝ) ^ ((d₂ : ℝ) / 2)) ^ (2 * g) ∧
        (torsTwo A : ℝ) ≤ (1 + (3 : ℝ) ^ ((d₃ : ℝ) / 2)) ^ (2 * g)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n N k A B hN hk hA h
    subst A
    exact MsGauss.torsion hN hk B h
  · intro a ha alpha
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    obtain ⟨r,hr,h⟩ := MsGauss.liftRoot k
    let Z := ZMod (5^(k+1))
    have he : (r : ZMod (5^(k+1))) * r = ((-1:ℤ) : ZMod (5^(k+1))) := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (r*r+1) (5^(k+1))).2 (by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h)
      push_cast at hz ⊢
      exact eq_neg_of_add_eq_zero_left hz
    let φ : Zsqrtd (-1) →+* ZMod (5^(k+1)) := Zsqrtd.lift ⟨_,he⟩
    refine ⟨φ, ?_, ?_, inferInstance, Nat.card_zmod _⟩
    · intro x
      obtain ⟨m,rfl⟩ := ZMod.intCast_surjective x
      exact ⟨m, map_intCast φ m⟩
    · have hphi : φ alpha = ((2 + r : ℤ) : ZMod (5^(k+1))) := by
        change ((2:ℤ) : ZMod (5^(k+1))) + ((1:ℤ) : ZMod (5^(k+1))) * r = _
        simp
      rw [map_pow, hphi, ← Int.cast_pow, ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using pow_dvd_pow_of_dvd hr (k+1)
  · intro α dim deg nd d0 tors odd two simple rank h1 h2 A ha hA hmul
    refine ⟨fun v => h1 A ha hA hmul v, ?_⟩
    intro hv
    obtain ⟨ht,d,e,f,g,hd,he,hf,hg,ho,hw⟩ := h2 A ha hA hmul hv
    exact ⟨ht,d,e,hd,he,ho.trans (MsGauss.weilBound f _ hf),hw.trans (MsGauss.weilBound g _ hg)⟩
