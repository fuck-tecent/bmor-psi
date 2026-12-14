import Conjectures.Goldbach.VdpBAdicInverseDigitStep
open VdpInv
private lemma parts16 (n m k : ℕ) (h : n=m+k) (f : Fin n → ℂ) :
    ∏ i, f i = (∏ j : Fin k, f ⟨m+j.val,by omega⟩) *
      ∏ i : Fin m, f ⟨m-1-i.val,by omega⟩ := by
  subst n
  rw [Fin.prod_univ_add,mul_comm]
  congr 1
  refine (Equiv.prod_comp (Fin.revPerm (n:=m)) (fun i => f (Fin.castAdd k i))).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ => congrArg f (Fin.ext ?_)
  simp [Fin.revPerm,Fin.rev] <;> omega


theorem Conjectures.Goldbach.Vdp2ShiftedC2Factorization : (∀ (b n L ν : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) (hgap : L + ν + 1 ≤ n) (Ψ : ℤ → ℤ) (v0 h0 : ℤ) (aPre : Fin L → ℕ), (∀ j : Fin L, aPre j < b) → let A0 : ℤ := h0 + ∑ j : Fin L, (aPre j : ℤ) * ((b ^ j.1 : ℕ) : ℤ); (∀ (s : ℕ), L ≤ s → ∀ (u z : ℤ), ((b ^ L : ℕ) : ℤ) ∣ (u - A0) → ((b ^ (s + ν + 1) : ℕ) : ℤ) ∣ (Ψ (u + ((b ^ s : ℕ) : ℤ) * z) - Ψ u - ((b ^ (s + ν) : ℕ) : ℤ) * v0 * z)) → let m := n - L - ν; ∃ (fTop : (Fin n → ℕ) → (Fin (L + ν) → ℕ) → ℂ) (φ : ∀ i : Fin m, (Fin (L + i.1) → ℕ) → ℕ → ℂ), (∀ a ytop, ‖fTop a ytop‖ = 1) ∧ (∀ i pre z, ‖φ i pre z‖ = 1) ∧ ∀ (a y : Fin n → ℕ), (∀ j : Fin L, a ⟨j.1, by have := j.2; omega⟩ = aPre j) → (∀ i : Fin n, a i < b) → (∀ j : Fin n, y j < b) → let A : ℤ := h0 + ∑ i : Fin n, (a i : ℤ) * ((b ^ i.1 : ℕ) : ℤ); let Y : ℤ := ∑ j : Fin n, (y j : ℤ) * ((b ^ j.1 : ℕ) : ℤ); Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((Ψ A * Y : ℤ) : ℂ) / ((b ^ n : ℕ) : ℂ))) = fTop a (fun j => y ⟨m + j.1, by have := j.2; omega⟩) * ∏ i : Fin m, (φ i (fun t => a ⟨t.1, by have := t.2; have := i.2; omega⟩) (y ⟨m - 1 - i.1, by have := i.2; omega⟩) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((((v0 * (a ⟨L + i.1, by have := i.2; omega⟩ : ℤ) * (y ⟨m - 1 - i.1, by have := i.2; omega⟩ : ℤ) : ℤ) : ℂ)) / (b : ℂ))))) := by
  intro b n L ν hb hL hn Ψ v h a₀ _ A₀ hΨ m
  refine ⟨fun a z => ∏ j : Fin (L+ν), e (b^n) (Ψ (part b h a)*z j*(b^(m+j.val):ℕ)),
    fun i u z => e (b^(L+i.val+ν+1)) (Ψ (part b h u)*z), ?_, fun _ _ _ => norm_e _ _,?_⟩
  · intros
    simp only [norm_prod,norm_e,Finset.prod_const_one]
  intro a y ha _ _ A Y
  have hm : n=m+(L+ν) := by unfold m;omega
  have hex : e (b^n) (Ψ A*Y) = ∏ j : Fin n, e (b^n) (Ψ A*y j*(b^j.val:ℕ)) := by
    unfold e Y
    rw [← Complex.exp_sum, ← Finset.mul_sum, ← Finset.sum_div, ← Int.cast_sum]
    simp_rw [mul_assoc (Ψ A), ← Finset.mul_sum]
  change e (b^n) (Ψ A*Y) = _
  rw [hex,parts16 n m (L+ν) hm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  let s := L+i.val
  have hs : s < n := by unfold s;omega
  let p : Fin s → ℕ := fun t => a ⟨t.val,by omega⟩
  let U := part b h p
  let d : ℤ := a ⟨s,hs⟩
  let z : ℤ := y ⟨m-1-i.val,by omega⟩
  have hu : (↑(b^L:ℕ):ℤ) ∣ U-A₀ := by
    have ht := trunc b h p (show L ≤ s by unfold s;omega)
    have he : (fun t : Fin L => p ⟨t.val,by unfold s;omega⟩) = a₀ := funext ha
    rw [he] at ht
    exact ht.symm.dvd
  have ht := trunc b h a (show s+1 ≤ n by omega)
  have he : A ≡ U+d*(b^s:ℕ) [ZMOD ↑(b^(s+1):ℕ)] := by
    apply ht.trans
    unfold part
    rw [Fin.sum_univ_castSucc,← add_assoc]
    exact Int.ModEq.refl _
  obtain ⟨w,hw⟩ := he.symm.dvd
  have heq : A = U+(b^s:ℕ)*(d+(b:ℤ)*w) := by
    rw [pow_succ,Nat.cast_mul] at hw
    linear_combination hw
  obtain ⟨l,hl⟩ := hΨ s (by unfold s;omega) U (d+(b:ℤ)*w) hu
  rw [← heq,pow_succ,Nat.cast_mul] at hl
  have hcon : Ψ A ≡ Ψ U+(v*d)*(b^(s+ν):ℕ) [ZMOD ↑(b^(s+ν+1):ℕ)] := by
    rw [Int.modEq_iff_dvd,pow_succ,Nat.cast_mul]
    refine ⟨-l-v*w,?_⟩
    linear_combination -hl
  change e (b^n) (Ψ A*z*(b^(m-1-i.val):ℕ)) = e (b^(s+ν+1)) (Ψ U*z) * e b (v*d*z)
  rw [e_scale b hb _ (s+ν+1) _ _ (by unfold s;omega), e_congr (by positivity) (hcon.mul_right z)]
  have hsc := e_scale b hb (v*d*z) 1 (s+ν) (s+ν+1) (by omega)
  rw [pow_one] at hsc
  rw [← hsc,← e_add]
  congr 1
  ring
