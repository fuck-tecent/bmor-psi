import Conjectures.Goldbach.FctQuartic.Part7Global
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof.DyadicFive.Halving
open NumberField DyadicFive.Field
noncomputable section

abbrev emb := algebraMap (𝓞 K) K
theorem embA : emb A = a := rfl

-- Divisibility in the local ring at A, without using the completion.
def V (i : ℕ) (x : K) : Prop :=
  ∃ m n : 𝓞 K, ¬ A ∣ n ∧ x*emb n=a^i*emb m

variable {i j k : ℕ} {x y z : K}

theorem V.eq (h : V i x) (he : x=y) : V i y := he ▸ h

theorem vpow (n : ℕ) : V n (a^n) := ⟨1,1,primeA.not_dvd_one,rfl⟩
theorem vzero (n : ℕ) : V n 0 := ⟨0,1,primeA.not_dvd_one,by simp⟩
theorem vone : V 0 1 := by simpa using vpow 0
theorem va : V 1 a := by simpa using vpow 1
theorem vtwo : V 5 2 := (vpow 5).eq a_relation
theorem vint (m : 𝓞 K) : V 0 (emb m) := ⟨m,1,primeA.not_dvd_one,by simp⟩
theorem vnat (n : ℕ) : V 0 (n:K) := by simpa using vint n
theorem vz (n : ℤ) : V 0 (n:K) := by simpa using vint n

theorem V.neg (h : V i x) : V i (-x) := by
  obtain ⟨m,n,hn,he⟩ := h
  exact ⟨-m,n,hn,by rw [map_neg,neg_mul,he,mul_neg]⟩

theorem V.add (hx : V i x) (hy : V i y) : V i (x+y) := by
  obtain ⟨m,n,hn,he⟩ := hx
  obtain ⟨p,q,hq,hf⟩ := hy
  refine ⟨m*q+p*n,n*q,fun h => (primeA.dvd_or_dvd h).elim hn hq,?_⟩
  simp only [map_mul,map_add]
  linear_combination emb q*he+emb n*hf

theorem V.sub (hx : V i x) (hy : V i y) : V i (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem V.mul (hx : V i x) (hy : V j y) : V (i+j) (x*y) := by
  obtain ⟨m,n,hn,he⟩ := hx
  obtain ⟨p,q,hq,hf⟩ := hy
  refine ⟨m*p,n*q,fun h => (primeA.dvd_or_dvd h).elim hn hq,?_⟩
  rw [map_mul,map_mul,mul_mul_mul_comm,he,hf,pow_add,mul_mul_mul_comm]

theorem V.left (hx : V i x) (hy : V 0 y) : V i (y*x) := by
  rw [mul_comm]; simpa only [Nat.add_zero] using hx.mul hy

theorem V.right (hx : V i x) (hy : V 0 y) : V i (x*y) := by simpa only [Nat.add_zero] using hx.mul hy

theorem V.sq (hx : V i x) : V (i+i) (x^2) := (hx.mul hx).eq (pow_two x).symm

theorem V.down (hx : V i x) (h : j ≤ i) : V j x := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨m,n,hn,he⟩ := hx
  refine ⟨A^l*m,n,hn,?_⟩
  rw [he,pow_add,map_mul,map_pow,embA,mul_assoc]

theorem V.int (hx : V i x) : V 0 x := hx.down (Nat.zero_le _)
theorem V.pow (hx : V 0 x) (n : ℕ) : V 0 (x^n) := by
  induction n with
  | zero => simpa using vone
  | succ n ih => rw [pow_succ]; exact ih.right hx

theorem V.cancel (hx : V (i+j) (a^i*x)) : V j x := by
  obtain ⟨m,n,hn,he⟩ := hx
  rw [pow_add,mul_assoc,mul_assoc] at he
  exact ⟨_,_,hn,mul_left_cancel₀ (pow_ne_zero _ an) he⟩

theorem V.divpow (hx : V (i+j) x) : V j (x/a^i) :=
  V.cancel (hx.eq (mul_div_cancel₀ _ (pow_ne_zero i an)).symm)

theorem notV : ¬ V 1 1 := by
  rintro ⟨m,n,hn,h⟩
  rw [one_mul,pow_one,← embA,← map_mul] at h
  exact hn ⟨m,RingOfIntegers.coe_injective h⟩

theorem exactPow (n : ℕ) : ¬ V (n+1) (a^n) := by
  intro h
  exact notV (V.cancel (i:=n) (h.eq (mul_one _).symm))

theorem V.ne (hx : V i (x-1)) (hi : 1 ≤ i := by decide) : x ≠ 0 := by
  rintro rfl
  exact notV ((hx.down hi).neg.eq (by ring))

theorem dichotomy (x : K) : V 0 x ∨ V 1 x⁻¹ ∧ x ≠ 0 := by
  obtain ⟨m,n,hn,hc,he⟩ := reduced x
  by_cases h : A ∣ n
  · have hm : ¬ A ∣ m := fun h' => primeA.not_isUnit (hc.isUnit_of_dvd' h' h)
    have hx : x ≠ 0 := by
      intro h0; rw [h0,zero_mul] at he
      have : m=0 := RingOfIntegers.coe_injective (by rw [map_zero]; exact he.symm)
      exact hm (this ▸ dvd_zero A)
    obtain ⟨p,hp⟩ := h
    refine .inr ⟨⟨p,m,hm,?_⟩,hx⟩
    change x⁻¹*algebraMap (𝓞 K) K m = _
    rw [← he,inv_mul_cancel_left₀ hx,hp,map_mul,pow_one]
    rfl
  · exact .inl ⟨m,n,h,by rw [pow_zero,one_mul]; exact he⟩

-- The residue field has two elements.
private theorem residueO (m : 𝓞 K) : A ∣ m ∨ A ∣ m-1 := by
  obtain ⟨p,q,r,s,t,rfl⟩ := integralCoordinates m
  have h : ∃ k : ℤ, p=2*k ∨ p=2*k+1 := ⟨p/2,by omega⟩
  obtain ⟨k,h|h⟩ := h
  · left; refine ⟨(k:𝓞 K)*A^4+q+r*A+s*A^2+t*A^3,?_⟩
    rw [h]; push_cast; linear_combination -(k:𝓞 K)*A_relation
  · right; refine ⟨(k:𝓞 K)*A^4+q+r*A+s*A^2+t*A^3,?_⟩
    rw [h]; push_cast; linear_combination -(k:𝓞 K)*A_relation

theorem V.residue (hx : V 0 x) : V 1 x ∨ V 1 (x-1) := by
  obtain ⟨m,n,hn,he⟩ := hx
  rw [pow_zero,one_mul] at he
  rcases residueO m with ⟨p,hp⟩|hm
  · exact .inl ⟨p,n,hn,by rw [he,hp,map_mul,embA,pow_one]⟩
  obtain ⟨p,hp⟩ := dvd_sub hm ((residueO n).resolve_left hn)
  rw [sub_sub_sub_cancel_right] at hp
  exact .inr ⟨p,n,hn,by rw [sub_mul,one_mul,he,←map_sub,hp,map_mul,embA,pow_one]⟩

theorem V.inv (hx : V i (x-1)) (hi : 1 ≤ i := by decide) : V 0 x⁻¹ := by
  rcases dichotomy x⁻¹ with h|⟨h,_⟩
  · exact h
  rw [inv_inv] at h
  exact (notV ((h.sub (hx.down hi)).eq (by ring))).elim

theorem V.div (hx : V i x) (hy : V j (y-1)) (hj : 1 ≤ j := by decide) : V i (x/y) := by
  rw [div_eq_mul_inv]; exact hx.right (hy.inv hj)

theorem V.split (h : V (i+j) (x*y)) : V (i+1) x ∨ V j y := by
  rcases dichotomy (y/a^j) with hv|⟨hv,hn⟩
  · right; exact ((vpow j).right hv).eq (mul_div_cancel₀ _ (pow_ne_zero _ an))
  left
  have hy : y ≠ 0 := left_ne_zero_of_mul (by rwa [←div_eq_mul_inv] : y*(a^j)⁻¹ ≠ 0)
  have hm := h.mul hv
  rw [inv_div,show x*y*(a^j/y)=a^j*x by field_simp,show i+j+1=j+(i+1) by omega] at hm
  exact hm.cancel

theorem V.sqrt (hx : V (i+i) (x^2)) : V i x := by
  rw [pow_two] at hx
  exact hx.split.elim (fun h => h.down (by omega)) id

theorem V.even (hx : V 0 x) : V 1 (x^2+x) := by
  rw [show x^2+x=x*(x+1) by ring]
  rcases hx.residue with h|h
  · exact h.right (hx.add vone)
  · exact (((h.add (vtwo.down (by decide))).eq (show x-1+2=x+1 by ring))).left hx

-- Square roots modulo the successive powers of A.
theorem close {n : ℕ} (hn : n ≤ 5) (hy : V 0 y)
    (he : V (n+n) (x^2-y^2)) : V n (x-y) := by
  rw [sq_sub_sq] at he
  rcases he.split with h|h
  · exact (((h.down (by omega : n ≤ n+1)).sub ((vtwo.down hn).right hy)).eq (by ring))
  exact h

theorem chooseSign {n : ℕ} (_hn : 6 ≤ n) (hy : V 1 (y-1))
    (he : V (5+n) (x^2-y^2)) : ∃ w : K, w^2=x^2 ∧ V n (w-y) := by
  rw [sq_sub_sq] at he
  rcases he.split with h|h
  ·
    have hu : V 1 ((x-y)/(-2)-1) := by
      have hv := h.divpow (i:=5) (j:=1)
      rw [a_relation] at hv
      exact (hy.sub hv).eq (by ring)
    have hm : V (5+n) (a^5*((x-y)/(-2)*(x+y))) := he.neg.eq (by rw [a_relation]; ring)
    refine ⟨-x,by ring,?_⟩
    exact (hm.cancel.div hu).neg.eq (by rw [mul_div_cancel_left₀ _ hu.ne]; exact neg_add' x y)
  · exact ⟨x,rfl,h⟩

end
end FctQuarticProof.DyadicFive.Halving
