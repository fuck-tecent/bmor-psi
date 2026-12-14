import Conjectures.Goldbach.FctCube15.EvenH
import Conjectures.Goldbach.FctCube15.Factors
import Conjectures.Goldbach.FctCube15.Halves

namespace FctCube15.HDescent

def Good (a b : ℤ) : Prop := IsCoprime a b ∧ a % 2 = 1 ∧ ¬(3:ℤ) ∣ a ∧ ¬(5:ℤ) ∣ a

def Split : Prop := ∀ {u v D n : ℤ}, IsCoprime u v → (D=1125 ∨ D=18000) →
    u*v=D*n^8 → (u+v) % 8 = 1 → (u+v) % 3 = 1 →
    ∃ a b : ℤ, IsCoprime a b ∧ a % 2 = 1 ∧ n^2 = (a*b)^2 ∧ u+v = a^8+D*b^8 ∧ ¬(3:ℤ) ∣ a

private theorem fourth (a : ℤ) : a^4 % 16 = a % 2 := by
  have h : a ≡ a % 16 [ZMOD 16] := (Int.emod_emod ..).symm
  have h1 := h.pow 4
  unfold Int.ModEq at h1
  rw [h1,show a % 2 = a % 16 % 2 by omega]
  have := Int.emod_nonneg a (by decide : (16:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 16)
  interval_cases a % 16 <;> decide

private theorem four3 {a : ℤ} (ha : ¬ (3:ℤ) ∣ a) : a^4 % 3 = 1 := by
  have h := FctCube9.Quad.sq_mod3 a (by omega)
  rw [show a^4 = a^2*a^2 by ring,Int.mul_emod,h]
  decide

private theorem splitStep (sp : Split) {U D n x : ℤ} (hc : IsCoprime U (D*n))
    (hD : D=1125 ∨ D=18000) (h8 : U % 8 = 1) (h3 : U % 3 = 1)
    (he : U^2-x^2 = 4*D*n^8) :
    ∃ a b : ℤ, Good a b ∧ n^4=(a*b)^4 ∧ U=a^8+D*b^8 ∧
      b.natAbs ≤ n.natAbs ∧ (n ≠ 0 → b ≠ 0) ∧ (n % 2 = 0 → b % 2 = 0) := by
  obtain ⟨u,v,huv,hu,hv⟩ := halves hc (by omega) he
  obtain ⟨a,b,hab,ha,hn,hU,h3a⟩ := sp huv hD hu (by rwa [hv]) (by rwa [hv])
  rw [hv] at hU
  have h5 : ¬(5:ℤ) ∣ a := by
    intro h
    have hd : (5:ℤ) ∣ D := by omega
    exact FctCube9.Mordell.no_common hc (Nat.prime_iff_prime_int.mp Nat.prime_five)
      (hU.symm ▸ dvd_add (dvd_pow h (by decide)) (dvd_mul_of_dvd_left hd _))
      (dvd_mul_of_dvd_left hd _)
  have hnn : n.natAbs = (a*b).natAbs := by
    exact Int.natAbs_eq_natAbs_iff.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hn)
  have hb0 : (1:ℕ) ≤ a.natAbs := by omega
  rw [Int.natAbs_mul] at hnn
  refine ⟨a,b,⟨hab,ha,h3a,h5⟩,?_,hU,?_,?_,?_⟩
  · rw [show (4:ℕ) = 2*2 by rfl, pow_mul, pow_mul, hn]
  · rw [hnn]
    exact Nat.le_mul_of_pos_left _ hb0
  · rintro h rfl
    simp at hn
    exact h hn
  · intro h
    have heq := congrArg (fun t : ℤ => t % 2) hn
    simp only [sq, Int.mul_emod n n, Int.mul_emod (a*b) (a*b),Int.mul_emod a b,ha,h] at heq
    by_contra hb
    rw [show b % 2 = 1 by omega] at heq
    contradiction

private theorem smallStep (sp : Split) {a b x K D : ℤ} (hg : Good a b)
    (hD : D=1125 ∨ D=18000) (hK : (3:ℤ) ∣ K)
    (hc : IsCoprime (a^4+K*b^4) (D*b)) (h8 : (8:ℤ) ∣ K*b^4)
    (he : (a^4+K*b^4)^2-x^2=4*D*b^8) :
    ∃ c d : ℤ, Good c d ∧ a^4=c^8-K*c^4*d^4+D*d^8 ∧
      d.natAbs ≤ b.natAbs ∧ (b ≠ 0 → d ≠ 0) ∧ (b % 2 = 0 → d % 2 = 0) := by
  have h1 := fourth a
  have h2 := four3 hg.2.2.1
  have h3 := dvd_mul_of_dvd_left hK (b^4)
  have ha := hg.2.1
  obtain ⟨c,d,hg',hb,heq,hs⟩ := splitStep sp hc hD (by omega) (by omega) he
  rw [hb] at heq
  exact ⟨c,d,hg',by linear_combination heq,hs⟩

private theorem d8 {b : ℤ} (hb : b % 2 = 0) : (8:ℤ) ∣ b^4 := by
  have := fourth b
  omega

private theorem evenTail {e j k : ℤ} (he : e % 2 = 1) (hj : j % 2 = 1)
    (h : e^4=j^8-(-600)*j^4*k^4+18000*k^8) : k % 2 = 0 := by
  by_contra hne
  have hk : k % 2 = 1 := by omega
  have hm := congrArg (fun x : ℤ => x % 16) h
  have h8 : j^8 % 16 = 1 := by rw [show j^8=j^4*j^4 by ring, Int.mul_emod, fourth,hj]; decide
  rw [Int.add_emod,Int.sub_emod,Int.mul_emod 18000,Int.mul_emod (-600*j^4),
    Int.mul_emod (-600),h8,fourth e,fourth j,fourth k,he,hj,hk] at hm
  norm_num at hm

theorem cycle (sp : Split) {a b x : ℤ} (hg : Good a b) (hb : b % 2=0)
    (hx : x^2=a^8-300*a^4*b^4+18000*b^8) : b = 0 := by
  by_contra hn
  have h1 := copShift (K := -150) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
    (.inl rfl) (by decide)
  obtain ⟨c,d,hc,ea,ld,nd,ed⟩ := smallStep sp hg (.inl rfl) (by decide) h1
    (dvd_mul_of_dvd_right (d8 hb) _) (x:=x) (by linear_combination -hx)
  have h2 := copShift75 hc.1 hc.2.2.1 hc.2.2.2
  obtain ⟨e,f,he,ec,lf,nf,ef⟩ := smallStep sp hc (.inl rfl) (by decide) h2
    (dvd_mul_of_dvd_right (d8 (ed hb)) _) (x:=a^2) (by linear_combination -ea)
  obtain ⟨g,rfl⟩ : (2:ℤ) ∣ f := by have := ef (ed hb); omega
  have heg : Good e g := ⟨he.1.of_mul_right_right,he.2⟩
  have h3 := copShift (K := -600) heg.1 he.2.1 he.2.2.1 he.2.2.2
    (.inr rfl) (by decide)
  obtain ⟨j,k,hj,ee,lk,nk,_⟩ := smallStep sp heg (.inr rfl) (by decide) h3
    (dvd_mul_of_dvd_left (by decide) _) (x:=c^2) (by linear_combination -ec)
  have hk := evenTail he.2.1 hj.2.1 ee
  have h4 := copShift (K := 300) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
    (.inr rfl) (by decide)
  obtain ⟨l,m,hl,ej,lm,nm,em⟩ := smallStep sp hj (.inr rfl) (by decide) h4
    (dvd_mul_of_dvd_right (d8 hk) _) (x:=e^2) (by linear_combination -ee)
  have ng : g ≠ 0 := right_ne_zero_of_mul (nf (nd hn))
  have lt : m.natAbs < b.natAbs := by rw [Int.natAbs_mul] at lf; norm_num at lf; omega
  exact nm (nk ng) (cycle sp hl (em hk) (x:=j^2) (by linear_combination ej))
termination_by b.natAbs

theorem closeH {s t v w m r : ℤ} (hc : IsCoprime s t) (hvw : IsCoprime v w)
    (h3 : ¬(3:ℤ) ∣ v) (hs3 : ¬(3:ℤ) ∣ s) (hv : v % 2 = 1)
    (hw : w=10*m^2) (hr : H v w=5*r^2) (ht : 2*t^2=w*H v w)
    (hs : s^2+3*t^2=v*G v w ∨ s^2-3*t^2=v*G v w) : w = 0 := by
  have hm := evenH hc hvw h3 hs3 hv hw ht hs
  have h5 : ¬(5:ℤ) ∣ v := fun h => FctCube9.Mordell.no_common hvw
    (Nat.prime_iff_prime_int.mp Nat.prime_five) h (by omega)
  have he : (v^2+300*m^4)^2-r^2=4*18000*m^8 := by
    unfold H at hr
    rw [hw] at hr
    apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
    linear_combination hr
  have hcv : IsCoprime v (18000*m) := by
    have hc' := (Int.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬(2:ℤ) ∣ v)).symm
    have hcm : IsCoprime v m := hvw.of_isCoprime_of_dvd_right ⟨10*m,by rw [hw];ring⟩
    rw [show (18000:ℤ)=2^4*3^2*5^3 by decide]
    exact ((hc'.pow_right.mul_right
      (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right).mul_right
      ((Nat.prime_iff_prime_int.mp Nat.prime_five).coprime_iff_not_dvd.mpr h5).symm.pow_right).mul_right hcm
  have hcu : IsCoprime (v^2+300*m^4) (18000*m) := by

    rw [show (18000:ℤ)=2^4*3^2*5^3 by decide]
    have hz : IsCoprime (v^2+300*m^4) (2*3*5*m) := by
      rw [show 300*m^4=(2*3*5*m)*(10*m^3) by ring]
      exact ((hcv.pow_left (m:=2)).of_isCoprime_of_dvd_right
        (mul_dvd_mul_right (by decide : (2:ℤ)*3*5 ∣ 18000) m)).add_mul_left_left _
    exact (hz.pow_right (n:=4)).of_isCoprime_of_dvd_right ⟨45*m^3,by ring⟩
  have h8 : v^2 % 8 = 1 := by
    rw [sq,Int.mul_emod]
    rcases (show v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 by omega) with e|e|e|e <;> rw [e] <;> decide
  have h3' := FctCube9.Quad.sq_mod3 v (by omega)
  have hm' := d8 hm
  obtain ⟨a,b,hg,h4,hU,_,hn,hb⟩ := splitStep (@split8) hcu (.inr rfl) (by omega) (by omega) he
  rw [h4] at hU
  have hb0 := cycle (@split8) hg (hb hm) (x:=v) (by linear_combination hU)
  have hm0 : m=0 := by by_contra h; exact hn h hb0
  simp [hw,hm0]

end FctCube15.HDescent
