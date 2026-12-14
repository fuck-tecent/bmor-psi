import Conjectures.Goldbach.FctCube15.Factors

namespace FctCube15

private theorem hp5 : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_five

private theorem fourth_residue (x : ℤ) : x^4 % 8 = x % 2 ∧ (x^4 % 3 = 0 ∨ x^4 % 3 = 1) := by
  constructor
  · have h : x^4 % 8 = (x % 8)^4 % 8 :=
      (show x ≡ x % 8 [ZMOD 8] from (Int.emod_emod x 8).symm).pow 4
    rw [h,show x % 2 = x % 8 % 2 by omega]
    have h₀ := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 8)
    interval_cases x % 8 <;> decide
  · have h : x^4 % 3 = (x % 3)^4 % 3 :=
      (show x ≡ x % 3 [ZMOD 3] from (Int.emod_emod x 3).symm).pow 4
    rw [h]
    rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h|h|h <;> rw [h] <;> decide


private theorem divisors4 {u v n : ℤ} (hc : IsCoprime u v) (he : u*v=45*n^4) :
    ∃ d e : ℤ, d ∣ u ∧ e ∣ v ∧ d*e=45 ∧
      ((d=1 ∧ e=45) ∨ (d=9 ∧ e=5) ∨ d=5 ∨ d=45) := by
  have h9 : (9:ℤ) ∣ u ∨ (9:ℤ) ∣ v := by
    have h : (9:ℤ) ∣ u*v := by rw [he]; exact dvd_mul_of_dvd_left (by decide) _
    by_cases hd : (3:ℤ) ∣ u
    · exact .inl (((hc.of_isCoprime_of_dvd_left hd).pow_left (m:=2)).dvd_of_dvd_mul_right h)
    · exact .inr (((Int.prime_three.coprime_iff_not_dvd.mpr hd).pow_left (m:=2)).dvd_of_dvd_mul_left h)
  have h5 : (5:ℤ) ∣ u ∨ (5:ℤ) ∣ v :=
    hp5.dvd_or_dvd (by rw [he]; exact dvd_mul_of_dvd_left (by decide) _)
  rcases h9 with h|h <;> rcases h5 with k|k
  · exact ⟨45,1,by omega,one_dvd _,by decide,by decide⟩
  · exact ⟨9,5,h,k,by decide,by decide⟩
  · exact ⟨5,9,k,h,by decide,by decide⟩
  · exact ⟨1,45,one_dvd _,by omega,by decide,by decide⟩

private theorem odd4 {d x a : ℤ} (hd : d=1 ∨ d=9 ∨ d=5 ∨ d=45)
    (hx : x=a^4 ∨ x= -a^4) (h8 : d*x % 8 = 1) :
    (d=1 ∨ d=9) ∧ x=a^4 ∧ a % 2 = 1 := by
  have h := (fourth_residue a).1
  rcases hd with rfl|rfl|rfl|rfl <;> rcases hx with rfl|rfl <;> omega

private theorem split4_odd {u v n : ℤ} (hc : IsCoprime u v)
    (he : u*v=45*n^4) (ho : u % 2 = 1)
    (h8 : (u+v) % 8 = 1) (h3 : (u+v) % 3 = 1) :
    ∃ a b : ℤ, IsCoprime a b ∧ a % 2 = 1 ∧ n^2 = (a*b)^2 ∧ u=a^4 ∧ v=45*b^4 := by
  have hu : u % 8 = 1 := by
    have h2 : IsCoprime (2:ℤ) u := Int.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have h : (8:ℤ) ∣ v := by
      apply (h2.pow_left (m:=3)).dvd_of_dvd_mul_left
      have hv : (2:ℤ) ∣ v := by omega
      have hd : (2:ℤ) ∣ 45*n^4 := he ▸ dvd_mul_of_dvd_right hv u
      have hn2 := (Int.prime_two.dvd_or_dvd hd).resolve_left (by decide)
      have hd2 := Int.prime_two.dvd_of_dvd_pow hn2
      have hn8 : (8:ℤ) ∣ n^4 := dvd_trans (pow_dvd_pow_of_dvd hd2 3)
        (pow_dvd_pow n (by decide : (3:ℕ) ≤ 4))
      rw [he]
      exact dvd_mul_of_dvd_right hn8 _
    omega
  obtain ⟨d,e,⟨x,rfl⟩,⟨y,rfl⟩,hde,hcase⟩ := divisors4 hc he
  have hxy : IsCoprime x y := (hc.of_isCoprime_of_dvd_left (dvd_mul_left x d)).of_isCoprime_of_dvd_right (dvd_mul_left y e)
  have he' : x*y=n^4 := by
    apply mul_left_cancel₀ (by decide : (45:ℤ) ≠ 0)
    rw [← hde,mul_mul_mul_comm,he,hde]
  obtain ⟨a,ha⟩ := exists_associated_pow_of_mul_eq_pow' hxy he'
  obtain ⟨hd,hx,hao⟩ := odd4 (by clear * - hcase; omega : d=1 ∨ d=9 ∨ d=5 ∨ d=45)
    (Int.associated_iff.mp ha.symm) hu
  have hy : 0 ≤ y := by
    have hxp : 0 < x := by
      rw [hx]; have : a ≠ 0 := by clear * - hao; omega
      positivity
    exact nonneg_of_mul_nonneg_right (by rw [he']; positivity) hxp
  obtain ⟨b,_,hb⟩ := FctCube9.Mordell.power_of_product 2 hxy.symm hy ((mul_comm _ _).trans he')
  change y=b^4 at hb
  have hd1 : d=1 := by
    have hbr := (fourth_residue b).2
    rcases hd with h|h
    · exact h
    · have hec : e=5 := by clear * - hcase h; omega
      rw [h,hb,hec] at h3
      clear * - hbr h3
      omega
  rw [hd1,one_mul] at hde
  rw [hd1,one_mul,hde,hx,hb]
  rw [hx,hb] at he' hxy
  refine ⟨a,b,?_,hao,?_,rfl,rfl⟩
  · exact (IsCoprime.pow_left_iff (by decide : 0<4)).mp
      ((IsCoprime.pow_right_iff (by decide : 0<4)).mp hxy)
  · apply (pow_left_inj₀ (sq_nonneg n) (sq_nonneg (a*b)) (by decide : (2:ℕ) ≠ 0)).mp
    rw [← pow_mul,← pow_mul,mul_pow]
    exact he'.symm

private theorem split4 {A x n : ℤ} (hc : IsCoprime A (45*n))
    (he : A^2-x^2=180*n^4) (h8 : A % 8 = 1) (h3 : A % 3 = 1) :
    ∃ a b : ℤ, IsCoprime a b ∧ a % 2 = 1 ∧ n^2 = (a*b)^2 ∧
      A=a^4+45*b^4 ∧ (x=a^4-45*b^4 ∨ x=45*b^4-a^4) := by
  have ho : A % 2 = 1 := by omega
  have ha : A^2 % 2 = 1 := by rw [sq,Int.mul_emod,ho]; decide
  have hx : x % 2 = 1 := by
    by_contra h
    have hz : x^2 % 2 = 0 := by rw [sq,Int.mul_emod,show x % 2=0 by omega]; decide
    omega
  let u := (A+x)/2
  let v := (A-x)/2
  have hu : 2*u = A+x := by unfold u; omega
  have hv : 2*v = A-x := by unfold v; omega
  have hs : u+v=A := by omega
  have hm : u*v=45*n^4 := by
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    rw [show 4*(u*v)=(2*u)*(2*v) by ring,hu,hv]
    linear_combination he
  have huv : IsCoprime (u+v) (u*v) := by
    rw [hs,hm]
    exact hc.of_mul_right_left.mul_right hc.of_mul_right_right.pow_right
  have hcp : IsCoprime u v :=
    IsCoprime.of_add_mul_right_left (z:=1) (by simpa using huv.of_mul_right_right)
  by_cases huo : u % 2 = 1
  · obtain ⟨a,b,c,o,h,ha,hb⟩ := split4_odd hcp hm huo (by rwa [hs]) (by rwa [hs])
    exact ⟨a,b,c,o,h,by omega,.inl (by omega)⟩
  · obtain ⟨a,b,c,o,h,ha,hb⟩ := split4_odd hcp.symm ((mul_comm _ _).trans hm)
      (by omega) (by rwa [add_comm,hs]) (by rwa [add_comm,hs])
    exact ⟨a,b,c,o,h,by omega,.inr (by omega)⟩


private theorem shift4 {x y k : ℤ} (hc : IsCoprime x y)
    (h3 : ¬ (3:ℤ) ∣ x) (h5 : ¬ (5:ℤ) ∣ x)
    (ho : x % 2 = 1) (h8 : (8:ℤ) ∣ k*y^2) (hk : (15:ℤ) ∣ k) :
    IsCoprime (x^2+k*y^2) (45*y) ∧ (x^2+k*y^2) % 8 = 1 ∧ (x^2+k*y^2) % 3 = 1 := by
  have h15 : IsCoprime x 15 :=
    (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm.mul_right (hp5.coprime_iff_not_dvd.mpr h5).symm
  have hb : IsCoprime (x^2+k*y^2) (15*y) := by
    obtain ⟨m,hm⟩ := mul_dvd_mul hk (dvd_pow_self y (by decide : (2:ℕ) ≠ 0))
    rw [hm]
    exact (h15.mul_right hc).pow_left.add_mul_left_left _
  have hx : x^2 % 8 = 1 := by
    rw [sq,Int.mul_emod]
    rcases (show x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 by omega) with h|h|h|h <;>
      rw [h] <;> decide
  have h3' := FctCube9.Quad.sq_mod3 x (by omega)
  have h3k : (3:ℤ) ∣ k*y^2 := dvd_mul_of_dvd_left (by omega) _
  exact ⟨((hb.of_mul_right_left.pow_right (n:=2)).of_isCoprime_of_dvd_right
    (by decide : (45:ℤ) ∣ 15^2)).mul_right hb.of_mul_right_right,by omega,by omega⟩

private theorem not_five {v w r : ℤ} (hc : IsCoprime v w) (hr : G v w = r^2) :
    ¬(5:ℤ) ∣ v := by
  intro h
  have hv2 : (25:ℤ) ∣ v^2 := pow_dvd_pow_of_dvd h 2
  have hv4 : (25:ℤ) ∣ v^4 := dvd_trans hv2 (pow_dvd_pow v (by decide : 2≤4))
  have hvw : (25:ℤ) ∣ v^2*w^2 := dvd_mul_of_dvd_left hv2 _
  unfold G at hr
  rw [mul_assoc 30] at hr
  have hd : (5:ℤ) ∣ r := hp5.dvd_of_dvd_pow (by omega : (5:ℤ) ∣ r^2)
  have hd2 : (25:ℤ) ∣ r^2 := pow_dvd_pow_of_dvd hd 2
  have hw : (5:ℤ) ∣ w^4 := by omega
  exact FctCube9.Mordell.no_common hc hp5 h (hp5.dvd_of_dvd_pow hw)

private theorem primFour {v w a b : ℤ} (h3 : ¬ (3:ℤ) ∣ v) (h5 : ¬ (5:ℤ) ∣ v)
    (ha : v^2+15*w^2=a^4+45*b^4) : ¬(3:ℤ) ∣ a ∧ ¬(5:ℤ) ∣ a := by
  constructor
  · intro h
    have hd : (3:ℤ) ∣ a^4 := dvd_pow h (by decide)
    exact h3 (Int.prime_three.dvd_of_dvd_pow (by omega : (3:ℤ) ∣ v^2))
  · intro h
    have hd : (5:ℤ) ∣ a^4 := dvd_pow h (by decide)
    exact h5 (hp5.dvd_of_dvd_pow (by omega : (5:ℤ) ∣ v^2))

theorem reduceG {v w m r t : ℤ} (hc : IsCoprime v w) (h3 : ¬(3:ℤ) ∣ v)
    (hm : v=m^2) (hr : G v w = r^2) (ht : t^2=v*G v w+2*(w*H v w))
    (ho : v % 2 = 1) (he : w % 2 = 0) (hw : w ≠ 0) :
    ∃ a c d : ℤ, IsCoprime c d ∧ c % 2 = 1 ∧ d % 2 = 0 ∧ d ≠ 0 ∧
      ¬(3:ℤ) ∣ c ∧ ¬(5:ℤ) ∣ c ∧ a^2=G c d ∧ m^2=c^4-45*d^4 := by
  have h5 := not_five hc hr
  have h4 : (4:ℤ) ∣ w := dvd_trans (by decide) (moreG hm hr ht ho he)
  have h16 : (16:ℤ) ∣ w^2 := pow_dvd_pow_of_dvd h4 2
  obtain ⟨cp,h8,h3'⟩ := shift4 hc h3 h5 ho (by omega : (8:ℤ) ∣ 15*w^2) (by decide)
  have prod : (v^2+15*w^2)^2-r^2=180*w^4 := by unfold G at hr; linear_combination hr
  obtain ⟨a,b,cab,hao,hwab,ha,_⟩ := split4 cp prod h8 h3'
  obtain ⟨ha3,ha5⟩ := primFour h3 h5 ha
  have hb4 : (4:ℤ) ∣ b := by
    have h2 : IsCoprime (2:ℤ) a := Int.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hab : (4:ℤ) ∣ a*b := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hwab with h|h <;> omega
    exact (h2.pow_left (m:=2)).dvd_of_dvd_mul_left hab
  obtain ⟨B,hB⟩ := (show (2:ℤ) ∣ b by omega)
  have hb2 : (2:ℤ) ∣ B := by omega
  have hB4 : (4:ℤ) ∣ B^2 := pow_dvd_pow_of_dvd hb2 2
  have caB : IsCoprime a B := cab.of_isCoprime_of_dvd_right ⟨2, by omega⟩
  obtain ⟨cp',h8',h3''⟩ := shift4 caB ha3 ha5 hao (by omega : (8:ℤ) ∣ (-30)*B^2) (by decide)
  have prod' : (a^2+(-30)*B^2)^2-v^2=180*B^4 := by
    rw [hB] at ha hwab
    linear_combination -ha + 15*hwab
  obtain ⟨c,d,ccd,hco,hBcd,ha',hv⟩ := split4 cp' prod' h8' h3''
  have hd : d % 2 = 0 := by
    have h : (2:ℤ) ∣ c*d := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hBcd with h|h <;> omega
    exact Int.emod_eq_zero_of_dvd ((Int.prime_two.dvd_or_dvd h).resolve_left (by omega))
  have hd' : d ≠ 0 := by
    rintro rfl
    simp only [mul_zero,zero_pow (by decide : (2:ℕ)≠0)] at hBcd
    have h : B = 0 := by nlinarith
    simp [h] at hB
    simp [hB] at hwab
    exact hw hwab
  have hc3 : ¬(3:ℤ) ∣ c := by
    intro h
    have hd : (3:ℤ) ∣ c^4 := dvd_pow h (by decide)
    omega
  have hc5 : ¬(5:ℤ) ∣ c := by
    intro h
    have hd : (5:ℤ) ∣ c^4 := dvd_pow h (by decide)
    exact ha5 (hp5.dvd_of_dvd_pow (by omega : (5:ℤ) ∣ a^2))
  refine ⟨a,c,d,ccd,hco,hd,hd',hc3,hc5,?_,?_⟩
  · unfold G; linear_combination ha' + 30*hBcd
  · rw [←hm]
    rcases hv with h|h
    · exact h
    have hcc : c^4 % 3 = 1 := by
      rcases (fourth_residue c).2 with h0|h1
      · exact False.elim (hc3 (Int.prime_three.dvd_of_dvd_pow (Int.dvd_of_emod_eq_zero h0)))
      exact h1
    have hmm : m^2 % 3 = 1 := FctCube9.Quad.sq_mod3 m (by
      intro h
      have hd : (3:ℤ) ∣ m^2 := dvd_pow (Int.dvd_of_emod_eq_zero h) (by decide)
      omega)
    omega

end FctCube15
