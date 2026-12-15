import Conjectures.Goldbach.Anon16Fermat5p17.BField
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

section
noncomputable section
namespace F517Real.Digits

def Digit (i : ℕ) (u : R) : Prop :=
  ∃ e : R, ¬ lam ∣ e ∧ u = 1 + lam^i*e

theorem mk_digit {i : ℕ} (hi : i+1 ≤ 8) (u : R) (c : ℤ) (hc : ¬ (17:ℤ) ∣ c)
    (d w : R) (h : u = 1 + lam^i*(c:R) + lam^(i+1)*w + 17*d) : Digit i u := by
  obtain ⟨t,ht⟩ := dvd_trans (pow_dvd_pow lam hi) lam_ramified.dvd
  refine ⟨c+lam*(w+t*d),?_,?_⟩
  · intro hd
    apply hc
    apply (lam_dvd_iff c).mp
    simpa only [add_sub_cancel_right] using dvd_sub hd (dvd_mul_right lam (w+t*d))
  · rw [h,ht,pow_succ]
    ring

theorem power {i : ℕ} (hi : 0 < i) {u : R} (h : Digit i u) (a : ℕ) :
    ∃ e : R, ¬ lam ∣ e ∧ ∃ t : R, u^a=1+lam^i*(a*e+lam*t) := by
  obtain ⟨e,he,rfl⟩ := h
  refine ⟨e,he,?_⟩
  obtain ⟨b,hb⟩ := dvd_pow_self lam hi.ne'
  induction a with
  | zero => exact ⟨0,by simp⟩
  | succ a ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+b*e*(a*e+lam*t),?_⟩
    rw [pow_succ,ht,Nat.cast_succ,hb]
    ring

theorem near {i : ℕ} (hi : 0 < i) {u : R} (h : Digit i u) (a : ℕ) :
    lam^i ∣ u^a - 1 := by
  obtain ⟨e,_,t,ht⟩ := power hi h a
  rw [ht,add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem sep {i : ℕ} (hi : 0 < i) {u : R} (h : Digit i u)
    {a : ℕ} (ha : a<17) (hd : lam^(i+1) ∣ u^a - 1) : a=0 := by
  obtain ⟨e,he,t,ht⟩ := power hi h a
  rw [ht,add_sub_cancel_left,pow_succ] at hd
  have hm := (mul_dvd_mul_iff_left (pow_ne_zero _ lam_prime.ne_zero)).mp hd
  have hd' : lam ∣ (a:R)*e := by
    simpa only [add_sub_cancel_right] using dvd_sub hm (dvd_mul_right lam t)
  have hc := (lam_dvd_iff a).mp (by rw [Int.cast_natCast]; exact (lam_prime.dvd_or_dvd hd').resolve_right he)
  omega

theorem mul_near {d x y : R} (hx : d ∣ x-1) (hy : d ∣ y-1) : d ∣ x*y-1 := by
  rw [show x*y-1 = (x-1)*y+(y-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hx _) hy

theorem peel {i : ℕ} (hi : 0 < i) (hj : i+1 ≤ 8) {u : R} (hu : IsUnit u)
    (h : Digit i u) {x y : R} (hx : lam^(i+1) ∣ x-1) (hy : lam^(i+1) ∣ y-1)
    {a b : Fin 17} (hd : lam^8 ∣ u^a.val*x-u^b.val*y) :
    a=b ∧ lam^8 ∣ x-y := by
  have hd' : lam^(i+1) ∣ u^a.val-u^b.val := by
    rw [show u^a.val-u^b.val = u^a.val*x-u^b.val*y-u^a.val*(x-1)+u^b.val*(y-1) by ring]
    exact dvd_add (dvd_sub ((pow_dvd_pow lam hj).trans hd) (dvd_mul_of_dvd_right hx _))
      (dvd_mul_of_dvd_right hy _)
  have step {a b : Fin 17} (hab : b.val ≤ a.val) (hh : lam^(i+1) ∣ u^a.val-u^b.val) : a=b := by
    have he : u^a.val-u^b.val = (u^(a.val-b.val)-1)*u^b.val := by
      rw [sub_mul,←pow_add,Nat.sub_add_cancel hab,one_mul]
    rw [he] at hh
    have hd'' := (hu.pow b.val).dvd_mul_right.mp hh
    have := sep hi h (a:=a.val-b.val) (by omega) hd''
    omega
  have he : a=b := by
    rcases le_total b.val a.val with hh|hh
    · exact step hh hd'
    · exact (step hh (dvd_sub_comm.mp hd')).symm
  subst b
  rw [←mul_sub] at hd
  exact ⟨rfl,(hu.pow a.val).dvd_mul_left.mp hd⟩

theorem rational_pow (x : R) : ∃ n : ℤ, lam^8 ∣ x^17-n := by
  obtain ⟨n,y,hy⟩ := lam_residue x
  let a : R := n
  let b := lam*y
  have he : x = a+b := by unfold a b; linear_combination hy
  refine ⟨n^17,?_⟩
  rw [he,Int.cast_pow]
  change lam^8 ∣ (a+b)^17-a^17
  rw [show (a+b)^17-a^17 = b^17+17*(1*a^16*b^1+
    8*a^15*b^2+
    40*a^14*b^3+
    140*a^13*b^4+
    364*a^12*b^5+
    728*a^11*b^6+
    1144*a^10*b^7+
    1430*a^9*b^8+
    1430*a^8*b^9+
    1144*a^7*b^10+
    728*a^6*b^11+
    364*a^5*b^12+
    140*a^4*b^13+
    40*a^3*b^14+
    8*a^2*b^15+
    1*a^1*b^16) by ring]
  exact dvd_add ((pow_dvd_pow lam (by decide : 8≤17)).trans (pow_dvd_pow_of_dvd
    (dvd_mul_right lam y) _)) (dvd_mul_of_dvd_left lam_ramified.dvd _)

theorem rigid {x y t : R} (hx : lam ∣ x-1) (hy : lam ∣ y-1)
    (he : x=y*t) (ht : ∃ n : ℤ, lam^8 ∣ t-n) : lam^8 ∣ x-y := by
  obtain ⟨n,hn⟩ := ht
  have hn' : lam ∣ ((n-1:ℤ):R) := by
    rw [Int.cast_sub,Int.cast_one]
    rw [show (n:R)-1=x-1-(y-1)*t-(t-n) by rw [he];ring]
    exact dvd_sub (dvd_sub hx (dvd_mul_of_dvd_left hy _))
      ((dvd_pow_self lam (by decide : 8≠0)).trans hn)
  have h6 : lam^8 ∣ (n:R)-1 := by
    obtain ⟨k,hk⟩ := (lam_dvd_iff _).mp hn'
    apply lam_ramified.dvd.trans
    exact ⟨k,by exact_mod_cast hk⟩
  rw [he,show y*t-y=y*((t-n)+((n:R)-1)) by ring]
  exact dvd_mul_of_dvd_right (dvd_add hn h6) _

end F517Real.Digits
end
end

section
noncomputable section
namespace F517Real.Digits

theorem unit1 : ∃ u : Rˣ, Digit 1 (u:R) := by
  let x : R := 1+9*lam-165*lam^2+378*lam^3-351*lam^4+159*lam^5-35*lam^6+3*lam^7
  let y : R := 103-672*lam+1538*lam^2-1544*lam^3+728*lam^4-159*lam^5+13*lam^6
  have he : x*y=1 := by
    unfold x y
    linear_combination (6+87*lam-473*lam^2+602*lam^3-269*lam^4+39*lam^5) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 1 x
  refine mk_digit (by decide) _ 9 (by decide) (0) (-165+378*lam-351*lam^2+159*lam^3-35*lam^4+3*lam^5) ?_
  unfold x
  norm_num
  ring

theorem unit2 : ∃ u : Rˣ, Digit 2 (u:R) := by
  let x : R := -390+4471*lam-13992*lam^2+18325*lam^3-11851*lam^4+4011*lam^5-682*lam^6+46*lam^7
  let y : R := 630-8262*lam+18718*lam^2-18053*lam^3+9030*lam^4-2462*lam^5+348*lam^6-20*lam^7
  have he : x*y=1 := by
    unfold x y
    linear_combination (-14453+181794*lam-332292*lam^2+239456*lam^3-83192*lam^4+14008*lam^5-920*lam^6) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 2 x
  refine mk_digit (by decide) _ 16 (by decide) (-23+263*lam-824*lam^2) (18325-11851*lam+4011*lam^2-682*lam^3+46*lam^4) ?_
  unfold x
  norm_num
  ring

theorem unit3 : ∃ u : Rˣ, Digit 3 (u:R) := by
  let x : R := 103-1088*lam+2805*lam^2-3107*lam^3+1786*lam^4-560*lam^5+91*lam^6-6*lam^7
  let y : R := 35-306*lam+884*lam^2-1143*lam^3+747*lam^4-256*lam^5+44*lam^6-3*lam^7
  have he : x*y=1 := by
    unfold x y
    linear_combination (212-1550*lam+3211*lam^2-2764*lam^3+1151*lam^4-231*lam^5+18*lam^6) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 3 x
  refine mk_digit (by decide) _ 4 (by decide) (6-64*lam+165*lam^2-183*lam^3) (1786-560*lam+91*lam^2-6*lam^3) ?_
  unfold x
  norm_num
  ring

theorem unit4 : ∃ u : Rˣ, Digit 4 (u:R) := by
  let x : R := 1+17*lam-221*lam^2+578*lam^3-535*lam^4+221*lam^5-42*lam^6+3*lam^7
  let y : R := -220+2635*lam-8925*lam^2+12903*lam^3-9308*lam^4+3502*lam^5-655*lam^6+48*lam^7
  have he : x*y=1 := by
    unfold x y
    linear_combination (-13-221*lam+2864*lam^2-7109*lam^3+5427*lam^4-1533*lam^5+144*lam^6) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 4 x
  refine mk_digit (by decide) _ 9 (by decide) (1*lam-13*lam^2+34*lam^3-32*lam^4) (221-42*lam+3*lam^2) ?_
  unfold x
  norm_num
  ring

theorem unit5 : ∃ u : Rˣ, Digit 5 (u:R) := by
  let x : R := 69-765*lam+2176*lam^2-2312*lam^3+986*lam^4-125*lam^5-18*lam^6+4*lam^7
  let y : R := -4691+14926*lam-12903*lam^2+1938*lam^3+2567*lam^4-1439*lam^5+290*lam^6-21*lam^7
  have he : x*y=1 := by
    unfold x y
    linear_combination (-19040+43197*lam-6445*lam^2-11249*lam^3+3515*lam^4+110*lam^5-84*lam^6) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 5 x
  refine mk_digit (by decide) _ 11 (by decide) (4-45*lam+128*lam^2-136*lam^3+58*lam^4-8*lam^5) (-18+4*lam) ?_
  unfold x
  norm_num
  ring

theorem unit6 : ∃ u : Rˣ, Digit 6 (u:R) := by
  let x : R := 1888-19397*lam+46308*lam^2-49504*lam^3+28101*lam^4-8806*lam^5+1440*lam^6-96*lam^7
  let y : R := -441-6902*lam+32589*lam^2-48178*lam^3+32453*lam^4-11084*lam^5+1875*lam^6-125*lam^7
  have he : x*y=1 := by
    unfold x y
    linear_combination (-48977-851071*lam+2137376*lam^2-1890485*lam^3+784814*lam^4-156000*lam^5+12000*lam^6) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 6 x
  refine mk_digit (by decide) _ 12 (by decide) (111-1141*lam+2724*lam^2-2912*lam^3+1653*lam^4-518*lam^5+84*lam^6) (-96) ?_
  unfold x
  norm_num
  ring

theorem unit7 : ∃ u : Rˣ, Digit 7 (u:R) := by
  let x : R := 2170900035-25306504963*lam+82542390597*lam^2-115438195088*lam^3+81167495384*lam^4-30173307157*lam^5+5665512072*lam^6-423053983*lam^7
  let y : R := 14400127900-150027299522*lam+339507198781*lam^2-338364006360*lam^3+177334017583*lam^4-50973289940*lam^5+7612137498*lam^6-462122655*lam^7
  have he : x*y=1 := by
    unfold x y
    linear_combination (1838896362477322147-18528018823945666646*lam+37037407560602278387*lam^2-30844321999178188083*lam^3+12615748447949798963*lam^4-2514958461170902989*lam^5+195502829832284865*lam^6) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 7 x
  refine mk_digit (by decide) _ 10 (by decide) (127700002-1488617939*lam+4855434741*lam^2-6790482064*lam^3+4774558552*lam^4-1774900421*lam^5+333265416*lam^6-24885529*lam^7) (0) ?_
  unfold x
  norm_num
  ring

end F517Real.Digits
end
end

section
noncomputable section
namespace F517Real.Digits
open NumberField NumberField.InfinitePlace

theorem real_places : nrRealPlaces K = 8 := (IsTotallyReal.finrank K).symm.trans degree

theorem tor (x : NumberField.Units.torsion K) : x.val^17 = x.val := by
  by_cases! hc : 2 < orderOf x.val
  · rw [← orderOf_units] at hc
    have hroot := (IsPrimitiveRoot.orderOf (x.val:R)).map_of_injective
      (f:=algebraMap R K) (IsFractionRing.injective R K)
    linarith [IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc hroot,real_places]
  · interval_cases hi : orderOf x.val
    · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)]
    · rw [orderOf_eq_one_iff.1 hi, one_pow]
    · have he := pow_orderOf_eq_one x.val
      rw [hi] at he
      rw [show (17:ℕ)=2*8+1 by decide,pow_succ,pow_mul,he,one_pow,one_mul]

abbrev Bucket := Fin (NumberField.Units.rank K) → Fin 17

theorem card : Fintype.card Bucket = 17^7 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,NumberField.Units.rank,
    card_eq_nrRealPlaces_add_nrComplexPlaces,real_places,IsTotallyReal.nrComplexPlaces_eq_zero]

def represent (c : Bucket) : Rˣ :=
  ∏ i, NumberField.Units.fundSystem K i ^ (c i).val

theorem decomp (u : Rˣ) : ∃ c : Bucket, ∃ v : Rˣ, u = represent c * v^17 := by
  obtain ⟨⟨ζ,e⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  refine ⟨fun i => ⟨(e i % 17).toNat,by omega⟩,
    ζ.val * ∏ i, NumberField.Units.fundSystem K i ^ (e i / 17),?_⟩
  change u = ζ.val * ∏ i, NumberField.Units.fundSystem K i ^ (e i) at hu
  rw [hu,represent,mul_pow,tor,mul_left_comm _ ζ.val,←Finset.prod_pow,←Finset.prod_mul_distrib]
  apply congrArg (ζ.val * ·)
  apply Finset.prod_congr rfl
  intro i _
  dsimp only
  rw [←zpow_natCast,←zpow_natCast,←zpow_mul,←zpow_add]
  congr 1
  norm_num
  omega

theorem cover {I : Type} [Fintype I] (hc : Fintype.card I = 17^7)
    (f : I → Rˣ) (hinj : ∀ i j (v : Rˣ), f i = f j * v^17 → i=j)
    (u : Rˣ) : ∃ i, ∃ v : Rˣ, f i = u * v^17 := by
  classical
  choose t v hv using fun i => decomp (f i)
  have hi : Function.Injective t := by
    intro i j he
    apply hinj i j (v i/v j)
    rw [hv i,hv j,he,div_pow]
    simp [mul_assoc]
  have hs := ((Fintype.bijective_iff_injective_and_card t).mpr ⟨hi,hc.trans card.symm⟩).2
  obtain ⟨c,w,hw⟩ := decomp u
  obtain ⟨i,hi'⟩ := hs c
  refine ⟨i,v i/w,?_⟩
  rw [hw,hv i,hi',div_pow]
  simp [mul_assoc]

end F517Real.Digits
end
end

section
noncomputable section
namespace F517Real
open Digits

/-- Kummer's primary unit criterion for the real subfield of conductor 17.
The seven units below have respective depths one through seven at λ.
Comparison of the first differing coefficient distinguishes all 17^7 products. -/
theorem primary {x : R} (hx : IsUnit x) (h : ∃ n : ℤ, (17:R) ∣ x - n) : ∃ y : R, x = y^17 := by
  let I := Fin 17 × Fin 17 × Fin 17 × Fin 17 × Fin 17 × Fin 17 × Fin 17
  have hc : Fintype.card I = 17^7 := by
    simp only [I,Fintype.card_prod,Fintype.card_fin]
    decide
  obtain ⟨u1,hu1⟩ := unit1
  obtain ⟨u2,hu2⟩ := unit2
  obtain ⟨u3,hu3⟩ := unit3
  obtain ⟨u4,hu4⟩ := unit4
  obtain ⟨u5,hu5⟩ := unit5
  obtain ⟨u6,hu6⟩ := unit6
  obtain ⟨u7,hu7⟩ := unit7
  let f : I → Rˣ := fun a => u1 ^ a.1.val * (u2 ^ a.2.1.val * (u3 ^ a.2.2.1.val * (u4 ^ a.2.2.2.1.val * (u5 ^ a.2.2.2.2.1.val * (u6 ^ a.2.2.2.2.2.1.val * (u7 ^ a.2.2.2.2.2.2.val * (1)))))))

  have h8 (_ : I) : lam^8 ∣ (1:R)-1 := by simp
  have h7 (a : I) : lam^7 ∣ (u7:R) ^ a.2.2.2.2.2.2.val * (1)-1 :=
    mul_near (near (by decide) hu7 _) ((pow_dvd_pow lam (by decide : 7 ≤ 8)).trans (h8 a))
  have h6 (a : I) : lam^6 ∣ (u6:R) ^ a.2.2.2.2.2.1.val * ((u7:R) ^ a.2.2.2.2.2.2.val * (1))-1 :=
    mul_near (near (by decide) hu6 _) ((pow_dvd_pow lam (by decide : 6 ≤ 7)).trans (h7 a))
  have h5 (a : I) : lam^5 ∣ (u5:R) ^ a.2.2.2.2.1.val * ((u6:R) ^ a.2.2.2.2.2.1.val * ((u7:R) ^ a.2.2.2.2.2.2.val * (1)))-1 :=
    mul_near (near (by decide) hu5 _) ((pow_dvd_pow lam (by decide : 5 ≤ 6)).trans (h6 a))
  have h4 (a : I) : lam^4 ∣ (u4:R) ^ a.2.2.2.1.val * ((u5:R) ^ a.2.2.2.2.1.val * ((u6:R) ^ a.2.2.2.2.2.1.val * ((u7:R) ^ a.2.2.2.2.2.2.val * (1))))-1 :=
    mul_near (near (by decide) hu4 _) ((pow_dvd_pow lam (by decide : 4 ≤ 5)).trans (h5 a))
  have h3 (a : I) : lam^3 ∣ (u3:R) ^ a.2.2.1.val * ((u4:R) ^ a.2.2.2.1.val * ((u5:R) ^ a.2.2.2.2.1.val * ((u6:R) ^ a.2.2.2.2.2.1.val * ((u7:R) ^ a.2.2.2.2.2.2.val * (1)))))-1 :=
    mul_near (near (by decide) hu3 _) ((pow_dvd_pow lam (by decide : 3 ≤ 4)).trans (h4 a))
  have h2 (a : I) : lam^2 ∣ (u2:R) ^ a.2.1.val * ((u3:R) ^ a.2.2.1.val * ((u4:R) ^ a.2.2.2.1.val * ((u5:R) ^ a.2.2.2.2.1.val * ((u6:R) ^ a.2.2.2.2.2.1.val * ((u7:R) ^ a.2.2.2.2.2.2.val * (1))))))-1 :=
    mul_near (near (by decide) hu2 _) ((pow_dvd_pow lam (by decide : 2 ≤ 3)).trans (h3 a))
  have h1 (a : I) : lam^1 ∣ (u1:R) ^ a.1.val * ((u2:R) ^ a.2.1.val * ((u3:R) ^ a.2.2.1.val * ((u4:R) ^ a.2.2.2.1.val * ((u5:R) ^ a.2.2.2.2.1.val * ((u6:R) ^ a.2.2.2.2.2.1.val * ((u7:R) ^ a.2.2.2.2.2.2.val * (1)))))))-1 :=
    mul_near (near (by decide) hu1 _) ((pow_dvd_pow lam (by decide : 1 ≤ 2)).trans (h2 a))

  have hf (a : I) : lam ∣ (f a : R)-1 := by
    simpa only [f,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_one,pow_one] using h1 a
  have inj (a b : I) (hd : lam^8 ∣ (f a : R)-(f b : R)) : a=b := by
    simp only [f,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_one] at hd
    obtain ⟨he1,hd⟩ := peel (by decide) (by decide) u1.isUnit hu1 (h2 a) (h2 b) hd
    obtain ⟨he2,hd⟩ := peel (by decide) (by decide) u2.isUnit hu2 (h3 a) (h3 b) hd
    obtain ⟨he3,hd⟩ := peel (by decide) (by decide) u3.isUnit hu3 (h4 a) (h4 b) hd
    obtain ⟨he4,hd⟩ := peel (by decide) (by decide) u4.isUnit hu4 (h5 a) (h5 b) hd
    obtain ⟨he5,hd⟩ := peel (by decide) (by decide) u5.isUnit hu5 (h6 a) (h6 b) hd
    obtain ⟨he6,hd⟩ := peel (by decide) (by decide) u6.isUnit hu6 (h7 a) (h7 b) hd
    obtain ⟨he7,_⟩ := peel (by decide) (by decide) u7.isUnit hu7 (h8 a) (h8 b) hd

    exact Prod.ext he1 (Prod.ext he2 (Prod.ext he3 (Prod.ext he4 (Prod.ext he5 (Prod.ext he6 he7)))))
  have hi (a b : I) (v : Rˣ) (e : f a = f b * v^17) : a=b := by
    apply inj
    exact rigid (hf a) (hf b) (by rw [e,Units.val_mul,Units.val_pow_eq_pow_val]) (rational_pow (v:R))
  obtain ⟨a,v,he⟩ := cover hc f hi hx.unit
  have hval : (f a:R) = x*(v:R)^17 := by
    rw [he,Units.val_mul,Units.val_pow_eq_pow_val,hx.unit_spec]
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := rational_pow (v:R)
  have ht : lam^8 ∣ (f a:R)-((n*m:ℤ):R) := by
    rw [hval,Int.cast_mul,show x*(v:R)^17-(n:R)*m=(x-n)*(v:R)^17+n*((v:R)^17-m) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (lam_ramified.dvd.trans hn) _) (dvd_mul_of_dvd_right hm _)
  let z : I := (0,0,0,0,0,0,0)
  have hz : f z = 1 := by simp [f,z]
  have ha : a=z := inj _ _ (rigid (hf a) (hf z) (t:=(f a:R))
    (by rw [hz,Units.val_one,one_mul]) ⟨n*m,ht⟩)
  have hunit : hx.unit = (v⁻¹)^17 := by
    rw [ha,hz] at he
    rw [inv_pow,eq_inv_iff_mul_eq_one]
    exact he.symm
  exact ⟨↑v⁻¹,by rw [←hx.unit_spec,hunit,Units.val_pow_eq_pow_val]⟩

end F517Real
end
end
