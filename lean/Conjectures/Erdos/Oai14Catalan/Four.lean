import Conjectures.Erdos.Oai14Catalan.Triangle

namespace CatalanFour

theorem triangle_comm {a b c : ℤ} (h : Triangle a b c) : Triangle b a c := by
  rcases h with ⟨ha,hb,hc,he,q,hq⟩
  exact ⟨hb,ha,hc,by nlinarith, q,by simpa only [mul_comm] using hq⟩

theorem triangle_divide {a b c p : ℤ} (hp : 0 < p)
    (h : Triangle (p*a) (p*b) (p*c)) : Triangle a b c := by
  rcases h with ⟨ha,hb,hc,he,q,hq⟩
  have ha' : 0 < a := (mul_pos_iff_of_pos_left hp).mp ha
  have hb' : 0 < b := (mul_pos_iff_of_pos_left hp).mp hb
  have hc' : 0 < c := (mul_pos_iff_of_pos_left hp).mp hc
  have eqn : a ^ 2 + b ^ 2 = c ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
    calc
      p ^ 2 * (a ^ 2 + b ^ 2) = (p*a)^2+(p*b)^2 := by ring
      _ = (p*c)^2 := he
      _ = p ^ 2 * c ^ 2 := by ring
  refine ⟨ha',hb',hc',eqn,⟨q/(p:ℚ),?_⟩⟩
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast at hq
  field_simp
  nlinarith [hq]

theorem odd_smaller {a b c : ℤ} (h : Triangle a b c)
    (hcop : Int.gcd a b = 1) (haodd : a % 2 = 1) :
    ∃ a' b' c' : ℤ, Triangle a' b' c' ∧ c' < c := by
  rcases h with ⟨ha,hb,hc,he,q,hq⟩
  have ht : PythagoreanTriple a b c := by simpa only [PythagoreanTriple,sq] using he
  obtain ⟨m,n,ea,eb,ec,mn,par,hm0⟩ := ht.coprime_classification' hcop haodd hc
  have hm : 0 < m := by
    by_contra hn
    have ez : m = 0 := by omega
    rw [ez] at eb
    simp at eb
    omega
  have hn : 0 < n := by
    by_contra hnn
    have hnn0 : n ≤ 0 := by omega
    have hnprod := mul_nonpos_of_nonneg_of_nonpos hm.le hnn0
    nlinarith [eb]
  have hmn : n < m := by nlinarith [ea]
  have cop2 : Int.gcd (m^2-n^2) (2*m*n) = 1 := by simpa only [ea,eb] using hcop
  have ea' : (a : ℚ) = (m : ℚ)^2 - n^2 := by exact_mod_cast ea
  have eb' : (b : ℚ) = 2*(m : ℚ)*n := by exact_mod_cast eb
  rw [ea',eb'] at hq
  have ar : (m : ℚ)*n*(m^2-n^2) = q^2 := by nlinarith [hq]
  obtain ⟨a',b',c',hnew,hl⟩ := smaller_triangle hn hmn mn cop2 par q ar
  exact ⟨a',b',c',hnew,by simpa only [ec] using hl⟩

theorem no_triangle (a b c : ℤ) (ht : Triangle a b c) : False := by
  suffices bad : ∀ N : ℕ, ∀ a b c : ℤ, c.natAbs = N → Triangle a b c → False by
    exact bad c.natAbs a b c rfl ht
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b c hc ht
    obtain ⟨a',b',c',tn,hl⟩ : ∃ a' b' c' : ℤ, Triangle a' b' c' ∧ c' < c := by
      by_cases cop : Int.gcd a b = 1
      · rcases Int.emod_two_eq_zero_or_one a with ea | ea
        · have eb : b % 2 = 1 := by
            rcases Int.emod_two_eq_zero_or_one b with eb | eb
            · have d : (2 : ℤ) ∣ (Int.gcd a b : ℤ) :=
                Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero ea) (Int.dvd_of_emod_eq_zero eb)
              rw [cop] at d
              norm_num at d
            · exact eb
          exact odd_smaller (triangle_comm ht) (by simpa only [Int.gcd_comm] using cop) eb
        · exact odd_smaller ht cop ea
      · change ¬ a.natAbs.Coprime b.natAbs at cop
        obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp cop
        obtain ⟨a1,rfl⟩ := Int.natCast_dvd.mpr hpa
        obtain ⟨b1,rfl⟩ := Int.natCast_dvd.mpr hpb
        have hpc : (p : ℤ) ∣ c := by
          apply (Int.pow_dvd_pow_iff two_ne_zero).mp
          rw [← ht.2.2.2.1]
          refine ⟨a1^2+b1^2,?_⟩
          ring
        obtain ⟨c1,rfl⟩ := hpc
        have hpp : (0 : ℤ) < p := by exact_mod_cast hp.pos
        have hnew := triangle_divide hpp ht
        refine ⟨a1,b1,c1,hnew,?_⟩
        have hpp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
        nlinarith [hnew.2.2.1]
    have hlt : c'.natAbs < c.natAbs := by
      apply Int.ofNat_lt.mp
      rwa [← Int.eq_natAbs_of_nonneg tn.2.2.1.le,
        ← Int.eq_natAbs_of_nonneg ht.2.2.1.le]
    exact ih c'.natAbs (by simpa only [hc] using hlt) a' b' c' rfl tn

theorem common_integers (a b c : ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ A B C : ℤ,
      (A : ℚ) = a*D ∧ (B : ℚ) = b*D ∧ (C : ℚ) = c*D := by
  let D := a.den * b.den * c.den
  have repr (q : ℚ) : (q.num : ℚ) = q * q.den :=
    (div_eq_iff (by positivity : (q.den : ℚ) ≠ 0)).mp (Rat.num_div_den q)
  refine ⟨D,by dsimp [D]; positivity,
    a.num*b.den*c.den,a.den*b.num*c.den,a.den*b.den*c.num,?_,?_,?_⟩
  · push_cast
    rw [repr]
    dsimp [D]
    push_cast
    ring
  · push_cast
    rw [repr]
    dsimp [D]
    push_cast
    ring
  · push_cast
    rw [repr]
    dsimp [D]
    push_cast
    ring

theorem no_rat_triangle {a b c q : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : a^2+b^2=c^2) (hq : a*b=2*q^2) : False := by
  obtain ⟨D,hD,A,B,C,eA,eB,eC⟩ := common_integers a b c
  have hd : (0 : ℚ) < D := by exact_mod_cast hD
  have hA : 0 < A := by
    have : (0 : ℚ) < A := by rw [eA]; positivity
    exact_mod_cast this
  have hB : 0 < B := by
    have : (0 : ℚ) < B := by rw [eB]; positivity
    exact_mod_cast this
  have hC : 0 < C := by
    have : (0 : ℚ) < C := by rw [eC]; positivity
    exact_mod_cast this
  apply no_triangle A B C
  refine ⟨hA,hB,hC,?_,⟨q*D,?_⟩⟩
  · apply Rat.intCast_injective
    push_cast
    rw [eA,eB,eC]
    linear_combination (D:ℚ)^2*he
  · rw [eA,eB]
    linear_combination (D:ℚ)^2*hq

theorem not_rat_fermat42 {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : a^4+b^4=c^2) : False := by
  obtain ⟨D,hD,A,B,C,eA,eB,eC⟩ := common_integers a b c
  have hd : (D : ℚ) ≠ 0 := by positivity
  have hA : A ≠ 0 := by
    intro h
    have : a*(D:ℚ)=0 := by simpa only [h,Int.cast_zero] using eA.symm
    exact (mul_ne_zero ha hd) this
  have hB : B ≠ 0 := by
    intro h
    have : b*(D:ℚ)=0 := by simpa only [h,Int.cast_zero] using eB.symm
    exact (mul_ne_zero hb hd) this
  apply not_fermat_42 hA hB (c:=C*D)
  apply Rat.intCast_injective
  push_cast
  rw [eA,eB,eC]
  linear_combination (D:ℚ)^4*he

theorem sum_four_square {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : x^2+y^4=1) : False := by
  have hx2 : 0 < x^2 := sq_pos_of_ne_zero hx
  have hy2 : 0 < y^2 := sq_pos_of_ne_zero hy
  apply no_rat_triangle (a:=2*y^2) (b:=x^2) (c:=1+y^4) (q:=x*y)
    (by positivity) hx2 (by positivity)
  · linear_combination (x^2-y^4+1)*he
  · ring

theorem no_four (x y u v : ℚ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : |u| = 1) (hv : |v| = 1) (he : u*x^2+v*y^4=1) : False := by
  rcases eq_or_eq_neg_of_abs_eq hu with rfl | rfl <;>
    rcases eq_or_eq_neg_of_abs_eq hv with rfl | rfl <;>
    simp only [one_mul,neg_one_mul] at he
  · exact sum_four_square hx hy he
  · exact not_rat_fermat42 (a:=1) (b:=y) (c:=x) (by norm_num) hy (by linarith)
  · apply sum_four_square (x:=x/y^2) (y:=1/y)
      (div_ne_zero hx (pow_ne_zero 2 hy)) (div_ne_zero (by norm_num) hy)
    field_simp
    nlinarith [he]
  · nlinarith [sq_nonneg x,sq_nonneg (y^2)]

end CatalanFour
