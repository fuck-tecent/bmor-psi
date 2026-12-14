import Conjectures.Goldbach.FctCube9.APBranches
namespace FctCube9.AP

theorem imprimitive {a b z : ℤ} (hc : ¬ IsCoprime a b)
    (hb : b≠0) (hz : z≠0) (he : a*(a^2+3*b^2)=z^3) : Child z := by
  have hg : (Int.gcd a b:ℤ).natAbs ≠ 1 := by
    simpa [Int.isCoprime_iff_gcd_eq_one] using hc
  obtain ⟨p,hp,hpg⟩ := Int.exists_prime_and_dvd hg
  have hpa := hpg.trans (Int.gcd_dvd_left _ _)
  have hpb := hpg.trans (Int.gcd_dvd_right _ _)
  have hpz : p∣z := hp.dvd_of_dvd_pow (n:=3) (by rw [← he]; exact dvd_mul_of_dvd_left hpa _)
  obtain ⟨j,rfl⟩ := hpa
  obtain ⟨k,rfl⟩ := hpb
  obtain ⟨l,rfl⟩ := hpz
  have he' : j*(j^2+3*k^2)=l^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne_zero)
    linear_combination he
  have hl : l≠0 := right_ne_zero_of_mul hz
  have hk : k≠0 := right_ne_zero_of_mul hb
  refine ⟨j+k,j-k,l,?_,by omega,hl,?_⟩
  · linear_combination 2*he'
  · rw [Int.natAbs_mul]
    simpa using Nat.mul_lt_mul_of_pos_right
      ((Int.prime_iff_natAbs_prime.mp hp).one_lt) (Int.natAbs_pos.mpr hl)

theorem child (hp : NormParam) {x y z : ℤ} (hxy : x≠y) (hz : z≠0)
    (he : x^3+y^3=2*z^3) : Child z := by
  have hpx := mod2_cu x
  have hpy := mod2_cu y
  let a := (x+y)/2
  let b := (x-y)/2
  have hx : x=a+b := by unfold a b; omega
  have hy : y=a-b := by unfold a b; omega
  have he' : a*(a^2+3*b^2)=z^3 := by
    rw [hx,hy] at he
    apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
    linear_combination he
  have hb : b≠0 := by omega
  have ha : a≠0 := by
    intro h
    rw [h,zero_mul] at he'
    exact pow_ne_zero 3 hz he'.symm
  by_cases hc : IsCoprime a b
  · have ho := opposite hc he'
    by_cases h3 : (3:ℤ)∣a
    · exact second hp hc ho ha hb h3 he'
    · exact first hp hc ho ha hb h3 he'
  · exact imprimitive hc hb hz he'

theorem ap3 (hp : NormParam) (x y z : ℤ) (he : x^3+y^3=2*z^3) : x=y ∨ z=0 := by
  by_contra! h
  obtain ⟨u,v,w,he',hu,hw,hl⟩ := child hp h.1 h.2 he
  exact (ap3 hp u v w he').elim hu hw
termination_by z.natAbs
decreasing_by exact hl



end FctCube9.AP
