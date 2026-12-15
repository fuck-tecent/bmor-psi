import Conjectures.Goldbach.Anon16Fermat7p11.Part13HeightMinors

noncomputable section
namespace F711.HeightData.Pair
open Polynomial Descent D0
open scoped nonZeroDivisors

variable {p : K[X]} (a b c : Pair p)

def gen : Bool → Coord p
  | false => base p a.u
  | true => sectionY p a.v

theorem gen_mem (i : Bool) : a.gen i ∈ a.ideal := by
  cases i <;> exact Ideal.subset_span (by simp [gen,embed])

/-- Two polynomial divisibilities for each of the eight choices of generators. -/
def Section (z : Coord p) : Prop :=
  Associated z.norm (a.u * b.u * c.u) ∧
  z.re.natDegree ≤ 7 ∧ z.im.natDegree ≤ 2 ∧
  ∀ i j k : Bool, z ∣ a.gen i * b.gen j * c.gen k

theorem section_bounds (hd : p.natDegree = 11) (z : Coord p)
    (hz : Associated z.norm (a.u * b.u * c.u)) :
    z.re.natDegree ≤ 7 ∧ z.im.natDegree ≤ 2 := by
  have hb := natDegree_le_of_dvd hz.dvd (mul_ne_zero
    (mul_ne_zero a.monic.ne_zero b.monic.ne_zero) c.monic.ne_zero)
  rw [natDegree_mul (mul_ne_zero a.monic.ne_zero b.monic.ne_zero) c.monic.ne_zero,
    natDegree_mul a.monic.ne_zero b.monic.ne_zero,norm_formula] at hb
  have ha := a.small
  have hb' := b.small
  have hc := c.small
  by_cases hi : z.im = 0
  · rw [hi,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,natDegree_pow] at hb
    rw [hi,natDegree_zero]
    omega
  have hp : p ≠ 0 := by intro e; simp [e] at hd
  have h1 := natDegree_pow z.re 2
  have h2 : (p*z.im^2).natDegree = 11 + 2*z.im.natDegree := by
    rw [natDegree_mul hp (pow_ne_zero _ hi),hd,natDegree_pow]
  rcases lt_or_gt_of_ne (show (z.re^2).natDegree ≠ (p*z.im^2).natDegree by omega) with h|h
  · rw [natDegree_sub_eq_right_of_natDegree_lt h] at hb
    omega
  rw [natDegree_sub_eq_left_of_natDegree_lt h] at hb
  omega

theorem principal_of_point [IsDedekindDomain (Coord p)]
    (he : a.point + b.point + c.point = 0) :
    ∃ z, a.ideal * b.ideal * c.ideal = Ideal.span {z} := by
  let I : (Ideal (Coord p))⁰ :=
    ⟨a.ideal * b.ideal * c.ideal,
      mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (mul_ne_zero a.nz b.nz) c.nz)⟩
  have h : cls I.val = 0 := by
    change cls (a.ideal * b.ideal * c.ideal) = 0
    rw [cls_mul (mul_ne_zero a.nz b.nz) c.nz,cls_mul a.nz b.nz]
    exact he
  have hcl := congrArg toClass h
  rw [toClass_cls,map_zero,ofMul_eq_zero] at hcl
  exact ((ClassGroup.mk0_eq_one_iff I.prop).mp hcl).principal

theorem norm_section {z : Coord p}
    (hz : a.ideal * b.ideal * c.ideal = Ideal.span {z}) :
    Associated z.norm (a.u * b.u * c.u) := by
  have he : Ideal.span {base p z.norm} = Ideal.span {base p (a.u * b.u * c.u)} := by
    rw [← principal_product,← hz,conj_mul,conj_mul,mul_mul_mul_comm,
      mul_mul_mul_comm a.ideal b.ideal,← a.bar_ideal,← b.bar_ideal,← c.bar_ideal,
      a.product,b.product,c.product,Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton,← map_mul,← map_mul]
  rw [← dvd_dvd_iff_associated]
  constructor
  · apply base_dvd (p := p)
    rw [← Ideal.mem_span_singleton,he]
    exact Ideal.mem_span_singleton_self _
  apply base_dvd (p := p)
  rw [← Ideal.mem_span_singleton,← he]
  exact Ideal.mem_span_singleton_self _

theorem section_of_point (hp : Irreducible p) (hd : p.natDegree = 11)
    (he : a.point + b.point + c.point = 0) : ∃ z, Section a b c z := by
  let := coord_dedekind (by rw [hd]; decide) hp.separable.squarefree
  obtain ⟨z,hz⟩ := principal_of_point a b c he
  have hn := norm_section a b c hz
  obtain ⟨hr,hi⟩ := section_bounds a b c hd z hn
  refine ⟨z,hn,hr,hi,fun i j k => ?_⟩
  rw [← Ideal.mem_span_singleton,← hz]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (a.gen_mem i) (b.gen_mem j)) (c.gen_mem k)

end F711.HeightData.Pair
end
