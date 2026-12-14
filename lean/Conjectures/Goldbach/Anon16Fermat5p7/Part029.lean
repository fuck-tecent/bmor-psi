import Conjectures.Goldbach.Anon16Fermat5p7.Part027
import Conjectures.Goldbach.Anon16Fermat5p7.Part028

section
namespace Fermat57.DSeptic.Residue
open NumberField Polynomial Fermat57.Descent Fermat57.SepticApprox IsUltrametricDist IntermediateField
open scoped NumberField
local instance dprimeReduction : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩
local instance twoReduction : Fact (Nat.Prime 2) := ⟨by decide⟩
variable {L : Type*} [NormedField L] [IsUltrametricDist L] (φ : O →+* L)



theorem integral_bound (x : O) : ‖φ x‖ ≤ 1 := by
  classical
  let e := RingOfIntegers.basis D7Field
  let M := ∑ i,‖φ (e i)‖
  have h (y : O) : ‖φ y‖ ≤ M := by
    have hsum := congrArg φ (e.sum_repr y)
    rw [map_sum] at hsum
    rw [←hsum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [zsmul_eq_mul,map_mul,map_intCast,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_le_one L _)
  by_contra! he
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M he
  have hu := h (x^n)
  rw [map_pow,norm_pow] at hu
  exact hn.not_ge hu

theorem unit_norm (x : U) : ‖φ (x:O)‖ = 1 := by
  refine (integral_bound φ _).antisymm ?_
  have h := integral_bound φ ((x⁻¹:U):O)
  have hmul : ‖φ (x:O)‖ * ‖φ ((x⁻¹:U):O)‖ = 1 := by
    rw [←norm_mul,←map_mul,Units.mul_inv,map_one,norm_one]
  exact hmul.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) h)

variable [NormedAlgebra ℚ_[2] L]

omit [IsUltrametricDist L] [NormedAlgebra ℚ_[2] L] in
theorem m_power : (φ b)^7 = 2*5^6 := by
  rw [←map_pow,b_power,map_ofNat]
  norm_num

theorem reduce_close {x y : O} (h : reduce x = reduce y) : ‖φ x - φ y‖ ≤ 1/2 := by
  have hm : x-y ∈ Ideal.span {(2:O)} := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change reduce (x-y) = 0
    rw [map_sub,h,sub_self]
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hm
  rw [←map_sub,hz,map_mul,map_ofNat,norm_mul,two_norm]
  exact mul_le_of_le_one_right (by norm_num) (integral_bound φ z)

theorem norm_digit (n : ℕ) (hn : n ≤ 7) (x : O) (hx : ‖φ x‖ ≤ ‖φ b‖^n) :
    ∃ y : O, reduce x = reduce b ^ n * reduce y := by
  induction n generalizing x with
  | zero => exact ⟨x,by simp⟩
  | succ n ih =>
    obtain ⟨he,hpos,hlt⟩ := mnorm (m_power φ)
    have he' : (1:ℝ)/2 ≤ ‖φ b‖^(n+1) := by
      rw [←he]
      exact pow_le_pow_of_le_one (norm_nonneg _) hlt.le hn
    have hall (u : O) (hu : reduce x = reduce u) : ‖φ u‖ ≤ ‖φ b‖^(n+1) := by
      have h := (reduce_close φ hu.symm).trans he'
      have hh := (norm_add_le_max (φ u - φ x) (φ x)).trans (max_le h hx)
      rwa [sub_add_cancel] at hh
    rcases digit x with ⟨y,hy⟩|⟨y,hy⟩
    · have h := hall (b*y) (by rw [map_mul,hy])
      rw [map_mul,norm_mul,pow_succ' ‖φ b‖ n] at h
      obtain ⟨z,hz⟩ := ih (by omega) y ((mul_le_mul_iff_right₀ hpos).mp h)
      exact ⟨z,by rw [hy,hz,pow_succ' (reduce b) n,mul_assoc]⟩
    · have h := hall (b*y+1) (by rw [map_add,map_mul,map_one,hy])
      rw [map_add,map_one,map_mul] at h
      have hx1 := pow_lt_one₀ hpos.le hlt (Nat.succ_ne_zero n)
      have hy1 : ‖φ b*φ y‖ < 1 := by
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (integral_bound φ y)) hlt
      have ht := (norm_add_le_max (φ b*φ y+1) (-(φ b*φ y))).trans_lt
        (max_lt (h.trans_lt hx1) (by rwa [norm_neg]))
      rw [←sub_eq_add_neg,add_sub_cancel_left,norm_one] at ht
      exact (lt_irrefl _ ht).elim

theorem small_zero {x : O} (hx : ‖φ x‖ ≤ 1/2) : residue x = 0 := by
  obtain ⟨y,hy⟩ := norm_digit φ 7 le_rfl x (by rwa [(mnorm (m_power φ)).1])
  rw [mu_nil,zero_mul] at hy
  unfold residue
  rw [RingHom.comp_apply,hy,map_zero]

theorem square_reduction {x : O} {z : L} (hz : z ∈ ℚ_[2]⟮φ b⟯)
    (hz' : ‖z‖ ≤ 1) (h : ‖φ x - z^2‖ ≤ 1/2) : IsSquare (residue x) := by
  obtain ⟨n,a,hc⟩ := approx (m_power φ) hz hz'
  let y : O := ∑ i : Fin n, (a i:O)*b^i.val
  have hy : ‖z - φ y‖ ≤ 1/2 := by
    simpa only [y,map_sum,map_mul,map_natCast,map_pow] using hc
  have hs : ‖z^2 - (φ y)^2‖ ≤ 1/2 := by
    rw [sq_sub_sq, norm_mul]
    rw [mul_comm]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_add_le_max _ _).trans
      (max_le hz' (integral_bound φ y)))).trans hy
  have ha : ‖φ (x-y^2)‖ ≤ 1/2 := by
    have hh := (norm_add_le_max _ _).trans (max_le h hs)
    rwa [sub_add_sub_cancel,←map_pow,←map_sub] at hh
  have h0 := small_zero φ ha
  rw [map_sub,map_pow,sub_eq_zero] at h0
  exact ⟨residue y,h0.trans (sq _)⟩

theorem local_independent (s : Bits) {z : L} (hz : z ∈ ℚ_[2]⟮φ b⟯)
    (hz' : ‖z‖ ≤ 1) (h : ‖φ (rep s:O) - z^2‖ ≤ 1/2) :
    s = (false,false,false) :=
  independent s (square_reduction φ hz hz' h)

end Fermat57.DSeptic.Residue
end

section
noncomputable section
namespace Fermat57.DSeptic.Residue
open NumberField Polynomial Fermat57.Descent IsUltrametricDist IntermediateField
open scoped NumberField
local instance dprimeTransport : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩
local instance twoTransport : Fact (Nat.Prime 2) := ⟨by decide⟩
section field
variable {L : Type*} [Field L] [CharZero L] {r : L} (hr : 5*r^7 = 2)
include hr in
theorem septic_map_zero : (septic (5^9)).eval₂ (algebraMap ℚ L) (-5/r^2) = 0 := by
  have h7 : r^7 = 2/5 := by apply (eq_div_iff (by norm_num : (5:L)≠0)).mpr; rwa [mul_comm]
  rw [septic,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_neg,map_div₀,map_pow,map_ofNat,
    map_ofNat,sub_eq_zero,div_pow,←pow_mul,Nat.mul_comm 2 7,pow_mul,h7]
  norm_num

def embed : D7Field →+* L :=
  AdjoinRoot.lift (algebraMap ℚ L) (-5/r^2) (septic_map_zero hr)

theorem embed_u : embed hr u = -5/r^2 := AdjoinRoot.lift_root _

theorem embed_mu : embed hr mu = 5*r := by
  have hne : r ≠ 0 := by intro e; rw [e] at hr; norm_num at hr
  rw [mu,alpha,map_div₀,map_div₀,map_mul,map_pow,map_pow,map_ofNat,map_ofNat,map_ofNat,embed_u]
  calc
    _ = 25/2*r^8 := by field_simp; ring
    _ = 5*r := by
      rw [show 8=7+1 by decide,pow_succ r 7]
      linear_combination (5*r/2)*hr

theorem embed_poly (A : ℚ[X]) :
    embed hr (AdjoinRoot.mk (septic (5^9)) A) = aeval (-5/r^2) A := by
  rw [embed,AdjoinRoot.lift_mk,aeval_def]
end field

section localField
variable {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L]
  {r : L} (hr : 5*r^7 = 2)

def embedO : O →+* L := (embed hr).comp (algebraMap O D7Field)

omit [NormedAlgebra ℚ_[2] L] in
theorem embedO_b : embedO hr b = 5*r := embed_mu hr

theorem subfield_le : ℚ_[2]⟮r⟯ ≤ ℚ_[2]⟮embedO hr b⟯ := by
  rw [embedO_b,adjoin_simple_le_iff]
  have h := mem_adjoin_simple_self ℚ_[2] (5*r)
  have h' := div_mem h (show (5:L) ∈ ℚ_[2]⟮5*r⟯ from ofNat_mem _ 5)
  rwa [mul_div_cancel_left₀ _ (by norm_num : (5:L) ≠ 0)] at h'

theorem embed_mem (y : D7Field) : embed hr y ∈ ℚ_[2]⟮r⟯ := by
  obtain ⟨A,rfl⟩ := AdjoinRoot.mk_surjective y
  rw [embed_poly,aeval_def]
  have hh : -5/r^2 ∈ ℚ_[2]⟮r⟯ :=
    div_mem (neg_mem (ofNat_mem _ 5)) (pow_mem (mem_adjoin_simple_self ℚ_[2] r) _)
  induction A using Polynomial.induction_on' with
  | add _ _ h1 h2 => rw [eval₂_add]; exact add_mem h1 h2
  | monomial n a =>
    rw [eval₂_monomial,eq_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem _ _) (pow_mem hh _)

variable [IsUltrametricDist L]
omit [CharZero L] [NormedAlgebra ℚ_[2] L] in
theorem near_norm {w : L} (h : ‖w-1‖ ≤ 1/2) : ‖w‖ = 1 := by
  have hu := (norm_add_le_max (w-1) 1).trans (max_le (h.trans (by norm_num : (1:ℝ)/2 ≤ 1)) (norm_one.le))
  rw [sub_add_cancel] at hu
  refine hu.antisymm (le_of_not_gt ?_)
  intro hw
  have hf := (norm_add_le_max w (-(w-1))).trans_lt
    (max_lt hw (by rw [norm_neg]; exact h.trans_lt (by norm_num)))
  rw [←sub_eq_add_neg,sub_sub_cancel,norm_one] at hf
  exact lt_irrefl _ hf

theorem transport {x : D7Field}
    (hg : ∃ s : Bits, ∃ y : D7Field, x = ((rep s:O):D7Field)*y^2)
    (hl : ∃ z ∈ ℚ_[2]⟮r⟯, z ≠ 0 ∧ ‖embed hr x/z^2-1‖ ≤ 1/2) :
    IsSquare x := by
  obtain ⟨s,y,rfl⟩ := hg
  obtain ⟨z,hz,hne,h⟩ := hl
  by_cases hy : y = 0
  · simp [hy]
  have hy' : embed hr y ≠ 0 := (map_ne_zero (embed hr)).mpr hy
  let v := z/embed hr y
  have hv : v ≠ 0 := div_ne_zero hne hy'
  have hmem : v ∈ ℚ_[2]⟮embedO hr b⟯ := subfield_le hr (div_mem hz (embed_mem hr y))
  have hvh : ‖embedO hr (rep s:O) / v^2 - 1‖ ≤ 1/2 := by
    rw [map_mul,map_pow] at h
    rw [show v^2 = z^2 / (embed hr y)^2 from div_pow _ _ _,div_div_eq_mul_div]
    exact h
  have hv1 := near_norm hvh
  rw [norm_div,unit_norm,norm_pow,div_eq_iff (by positivity),one_mul] at hv1
  have hs : ‖embedO hr (rep s:O) - v^2‖ ≤ 1/2 := by
    rw [div_sub_one (pow_ne_zero 2 hv),norm_div,norm_pow,←hv1,div_one] at hvh
    exact hvh
  have hbits := local_independent (embedO hr) s hmem (by nlinarith) hs
  rw [hbits]
  refine ⟨y,?_⟩
  simp [rep,sq]
end localField
end Fermat57.DSeptic.Residue
end
end
