import Conjectures.Goldbach.Anon16Fermat5p7.Part072
import Conjectures.Goldbach.Anon16Fermat5p7.Part073
import Conjectures.Goldbach.Anon16Fermat5p7.Part015

namespace F57Half.LocalTwo
open Polynomial F57Lattice F57BoundedPole
open scoped Pointwise
noncomputable section

private def cap (i N : ℕ) : ℕ := if i ≤ N then (N-i)/2+1 else 0

private theorem cap_spec (i N : ℕ) (p : B[X]) :
    p ∈ degreeLT B (cap i N) ↔ Weight i N p := by
  rw [mem_degreeLT]
  by_cases hp : p=0
  · simp [hp,Weight]
  rw [degree_eq_natDegree hp]
  norm_cast
  unfold cap Weight
  by_cases h : i ≤ N
  · simp only [ite_eq_left h, hp,false_or]
    omega
  · simp [h,hp,show ¬ 2 * p.natDegree + i ≤ N by omega]

private theorem norm_decode (k : Integral) (N : ℕ) (hd : k.norm.natDegree ≤ N) :
    ∃ x : degreeLT B (cap 0 N) × degreeLT B (cap 7 N),
      sectionMap (X^7+5^8) (-625) (cap 0 N) (cap 7 N) x = k := by
  obtain ⟨h₀,h₇⟩ := (F57Half.Overlap.integralBounds k N).mp hd
  exact ⟨(⟨k.re,(cap_spec _ _ _).mpr h₀⟩,⟨k.im,(cap_spec _ _ _).mpr h₇⟩),rfl⟩

private theorem norm_encode (N : ℕ)
    (x : degreeLT B (cap 0 N) × degreeLT B (cap 7 N)) :
    (sectionMap (X^7+5^8) (-625) (cap 0 N) (cap 7 N) x).norm.natDegree ≤ N :=
  (F57Half.Overlap.integralBounds _ _).mpr
    ⟨(cap_spec _ _ _).mp x.1.property,(cap_spec _ _ _).mp x.2.property⟩

private theorem up_unit {e : B} (he : down e ≠ 0) : IsUnit e := by
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq M e
  apply (IsLocalization.AtPrime.isUnit_mk'_iff B primeTwo a s).mpr
  intro ha
  apply he
  apply (IsLocalization.lift_mk'_spec (S:=B) oddUnit a 0 s).mpr
  rw [mul_zero]
  exact ha

private theorem two_ideal : Ideal.span {(2:B)} ≠ ⊤ := by
  intro h
  have h1 : (1:B) ∈ Ideal.span {(2:B)} := h.symm ▸ Submodule.mem_top
  have hz := downKer.mpr (Ideal.mem_span_singleton.mp h1)
  simp at hz

private theorem red_re (k : Integral) : (red k).re = downP k.re := by
  change downP k.re-0*downP k.im = _
  rw [zero_mul,sub_zero]

private theorem red_im (k : Integral) : (red k).im = downP k.im := rfl

private def readCoeff (N j : ℕ) (imaginary : Bool) :
    (degreeLT B (cap 0 N) × degreeLT B (cap 7 N)) →ₗ[B] B :=
  if imaginary then
    (Polynomial.lcoeff B j).comp ((degreeLT B (cap 7 N)).subtype.comp (LinearMap.snd B _ _))
  else
    (Polynomial.lcoeff B j).comp ((degreeLT B (cap 0 N)).subtype.comp (LinearMap.fst B _ _))

private theorem read_red {N j : ℕ} (imaginary : Bool)
    (x : degreeLT B (cap 0 N) × degreeLT B (cap 7 N)) :
    down (readCoeff N j imaginary x) =
      if imaginary then (red (sectionMap (X^7+5^8) (-625) (cap 0 N) (cap 7 N) x)).im.coeff j
      else (red (sectionMap (X^7+5^8) (-625) (cap 0 N) (cap 7 N) x)).re.coeff j := by
  cases imaginary
  · simp only [Bool.false_eq_true,ite_false,red_re,readCoeff]
    exact (coeff_map _ _).symm
  · simp only [ite_true,red_im,readCoeff]
    exact (coeff_map _ _).symm

theorem integral_limit (I : Ideal Integral) (p : B[X]) (hp : p.Monic)
    (hpI : (algebraMap B[X] Integral) p ∈ I)
    (g : Fiber) (he : (I.map red)^11 = Ideal.span {g})
    (h : ∀ n : ℕ, ∃ k : Integral,
      red k ≠ 0 ∧ k.norm.natDegree ≤ g.norm.natDegree ∧
      ∃ t ∈ I^11, ∃ e : Integral, k = t + 2^n*e) :
    ∃ k ∈ I^11, red k ≠ 0 ∧ k.norm.natDegree ≤ g.norm.natDegree := by
  let N := g.norm.natDegree
  obtain ⟨w,hw,hwD,t,ht,e,hwe⟩ := h 1
  have hrg : red w=g := fixed_section (by decide) he ht hwe hw hwD
  have hnz : g≠0 := hrg ▸ hw
  have hc : ∃ (j : ℕ) (ii : Bool),
      (if ii then g.im.coeff j else g.re.coeff j) ≠ 0 := by
    by_contra! hf
    apply hnz
    apply QuadraticAlgebra.ext
    · ext j
      simpa using hf j false
    · ext j
      simpa using hf j true
  obtain ⟨j,ii,hc⟩ := hc
  let ℓ := readCoeff N j ii
  let a : B[X] := X^7+5^8
  let b : B[X] := -625
  let qmap := sectionMap a b (cap 0 N) (cap 7 N)
  have hm : (algebraMap B[X] Integral) (p^11) ∈ I^11 := by
    rw [map_pow]
    exact Ideal.pow_mem_pow hpI 11
  obtain ⟨x,hx,hxI⟩ := exactSection (hp.pow 11) hm 2 two_ideal ℓ (by
    intro n
    obtain ⟨k,hkr,hkd,t,ht,e,hk⟩ := h (n+1)
    have hkg : red k=g := fixed_section (Nat.succ_pos _) he ht hk hkr hkd
    obtain ⟨x,hx⟩ := norm_decode k N hkd
    have hval : IsUnit (ℓ x) := by
      apply up_unit
      change down (readCoeff N j ii x) ≠ 0
      rw [read_red,hx,hkg]
      exact hc
    obtain ⟨u,hu⟩ := hval
    refine ⟨(↑u⁻¹:B) • x,?_,(↑u⁻¹:B) • t,?_,(↑u⁻¹:B) • ((2:Integral)*e),?_⟩
    · rw [map_smul,← hu,smul_eq_mul,Units.inv_mul]
    · change (↑u⁻¹:B) • t ∈ (I^11 : Ideal Integral)
      exact (F57Lattice.restrictIdeal (I^11)).smul_mem _ ht
    · rw [map_smul,hx,hk,smul_add]
      change (↑u⁻¹:B) • t + (↑u⁻¹:B) • ((2:Integral)^(n+1)*e) =
        (↑u⁻¹:B) • t + ((2:B)^n) • ((↑u⁻¹:B) • ((2:Integral)*e))
      have hsm (c : B) (z : Integral) : c • z = algebraMap B Integral c * z :=
        Algebra.smul_def c z
      rw [pow_succ (2:Integral) n]
      simp only [hsm,map_pow,map_ofNat]
      ring)
  refine ⟨qmap x,hxI,?_,norm_encode N x⟩
  intro hz
  have hr := read_red (N:=N) (j:=j) ii x
  change down (ℓ x) = _ at hr
  rw [hx,map_one] at hr
  change red (sectionMap (X^7+5^8) (-625) (cap 0 N) (cap 7 N) x)=0 at hz
  rw [hz] at hr
  cases ii <;> simp at hr

end
end F57Half.LocalTwo
