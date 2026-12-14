import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.OctArith

noncomputable section
namespace Goldbach.Octic

open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Transcendence.Arith (projectiveHeight_map)
open Real

abbrev Q : Num := ⊥
instance rationals : NumberField Q := NumberField.of_module_finite ℚ Q

namespace Solution
variable (s : Solution) (j : ℕ) (t : Bool)

def ratio (a : ℕ) := ((a:K) / s.d)^j

def pt : Fin 4 → K := ![1,sign t (s.ratio j s.a),sign t (s.ratio j s.b),sign t (s.ratio j s.c)]

def qpt := (((s.d : ℚ)^j)⁻¹) • s.raw j t

lemma qpt_ne (i : Fin 4) : s.qpt j t i ≠ 0 :=
  mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast s.hd.ne'))) (s.raw_ne j t i)

lemma pt_eq : s.pt j t = fun i => algebraMap ℚ K (s.qpt j t i) := by
  have hd : (s.d : K) ≠ 0 := by exact_mod_cast s.hd.ne'
  funext i
  cases t <;> fin_cases i <;>
    simp [pt,sign,ratio,qpt,raw,v,div_eq_mul_inv,hd,mul_pow,inv_pow,mul_comm]

lemma pt_ne (i : Fin 4) : s.pt j t i ≠ 0 := by
  rw [pt_eq]
  exact (map_ne_zero _).mpr (s.qpt_ne j t i)

lemma pt_mem (i : Fin 4) : s.pt j t i ∈ Q := by
  rw [pt_eq]
  exact Q.algebraMap_mem _

lemma pt_height : hgt (s.pt j t) = j * log (s.d : ℝ) := by
  have hd : ((s.d : ℚ)^j)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by exact_mod_cast s.hd.ne'))
  rw [pt_eq,hgt,projectiveHeight_map,← tupleHeight_eq,qpt,tupleHeight_smul _ hd,
    tupleHeight_eq,raw_height]

lemma pt_rad : rad Q (s.pt j t) ≤ 4 * log (s.d : ℝ) := by
  have hd : ((s.d : ℚ)^j)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by exact_mod_cast s.hd.ne'))
  rw [rad_eq (s.pt_mem j t)]
  have e : (fun i => (⟨s.pt j t i,s.pt_mem j t i⟩ : Q)) =
      fun i => algebraMap ℚ Q (s.qpt j t i) := by
    funext i
    apply Subtype.ext
    exact congrFun (s.pt_eq j t) i
  rw [e]
  refine (radical_map_le _ (s.qpt_ne j t)).trans ?_
  rw [qpt, radical_smul _ hd]
  exact s.raw_rad j t

lemma ratio_ne (a : ℕ) (ha : 0 < a) : s.ratio j a ≠ 0 :=
  pow_ne_zero _ (div_ne_zero (by exact_mod_cast ha.ne') (by exact_mod_cast s.hd.ne'))

lemma ratio_lt (a : ℕ) (ha : a < s.d) : s.ratio s.k a ≠ 1 := by
  rw [ratio, div_pow, Ne, div_eq_iff (pow_ne_zero _ (by exact_mod_cast s.hd.ne')), one_mul]
  have h : a^s.k < s.d^s.k := Nat.pow_lt_pow_left ha (by have := s.hk; omega)
  exact_mod_cast h.ne

lemma ratio_sum : s.ratio s.k s.a + s.ratio s.k s.b + s.ratio s.k s.c = 1 := by
  simp only [ratio,div_pow,← add_div]
  rw [div_eq_iff (pow_ne_zero _ (by exact_mod_cast s.hd.ne')),one_mul]
  exact_mod_cast s.eq

lemma ratio_pow {m : ℕ} (h : j*m = s.k) (a : ℕ) :
    s.ratio j a ^ m = s.ratio s.k a := by rw [ratio,← pow_mul,h]; rfl

lemma shape {m : ℕ} (h : j*m = s.k) :
    Shape m (s.ratio j s.a) (s.ratio j s.b) (s.ratio j s.c) := by
  refine ⟨s.ratio_ne j _ s.ha,s.ratio_ne j _ s.hb,s.ratio_ne j _ s.hc,?_,?_,?_,?_⟩
  · rw [s.ratio_pow j h]; exact s.ratio_lt _ s.lt.1
  · rw [s.ratio_pow j h]; exact s.ratio_lt _ s.lt.2.1
  · rw [s.ratio_pow j h]; exact s.ratio_lt _ s.lt.2.2
  · simp only [s.ratio_pow j h]; exact s.ratio_sum

lemma chart_eq : coords ![-s.ratio s.k s.a,-s.ratio s.k s.b] = s.pt s.k true := by
  have h : -1 - -s.ratio s.k s.a - -s.ratio s.k s.b = -s.ratio s.k s.c := by
    linear_combination s.ratio_sum
  simpa [coords,pt,sign] using h

end Solution
end Goldbach.Octic
