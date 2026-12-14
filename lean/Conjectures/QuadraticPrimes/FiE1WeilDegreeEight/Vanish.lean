import Conjectures.QuadraticPrimes.FiE1WeilDegreeEight.Euler
namespace FiWeil
noncomputable section
open Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
open Polynomial Finset
open scoped Classical IntermediateField

lemma res_congr {K : Type} [Field K] {f g h : K[X]} (hf : f.Monic)
    (hgh : f ∣ g - h) : f.resultant g = f.resultant h := by
  let E := AlgebraicClosure K
  let φ := algebraMap K E
  apply φ.injective
  rw [← resultant_map_map, ← resultant_map_map]
  have pr (w : K[X]) : (f.map φ).resultant (w.map φ) f.natDegree w.natDegree =
      ((f.map φ).roots.map (w.map φ).eval).prod := by
    have he := resultant_eq_prod_eval (f.map φ) (w.map φ) w.natDegree
      natDegree_map_le (IsAlgClosed.splits _)
    rwa [natDegree_map_eq_of_injective φ.injective f, (hf.map φ).leadingCoeff,
      one_pow, one_mul] at he
  rw [pr, pr]
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  obtain ⟨w, hw⟩ := hgh
  have hz := (mem_roots (hf.map φ).ne_zero).mp hx
  rw [← sub_eq_zero, ← eval_sub, ← Polynomial.map_sub, hw, Polynomial.map_mul, eval_mul,
    show (f.map φ).eval x = 0 from hz, zero_mul]

lemma vanish {q : ℕ} [Fact q.Prime] (χ : DirichletCharacter ℂ q)
    {f h : (ZMod q)[X]} (hf : f.Monic) (hc : IsCoprime f h)
    (hh : h ≠ 0) (hn : χ (f.resultant h) ≠ 1) (n : ℕ) (hd : f.natDegree ≤ n) :
    qLcoeff χ f n = 0 := by
  let V := Fin n → ZMod q
  let g : V → (ZMod q)[X] := monicOfVec n
  let r : V → (ZMod q)[X] := fun v => Polynomial.modByMonic ((h - 1) * g v) f
  let T : V → V := fun v i => (g v + r v).coeff i
  have hT (v : V) : g (T v) = g v + r v := by
    have hm : (g v).Monic := monicOfVec_monic n v
    have he : (g v).degree = ↑n := by
      rw [degree_eq_natDegree hm.ne_zero, monicOfVec_natDegree]
    have hl : (r v).degree < (g v).degree := by
      refine (degree_modByMonic_lt _ hf).trans_le ?_
      rw [he, degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hd
    have hdv : (g v + r v).natDegree = n :=
      natDegree_eq_of_degree_eq_some ((degree_add_eq_left_of_degree_lt hl).trans he)
    have eq := eq_monicOfVec (hm.add_of_left hl)
    rw [hdv] at eq
    exact eq.symm
  have hmod (v : V) : f ∣ g (T v) - h * g v := by
    rw [hT, show g v + r v - h * g v = r v - (h-1) * g v by ring]
    exact dvd_modByMonic_sub _ _
  have hinj : Function.Injective T := by
    intro v w hvw
    have dd := dvd_sub (hmod w) (hmod v)
    rw [hvw, show g (T w) - h*g w - (g (T w) - h*g v) = h*(g v-g w) by ring] at dd
    have dr : r v = r w := by
      apply sub_eq_zero.mp
      dsimp only [r]
      rw [← sub_modByMonic, ← mul_sub, modByMonic_eq_zero_iff_dvd hf]
      exact dvd_mul_of_dvd_right (hc.dvd_of_dvd_mul_left dd) _
    have eq := congrArg g hvw
    rw [hT, hT, dr] at eq
    exact monicOfVec_injective n (add_right_cancel eq)
  have heq (v : V) : qpolyChar χ f (g (T v)) = χ (f.resultant h) * qpolyChar χ f (g v) := by
    unfold qpolyChar
    have dg (w : V) : (g w).natDegree = n := monicOfVec_natDegree n w
    rw [resultant_comm, resultant_comm (g v), res_congr hf (hmod v),
      natDegree_mul hh (monicOfVec_monic n v).ne_zero,
      resultant_mul_right _ _ _ _ le_rfl, dg, dg, map_mul, map_mul, map_mul]
    ring
  apply (mul_eq_zero.mp (show (χ (f.resultant h) - 1) * qLcoeff χ f n = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hn)
  rw [sub_mul, one_mul, sub_eq_zero]
  unfold qLcoeff
  rw [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun v _ => (heq v).symm).trans
    (Equiv.sum_comp (Equiv.ofBijective T ((Fintype.bijective_iff_injective_and_card T).mpr ⟨hinj,rfl⟩))
      (fun v => qpolyChar χ f (g v)))
end
end FiWeil
