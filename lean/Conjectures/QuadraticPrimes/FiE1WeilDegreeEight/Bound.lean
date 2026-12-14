import Conjectures.QuadraticPrimes.FiE1WeilDegreeEight.Split
import Conjectures.QuadraticPrimes.FiE1WeilDegreeEight.Coset
import Conjectures.QuadraticPrimes.FiE1WeilDegreeEight.Trace
namespace FiWeil
noncomputable section
open Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
open Polynomial Finset
open scoped Classical IntermediateField

local instance instGFBound (q n : ℕ) [Fact q.Prime] : Fintype (GaloisField q n) :=
  Fintype.ofFinite _

def scale (d b : ℕ) : ℝ :=
  (b : ℝ)^2 * ((8 * (d*b + 2)^2 * b + d*b + 2 : ℕ) : ℝ) + b * (d : ℝ)

lemma extension_bound {q k : ℕ} [Fact q.Prime] (hq : q.Prime) (hk : 1 ≤ k)
    (χ : DirichletCharacter ℂ q) (hc : χ ≠ 1)
    (f : (ZMod q)[X]) (hm : f.Monic) (hs : Squarefree f) (hd : 0 < f.natDegree)
    (hdv : Module.finrank (ZMod q) f.SplittingField ∣ 2*k)
    (hkbig : 100 * (f.natDegree * orderOf χ + 2)^2 * (orderOf χ)^2 ≤ q^k) :
    ‖traceSum (2*k) χ f‖ ≤ scale f.natDegree (orderOf χ) * (q : ℝ)^k := by
  let K := GaloisField q (2*k)
  let φ := algebraMap (ZMod q) K
  let P := f.map φ
  let A := P.roots.toFinset
  obtain ⟨σ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (show Module.finrank (ZMod q) f.SplittingField ∣ Module.finrank (ZMod q) K by
      rw [GaloisField.finrank q (by omega : 2*k ≠ 0)]
      exact hdv)
  have hsp : P.Splits := by
    have hh := (SplittingField.splits f).map σ.toRingHom
    rw [Polynomial.map_map] at hh
    have he : σ.toRingHom.comp (algebraMap (ZMod q) f.SplittingField) = φ := by
      ext x
      exact σ.commutes x
    rwa [he] at hh
  have hsep : P.Separable := (PerfectField.separable_iff_squarefree.mpr hs).map
  have hnodup := nodup_roots hsep
  have hcard : A.card = f.natDegree := by
    rw [show A = P.roots.toFinset from rfl, Multiset.toFinset_card_of_nodup hnodup,
      ← hsp.natDegree_eq_card_roots, natDegree_map_eq_of_injective φ.injective]
  have heval (x : K) : aeval x f = ∏ a ∈ A, (x-a) ^ (1:ℕ) := by
    rw [aeval_def, ← eval_map, hsp.eval_eq_prod_roots_of_monic (hm.map φ)]
    simp only [pow_one]
    rw [Finset.prod_eq_multiset_prod, show A.val = P.roots from
      (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hnodup)]
  have hχ := two_le_orderOf_of_ne_one hq hc
  have hdiv := orderOf_char_dvd_pred hq χ
  have hgcd : Nat.gcd (orderOf χ) (A.gcd (fun _ => 1)) = 1 := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    exact Nat.eq_one_of_dvd_one ((Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd ha))
  rw [← trace_ext hq (by omega)]
  have he : extSum q (2*k) χ f = gal q (2*k) χ A (fun _ => 1) := by
    unfold extSum gal
    exact Finset.sum_congr rfl fun x _ => by rw [heval]
  rw [he, ← hcard]
  rw [← hcard] at hkbig
  unfold scale
  refine gal_le_of_coset_upper hq hk χ hχ hdiv A (fun _ => 1) _ (by positivity) ?_
  exact fun c _ => coset_card_upper_of_stepanovExt hq hk χ hχ hdiv A (fun _ => 1)
    (fun _ _ => by omega) hgcd hkbig c
end
end FiWeil
