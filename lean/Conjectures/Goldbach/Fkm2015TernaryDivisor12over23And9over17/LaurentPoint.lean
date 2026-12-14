import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.QuotientFrob
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.EightIntegral
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.CurveAction
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.EightPair
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SplitEight
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.RankSix
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TensorPure
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.LaurentBound
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Correlation
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TeichParams
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.Radius
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.SixGrade

/-!
## The Laurent point bound and projective correlations

The constant term of Frobenius is triangular by the two residue
operators. In rank six we have irreducibility. In rank eight the
two-term reduction gives a separation property, and the horizontal
pairing then gives semisimplicity. In either case tensor purity and
the trace formula apply to every Galois conjugate of the sum.
-/

noncomputable section
namespace Dwork.FKM
open Birch

variable {p : ℕ} [Fact p.Prime]

private lemma graded_det {n : ℕ} {w : Fin n → ℕ} {M : Matrix (Fin n) (Fin n) ℂ_[p]}
    (hl : ∀ i j, i ≠ j → w i ≤ w j → M i j = 0)
    (hd : ∀ j, M j j = (p : ℂ_[p]) ^ w j) : M.det ≠ 0 := by
  have h : Split.Graded w (p : ℂ_[p]) M := by
    intro i j hij
    by_cases he : i = j
    · subst j
      simpa using hd i
    · rw [ite_eq_right he]
      exact hl i j he hij
  exact h.det_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

private lemma value8 (A B l : ℂ_[p]) :
    (G8 ((dworkGamma p ^ 2 * A) • (TateDisk.T (p:=p) (r:=rb p)) ^ 5)
        ((dworkGamma p ^ 2 * B) • TateDisk.T ^ 3) (algebraMap ℂ_[p] _ l)).map
        TateDisk.evalZero = L8 l := by
  rw [TateDisk.evalZero, Curve.eval_G8]
  simp only [zero_pow (by decide : 5 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero, G8_zero]

private lemma value6 (A l : ℂ_[p]) :
    (G6 (xVar (rb p) A) (yVar (rb p) l)).map TateDisk.evalZero = L6 := by
  rw [TateDisk.evalZero, Curve.eval_G6]
  simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, G6_zero]

private theorem family8 (hp : 101 < p) {a b c : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hab : c ≠ a*b) :
    Nonempty (Family p 8 5 3 (rc_gt p) a b c) := by
  obtain ⟨M, hode, h₀, h₁, h₂, htrace⟩ := exists_frob8 hp ha hb hc hab
  obtain ⟨hA,hB,hl,_,_,_,hl',_⟩ :=
    teich_props (large:=true) ha hc hab (by simp [hb])
  have hne : teichL true a b c ≠ 1 := by
    intro he
    have h := hl' rfl
    simp [he] at h
  obtain ⟨hm,hd⟩ := origin8 hne (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h₀ h₁ h₂
  obtain ⟨J,hJ,hD⟩ := pairing8 (teichA a) (teichB true b) _ hne
  have hss := semisimple_of_separated (rc_gt p) _ M (graded_det hm hd) hode J hJ hD
    (Reduction.separated_G8 hp hA hB hl (hl' rfl))
  have hG := value8 (teichA a) (teichB true b) (teichL true a b c)
  exact ⟨⟨_,M,hode,pureAt8 hne (fun i j => congrFun (congrFun hG i) j) hm hd hode hss,
    htrace⟩⟩

private theorem family6 (hp : 101 < p) {a c : ZMod p} (ha : a ≠ 0) (hc : c ≠ 0) :
    Nonempty (Family p 6 3 1 (rc_gt p) a 0 c) := by
  obtain ⟨M,hode,h₀,h₁,h₂,htrace⟩ := exists_frob6 hp ha hc
  obtain ⟨hA,_,hl,_⟩ :=
    teich_props (large:=false) (b:=0) ha hc (by simpa using hc) (by simp)
  obtain ⟨hm,hd⟩ := origin6 h₀ h₁ h₂
  have hss := semisimple_of_no_stable (n:=6) (by decide) (rc_gt p) _ M
    (graded_det hm hd) hode (noStable_G6 hp hA hl)
  have hG := value6 (teichA a) (teichL false a 0 c)
  exact ⟨⟨_,M,hode,pureAt6 (fun i j => congrFun (congrFun hG i) j) hm hd hode hss,
    htrace⟩⟩

theorem norm_S (hp : 101 < p) (a b c : ZMod p) (ha : a ≠ 0) (hc : c ≠ 0)
    (hl : c ≠ a*b) : ‖S ZMod.stdAddChar a b c‖ ≤ 8 * (p:ℝ)^(3/2:ℝ) := by
  by_cases hb : b = 0
  · subst b
    refine (norm_S_of_family (n:=6) (r:=3) (s:=1) (rc_gt p) a 0 c ?_).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    intro h
    rw [mul_zero]
    exact Classical.choice (family6 hp (mul_ne_zero (pow_ne_zero _ h.ne_zero) ha)
      (mul_ne_zero (pow_ne_zero _ h.ne_zero) hc))
  · refine (norm_S_of_family (n:=8) (r:=5) (s:=3) (rc_gt p) a b c ?_).trans (by norm_num)
    intro h
    apply Classical.choice
    apply family8 hp (mul_ne_zero (pow_ne_zero _ h.ne_zero) ha)
      (mul_ne_zero (pow_ne_zero _ h.ne_zero) hb) (mul_ne_zero (pow_ne_zero _ h.ne_zero) hc)
    intro he
    apply hl
    apply mul_left_cancel₀ (pow_ne_zero 4 h.ne_zero)
    rw [he]
    ring

theorem correlation : CorrBound :=
  correlation_of_laurent (fun hp a b c ha hc hl => norm_S hp a b c ha hc hl)

end Dwork.FKM
