import Conjectures.Goldbach.FctQuartic.Part3Gaussian
import Conjectures.Goldbach.FctQuartic.GaussCert
import Conjectures.Goldbach.FctQuartic.Boxes

namespace Quartic
open FctQuarticProof
variable {x y z k : ℕ}

lemma gauss_coords (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hp : k.Prime) (hk : 7 ≤ k) (he : x^2+y^4=z^k) :
    ∃ w : GaussianInt, (w^k).re=x ∧ (w^k).im=(y:ℤ)^2 ∧
      w.re.natAbs^2+w.im.natAbs^2=z := by
  obtain ⟨w,h1,h2,h3⟩ := gaussian_power hx hy hz (by omega)
    (hp.odd_of_ne_two (by omega)) hxy he
  refine ⟨w,h1,h2,?_⟩
  rw [Zsqrtd.norm_def] at h3
  have h4 : (w.re.natAbs:ℤ)^2+(w.im.natAbs:ℤ)^2=z := by
    rw [Int.natCast_natAbs,Int.natCast_natAbs,sq_abs,sq_abs,← h3];ring
  exact_mod_cast h4

lemma gauss_no (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z) (hp : k.Prime)
    (hk : 11 ≤ k) (he : x^2+y^4=z^k) : False := by
  have hz' := (sum_bound hx hy hz hxy hxz hyz he (by omega)).2 hk
  have kle : k ≤ 106 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.pow_le_pow_left hz k).trans hz')
  obtain ⟨w,hr,hi,hn⟩ := gauss_coords hx hy hz hxy hp (by omega) he
  obtain ⟨d,hcheck⟩ := Gauss.checked hp hk kle
  rw [Gauss.check,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  have hd : z < (d+1)^2 := lt_of_not_ge fun h =>
    hcheck.1.not_ge ((Nat.pow_le_pow_left h k).trans hz')
  have lift (a : ℤ) (ha : a.natAbs^2 ≤ z) :
      ∃ i ∈ List.range (2*d+1), (i:ℤ)-d=a := by
    have hh : a.natAbs < d+1 := lt_of_not_ge fun h =>
      hd.not_ge ((Nat.pow_le_pow_left h 2).trans ha)
    exact ⟨(a+d).toNat,List.mem_range.mpr (by omega),by omega⟩
  obtain ⟨i,hii,ei⟩ := lift w.re (by omega)
  obtain ⟨j,hjj,ej⟩ := lift w.im (by omega)
  have ok := List.all_eq_true.mp (List.all_eq_true.mp hcheck.2 i hii) j hjj
  have hw : (⟨w.re,w.im⟩ : GaussianInt) = w := rfl
  have hg : x.gcd (y^2)=1 := (hxy.pow_right 2).gcd_eq_one
  have hy' := Nat.one_lt_pow (by decide : 2 ≠ 0) hy
  have hh : ¬ (z.ble 1 = true) := by rw [Nat.ble_eq]; omega
  have hr' : ¬ ((x:ℤ) ≤ 1) := by omega
  have hi' : ¬ ((y:ℤ)^2 ≤ 1) := by exact_mod_cast hy'.not_ge
  simp only [Gauss.safe,ei,ej,hn,hw,hr,hi,Int.natAbs_pow,Int.natAbs_natCast,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,hg] at ok
  rcases ok with (h|h) | ((h|h)|h) | ⟨h1,h2⟩
  · exact hh h
  · exact hz'.not_gt h
  · exact hr' h
  · exact hi' h
  · exact h rfl
  · generalize OAI.NumberTheory.Beal.Pair.bisect 2 (y^2) 55 0 = t at h1 h2
    rcases le_or_gt y t with h|h
    · exact h1.not_ge (Nat.pow_le_pow_left h _)
    exact h2.not_ge (Nat.pow_le_pow_left h _)

end Quartic
