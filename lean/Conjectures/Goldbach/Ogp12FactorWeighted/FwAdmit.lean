import Conjectures.Goldbach.Ogp12FactorWeighted.FwSlack
import Conjectures.Goldbach.Ogp12FactorWeighted.FwEnv
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPAllowed
import Conjectures.Goldbach.Ogp12FactorWeighted.FwABudget

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section


open scoped Classical

variable {X θ σ α β δ G F L R A B : ℝ} {c : ℕ} {q : ℕ} {W : Finset (ℤ × ℤ)}

lemma FwEnv.scales (e : FwEnv X α δ G F L) (s : FwSlack θ σ α β δ)
    (hr : 1 ≤ R) (hr' : R ≤ X ^ θ)
    (ha : 0 < A) (hb : 0 < B) (hsize : A ^ 2 * B ^ 2 = X)
    (hlo : X ^ β ≤ B ^ 2) (hhi : B ^ 2 ≤ X ^ (1-α))
    (hd : F ^ 100 * R * B ^ 2 ≤ X ^ (1/2:ℝ)) :
    ExtScale X R A B F L ∧ X ^ (1/2:ℝ) ≤ A ^ 2 := by
  have hx := e.size
  have hx' : 0 < X := by linarith
  have hAB : A * B = X ^ (1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← hsize, ← mul_pow, Real.sqrt_sq (by positivity)]
  refine ⟨⟨e.large,e.big,?_,hr,?_,?_,hsize,e.minor,e.wide,e.quarter,by linarith [e.log,e.logs]⟩,?_⟩
  · rw [e.scale]
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hb.le
    rw [← pow_mul, ← Real.rpow_mul_natCast hx'.le]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith [s.small])) hlo
  · apply (mul_le_mul_iff_left₀ hb).mp
    rw [hAB,mul_assoc (F^100*R),← sq]
    exact hd
  · rw [hAB]
    exact s.cube hx e.scale hr hr'
  · apply (mul_le_mul_iff_left₀ (by positivity : 0 < B^2)).mp
    rw [hsize]
    refine le_trans (mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ X ^ (1/2:ℝ))) ?_
    rw [← Real.rpow_add hx']
    exact (Real.rpow_le_rpow_of_exponent_le hx (by linarith [s.alpha] : 1/2 + (1-α) ≤ 1)).trans_eq
      (Real.rpow_one _)

lemma fw_good_unit (hx : 1 ≤ X) (hq : q ∈ fwGoodQ X θ σ G c) :
    q ∈ unitModuli X θ (fun _ => c) :=
  mem_filter.mpr ⟨fw_all hx (mem_filter.mp (mem_filter.mp hq).1).1,(mem_filter.mp (mem_filter.mp hq).1).2⟩

lemma fw_good_bounds (hx : 1 ≤ X) (hq : q ∈ fwGoodQ X θ σ G c) :
    1 ≤ q ∧ (q:ℝ) ≤ X ^ θ :=
  (mem_moduli hx).mp (mem_filter.mp (fw_good_unit hx hq)).1

lemma fw_good_le (hx : 1 ≤ X) (h : Region θ σ) (hq : q ∈ fwGoodQ X θ σ G c) :
    (q:ℝ) ≤ X :=
  (fw_good_bounds hx hq).2.trans ((Real.rpow_le_rpow_of_exponent_le hx (by linarith [h.right] : θ ≤ 1)).trans_eq
    (Real.rpow_one _))

lemma fw_good_divisor (hx : 1 ≤ X) (hq : q ∈ fwGoodQ X θ σ G c) {r : ℕ} (hd : r ∣ q) :
    r ∈ fwGoodQ X θ σ G c := by
  obtain ⟨hu,ht,hb⟩ := mem_filter.mp hq
  obtain ⟨hp,hc⟩ := mem_filter.mp hu
  have hm := (fw_good_bounds hx hq).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, hc.of_dvd_right hd⟩, (fwT_dvd hm hd).trans ht,?_⟩
  · obtain ⟨⟨u,v⟩,hp,he⟩ := mem_image.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    obtain ⟨hu, hu'⟩ := (mem_moduli hx).mp hu
    obtain ⟨hv, hv'⟩ := (mem_moduli hx).mp hv
    change u*v = q at he
    obtain ⟨i,j,hi,hj,hij⟩ := Nat.dvd_mul.mp (show r ∣ u*v by rw [he]; exact hd)
    have hr := Nat.pos_of_dvd_of_pos hd hm
    rw [← hij] at hr
    exact mem_image.mpr ⟨(i,j),mem_product.mpr
      ⟨(mem_moduli hx).mpr ⟨(by by_contra! hn; have : i = 0 := (by omega); simp [this] at hr), (Nat.cast_le.mpr (Nat.le_of_dvd hu hi)).trans hu'⟩,
        (mem_moduli hx).mpr ⟨(by by_contra! hn; have : j = 0 := (by omega); simp [this] at hr), (Nat.cast_le.mpr (Nat.le_of_dvd hv hj)).trans hv'⟩⟩,
      hij⟩
  · rintro ⟨d,ha,hr⟩
    exact hb ⟨d,ha,hr.trans hd⟩


end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
