import Mathlib

namespace Fkm2014

noncomputable def scale (p X : ℝ) : ℝ := X ^ (11/12:ℝ) * p ^ (1/16:ℝ)

lemma scale_nonneg {p X : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ X) : 0 ≤ scale p X :=
  mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hp _)

lemma scale_mono {p Y X : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ Y) (h : Y ≤ X) :
    scale p Y ≤ scale p X := by
  unfold scale
  gcongr

lemma scale_pow {p X : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ X) :
    (scale p X)^12 = X^11 * p^(3/4:ℝ) := by
  rw [scale, mul_pow, ← Real.rpow_mul_natCast hx, ← Real.rpow_mul_natCast hp]
  norm_num

lemma small_scale {p X : ℝ} (hp : 0 < p) (hx : 0 < X) (h : X ≤ p^(3/4:ℝ)) :
    X ≤ scale p X := by
  have hh : X^(1/12:ℝ) ≤ p^(1/16:ℝ) := by
    apply (Real.rpow_le_rpow hx.le h (by norm_num : (0:ℝ) ≤ 1/12)).trans_eq
    rw [← Real.rpow_mul hp.le]
    norm_num
  calc
    X = X^(11/12:ℝ) * X^(1/12:ℝ) := by rw [← Real.rpow_add hx]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hx.le _)

lemma typeI_scale {p X : ℝ} (hp : 0 < p) (hx : 0 < X) (h : p^(3/4:ℝ) ≤ X) :
    p^(1/8:ℝ) * (Real.sqrt X * p^(1/4:ℝ)) ≤ scale p X := by
  have hh : p^(5/16:ℝ) ≤ X^(5/12:ℝ) := by
    calc _ = (p^(3/4:ℝ))^(5/12:ℝ) := by rw [← Real.rpow_mul hp.le]; norm_num
         _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hp.le _) h (by norm_num)
  rw [Real.sqrt_eq_rpow]
  calc
    _ = X^(1/2:ℝ) * p^(5/16:ℝ) * p^(1/16:ℝ) := by
      rw [mul_right_comm, mul_comm (p^(1/8:ℝ)), mul_assoc, ← Real.rpow_add hp,
        mul_assoc, ← Real.rpow_add hp]
      norm_num
    _ ≤ X^(1/2:ℝ) * X^(5/12:ℝ) * p^(1/16:ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_add hx]; norm_num [scale]

lemma scale_conclude {p X η δ : ℝ} (hp : 0 < p) (hx : 0 < X)
    (hδ : 5*δ = 1/48-η/2) :
    (p^δ)^5 * scale p X ≤ X * (1+p/X)^(1/12:ℝ) * p^(-(η/2)) := by
  have e : (p^δ)^5 * scale p X = X * (p/X)^(1/12:ℝ) * p^(-(η/2)) := by
    rw [scale, ← Real.rpow_mul_natCast hp.le, Real.div_rpow hp.le hx.le]
    have hX := Real.rpow_add hx (11/12:ℝ) (1/12:ℝ)
    norm_num at hX
    have hP : p^(δ*5)*p^(1/16:ℝ) = p^(1/12:ℝ)*p^(-(η/2)) := by
      rw [← Real.rpow_add hp,← Real.rpow_add hp]
      congr 1
      linarith
    have hn := (Real.rpow_pos_of_pos hx (1/12:ℝ)).ne'
    field_simp [hn]
    linear_combination X^(11/12:ℝ) * X^(1/12:ℝ) * hP -
        (p^(1/12:ℝ) * p^(-(η/2))) * hX
  rw [e]
  gcongr
  linarith

lemma energy_scale {p N : ℝ} (hp : 0 < p) (hn : 0 < N) (hlo : p^(1/4:ℝ) ≤ N)
    (hhi : N ≤ p^(1/2:ℝ)) :
    p * (N^(7/2:ℝ)*p^(-(1/2:ℝ))+N^2) ≤ 2 * p^(3/4:ℝ)*N^3 := by
  have hroot : N^(1/2:ℝ) ≤ p^(1/4:ℝ) := by
    refine (Real.rpow_le_rpow hn.le hhi (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
    rw [← Real.rpow_mul hp.le]; norm_num
  have hN : N^(7/2:ℝ) = N^3 * N^(1/2:ℝ) := by
    convert (Real.rpow_add hn 3 (1/2:ℝ)) using 1 <;> norm_num
  have h1 : p*(N^(7/2:ℝ)*p^(-(1/2:ℝ))) ≤ p^(3/4:ℝ)*N^3 := by
    calc
      _ = (p^(1/2:ℝ)*N^3)*N^(1/2:ℝ) := by
        rw [hN]
        have he : p*p^(-(1/2:ℝ)) = p^(1/2:ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one p]
          rw [← Real.rpow_add hp]; norm_num
        rw [← he]; ring
      _ ≤ (p^(1/2:ℝ)*N^3)*p^(1/4:ℝ) := by gcongr
      _ = _ := by rw [mul_right_comm,← Real.rpow_add hp]; norm_num
  have h2 : p*N^2 ≤ p^(3/4:ℝ)*N^3 := by
    have e : p^(3/4:ℝ)*p^(1/4:ℝ)=p := by rw [← Real.rpow_add hp]; norm_num
    calc
      _ = (p^(3/4:ℝ)*N^2)*p^(1/4:ℝ) := by linear_combination -N^2*e
      _ ≤ (p^(3/4:ℝ)*N^2)*N := by gcongr
      _ = _ := by ring
  linarith only [h1,h2]

lemma long_scale {p M N S : ℝ} (hp : 1 ≤ p) (hm : 0 < M) (hn : 0 < N)
    (hY : p^(3/4:ℝ) ≤ M*N) (hcap : M*N ≤ p) (hlo : p^(1/8:ℝ) ≤ 4*N)
    (hhi : N ≤ p^(1/4:ℝ))
    (hS : S^2 ≤ M*(N*M+N^2*(7*Real.sqrt M*p^(1/4:ℝ)))) :
    S ≤ 11 * scale p (M*N) := by
  let Y := M*N
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hy : 0 < Y := mul_pos hm hn
  have hN : Real.sqrt N ≤ p^(1/8:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    apply (Real.rpow_le_rpow hn.le hhi (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
    rw [← Real.rpow_mul hp0.le]; norm_num
  have hcross : p^(1/4:ℝ) ≤ Y^(1/3:ℝ) := by
    calc _ = (p^(3/4:ℝ))^(1/3:ℝ) := by rw [← Real.rpow_mul hp0.le]; norm_num
         _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hp0.le _) hY (by norm_num)
  have hs : scale p Y ^ 2 = Y^(11/6:ℝ)*p^(1/8:ℝ) := by
    rw [scale,mul_pow,← Real.rpow_mul_natCast hy.le,← Real.rpow_mul_natCast hp0.le]
    norm_num
  have hy16 : Y^(1/6:ℝ) ≤ 4*N*p^(1/8:ℝ) := by
    calc _ ≤ p^(1/6:ℝ) := Real.rpow_le_rpow hy.le hcap (by norm_num)
         _ ≤ p^(1/4:ℝ) := Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
         _ = p^(1/8:ℝ)*p^(1/8:ℝ) := by rw [← Real.rpow_add hp0]; norm_num
         _ ≤ _ := by gcongr
  have hd : M * (N*M) ≤ 4*scale p Y ^ 2 := by
    apply (le_of_mul_le_mul_right _ hn)
    calc M*(N*M)*N = Y^(11/6:ℝ)*Y^(1/6:ℝ) := by
           rw [← Real.rpow_add hy]; norm_num; dsimp [Y]; ring
         _ ≤ Y^(11/6:ℝ)*(4*N*p^(1/8:ℝ)) := by gcongr
         _ = _ := by rw [hs]; ring
  have ho : M * (N^2*(Real.sqrt M*p^(1/4:ℝ))) ≤ scale p Y ^ 2 := by
    have he : Y^(3/2:ℝ) = Y*Real.sqrt Y := by
      rw [Real.sqrt_eq_rpow]; conv_rhs => lhs; rw [← Real.rpow_one Y]
      rw [← Real.rpow_add hy]; norm_num
    calc
      _ = Y^(3/2:ℝ) * Real.sqrt N * p^(1/4:ℝ) := by
        rw [he]; dsimp [Y]; rw [Real.sqrt_mul hm.le]
        linear_combination -(M*N*Real.sqrt M*p^(1/4:ℝ))*Real.sq_sqrt hn.le
      _ ≤ Y^(3/2:ℝ) * p^(1/8:ℝ) * Y^(1/3:ℝ) := by gcongr
      _ = _ := by rw [hs, mul_right_comm, ← Real.rpow_add hy]; norm_num
  have ht := scale_nonneg hp0.le hy.le
  have hh : S^2 ≤ (11*scale p Y)^2 := by nlinarith only [hS,hd,ho,sq_nonneg (scale p Y)]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hh

end Fkm2014
