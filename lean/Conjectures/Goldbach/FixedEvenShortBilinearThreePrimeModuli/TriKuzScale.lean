import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriScale
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriGeomFreq

/- TriKuzScale -/
section

/-! The same frequency estimate covers both choices of the first
modulus. In the mixed case the larger frequency box is paid for
by the larger product of moduli in the Bessel argument. -/

open Filter Real
noncomputable section
namespace Tri

structure KuzBox (x D Q U E d r v : ℕ) (J K : ℝ) : Prop where
  base : Scale x D Q U
  ep : 0 < E
  dp : 0 < d
  ed : (E:ℝ)*d ≤ F Q U
  rlo : D ≤ r
  rhi : r ≤ 4*D^2
  vlo : D ≤ v
  vhi : v ≤ 2*D
  jlo : 1/2 ≤ J
  klo : 1/2 ≤ K
  jhi : J ≤ L x * F Q U * D / E
  khi : K * D ≤ 4 * L x * B x D Q U * r

private theorem log_large : ∀ᶠ x : ℕ in atTop, 10000000 ≤ log (x:ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop _)

private theorem log_four : log 4 ≤ 2 := by
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]
  norm_num
  linarith only [Real.log_two_lt_d9]

private theorem log_four_pi : log (4 * π) ∈ Set.Icc (0:ℝ) 4 := by
  constructor
  · exact log_nonneg (by linarith only [pi_gt_three])
  · rw [log_mul (by norm_num) pi_pos.ne']
    exact (add_le_add log_four ((log_le_log pi_pos pi_lt_four.le).trans log_four)).trans
      (by norm_num)

theorem kuz_short : ∀ᶠ x : ℕ in atTop, ∀ {D Q U : ℕ}, Scale x D Q U →
    4 * L x * B x D Q U ≤ (D:ℝ) := by
  filter_upwards [log_large] with x hx
  intro D Q U h
  have hxp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by have := h.hx; omega)
  have hd : 0 < (D:ℝ) := by exact_mod_cast h.hd
  have hq : 0 < (Q:ℝ) := by exact_mod_cast h.hq
  have hu : 0 < (U:ℝ) := by exact_mod_cast h.hu
  have hq' := log_le_log (mul_pos hd hq) h.qhi
  have hu' := log_le_log hu h.uhi
  rw [log_mul hd.ne' hq.ne', log_rpow hxp] at hq'
  rw [log_rpow hxp] at hu'
  unfold L B M
  apply (log_le_log_iff (by positivity) hd).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hxp, log_div (by positivity) (by positivity), log_mul (by positivity)
    (by positivity), log_pow, log_div hxp.ne' hu.ne']
  push_cast
  linarith only [log_four, hx, hq', hu']

private structure LogBox (x D U r s H : ℕ) (J K C : ℝ) : Prop where
  xp : 0 < (x:ℝ)
  up : 0 < (U:ℝ)
  rp : 0 < (r:ℝ)
  sp : 0 < (s:ℝ)
  hp : 0 < (H:ℝ)
  jp : 0 < J
  kp : 0 < K
  cp : 0 < C
  big : 10000000 ≤ log (x:ℝ)
  hl : log (x:ℝ) ≤ log (H:ℝ)
  du : log (D:ℝ) ≤ 0.151 * log (x:ℝ)
  uu : log (U:ℝ) ≤ 0.435 * log (x:ℝ)
  ru : log (r:ℝ) ≤ 2 * log (D:ℝ) + 2
  sl : log (D:ℝ) ≤ log (s:ℝ)
  su : log (s:ℝ) ≤ 0.24 * log (x:ℝ)
  cl : log (D:ℝ) + log (U:ℝ) ≤ log C
  cu : log C ≤ log (D:ℝ) + log (U:ℝ) + 1
  jl : -1 ≤ log J
  kl : -1 ≤ log K
  jk : log J + log K ≤ 0.000002 * log (x:ℝ) + 2 * log (U:ℝ) +
    2 * log (D:ℝ) + log (r:ℝ) - log (H:ℝ) + 3

private theorem log_half {t : ℝ} (h : 1/2 ≤ t) : -1 ≤ log t := by
  refine le_trans ?_ (log_le_log (by norm_num) h)
  rw [log_div (by norm_num) (by norm_num), log_one]
  linarith only [Real.log_two_lt_d9]

private theorem log_box {x D Q U E d r v : ℕ} {J K : ℝ}
    (hx : 10000000 ≤ log (x:ℝ)) (b : KuzBox x D Q U E d r v J K) :
    LogBox x D U r (d*v) (E*(2*x)) J K ((v:ℝ)*U) := by
  have h := b.base
  have hxp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by have := h.hx; omega)
  have hd : 0 < (D:ℝ) := by exact_mod_cast h.hd
  have hq : 0 < (Q:ℝ) := by exact_mod_cast h.hq
  have hu : 0 < (U:ℝ) := by exact_mod_cast h.hu
  have he : 0 < (E:ℝ) := by exact_mod_cast b.ep
  have hp : 0 < (d:ℝ) := by exact_mod_cast b.dp
  have hr : 0 < (r:ℝ) := by exact_mod_cast h.hd.trans_le b.rlo
  have hv : 0 < (v:ℝ) := by exact_mod_cast h.hd.trans_le b.vlo
  have hj : 0 < J := (by norm_num : (0:ℝ) < 1/2).trans_le b.jlo
  have hk : 0 < K := (by norm_num : (0:ℝ) < 1/2).trans_le b.klo
  have hD := log_le_log hd h.dhi
  have hU := log_le_log hu h.uhi
  have hV := log_le_log hv (show (v:ℝ) ≤ 2*D by exact_mod_cast b.vhi)
  have hV' := log_le_log hd (show (D:ℝ) ≤ v by exact_mod_cast b.vlo)
  have hE := log_nonneg (show (1:ℝ) ≤ E by exact_mod_cast b.ep)
  have hH : log ((E*(2*x):ℕ):ℝ) = log E + (log 2 + log x) := by
    push_cast
    rw [log_mul he.ne' (by positivity), log_mul (by norm_num) hxp.ne']
  rw [log_rpow hxp] at hD hU
  rw [log_mul (by norm_num) hd.ne'] at hV
  refine ⟨hxp,hu,hr,by push_cast; positivity,by push_cast; positivity,hj,hk,
    mul_pos hv hu,hx,?_,hD,hU,?_,?_,?_,?_,?_,log_half b.jlo,log_half b.klo,?_⟩
  · rw [hH]
    linarith only [hE, log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  · have hR := log_le_log hr (show (r:ℝ) ≤ 4*(D:ℝ)^2 by exact_mod_cast b.rhi)
    rw [log_mul (by norm_num) (by positivity), log_pow] at hR
    push_cast at hR
    linarith only [hR, log_four]
  · push_cast
    rw [log_mul hp.ne' hv.ne']
    linarith only [hV', log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast b.dp)]
  · have he' := log_le_log (mul_pos he hp) b.ed
    rw [F,log_mul he.ne' hp.ne',log_div hu.ne' hq.ne'] at he'
    have hQ := log_le_log (Real.rpow_pos_of_pos hxp _) h.qlo
    rw [log_rpow hxp,log_mul hd.ne' hq.ne'] at hQ
    push_cast
    rw [log_mul hp.ne' hv.ne']
    linarith only [hE, he', hU, hV, hD, hQ, hx, Real.log_two_lt_d9]
  · rw [log_mul hv.ne' hu.ne']
    linarith only [hV']
  · rw [log_mul hv.ne' hu.ne']
    linarith only [hV, Real.log_two_lt_d9]
  · have hj' := log_le_log hj b.jhi
    have hk' := log_le_log (mul_pos hk hd) b.khi
    unfold L F at hj'
    unfold L B M at hk'
    rw [log_div (by positivity) he.ne',log_mul (by positivity) hd.ne',
      log_mul (by positivity) (by positivity),log_rpow hxp,log_div hu.ne' hq.ne'] at hj'
    rw [log_mul hk.ne' hd.ne', log_mul (by positivity) hr.ne',
      log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
      log_rpow hxp, log_div (by positivity) (by positivity), log_mul hq.ne' (by positivity),
      log_pow, log_div hxp.ne' hu.ne'] at hk'
    push_cast at hk'
    rw [hH]
    linarith only [hj',hk',log_four,Real.log_two_lt_d9]

variable {x D U r s H : ℕ} {J K C : ℝ}

private theorem mixD_pos (b : LogBox x D U r s H J K C) : 0 < mixD J K C H r :=
  div_pos (mul_pos (mul_pos (by norm_num) pi_pos)
    (sqrt_pos_of_pos (mul_pos (mul_pos b.jp b.hp) b.kp))) (mul_pos b.cp (sqrt_pos_of_pos b.rp))

private theorem log_mixD (b : LogBox x D U r s H J K C) :
    log (mixD J K C H r) =
    log (4*π) + (log J + log (H:ℝ) + log K)/2 - (log C + log (r:ℝ)/2) := by
  have hjh := mul_pos b.jp b.hp
  have ht := mul_pos hjh b.kp
  unfold mixD
  rw [log_div (mul_pos (mul_pos (by norm_num) pi_pos) (sqrt_pos_of_pos ht)).ne'
    (mul_pos b.cp (sqrt_pos_of_pos b.rp)).ne',
    log_mul (mul_pos (by norm_num) pi_pos).ne' (sqrt_pos_of_pos ht).ne',
    log_mul b.cp.ne' (sqrt_pos_of_pos b.rp).ne',log_sqrt ht.le,log_sqrt b.rp.le,
    log_mul hjh.ne' b.kp.ne',log_mul b.jp.ne' b.hp.ne']

private theorem thresholds (b : LogBox x D U r s H J K C) :
    ((r*s:ℕ):ℝ) ≤ H ∧
    (H:ℝ)^(-(9:ℝ)) ≤ mixD J K C H r ∧ mixD J K C H r ≤ (H:ℝ)^(0.001/160:ℝ) ∧
    J ≤ (H:ℝ)^10 ∧ K ≤ (H:ℝ)^10 := by
  have ht := log_mixD b
  have hh := b.hp
  refine ⟨?_,?_,?_,?_,?_⟩
  · push_cast
    apply (log_le_log_iff (mul_pos b.rp b.sp) b.hp).mp
    rw [log_mul b.rp.ne' b.sp.ne']
    linarith only [b.ru,b.su,b.du,b.big,b.hl]
  · apply (log_le_log_iff (rpow_pos_of_pos b.hp _) (mixD_pos b)).mp
    rw [log_rpow b.hp, ht]
    linarith only [b.ru,b.du,b.uu,b.cu,b.jl,b.kl,b.hl,b.big,log_four_pi.1]
  · apply (log_le_log_iff (mixD_pos b) (rpow_pos_of_pos b.hp _)).mp
    rw [log_rpow b.hp, ht]
    linarith only [b.jk,b.cl,b.hl,b.big,log_four_pi.2]
  · apply (log_le_log_iff b.jp (by positivity)).mp
    rw [log_pow]
    push_cast
    linarith only [b.jk,b.kl,b.ru,b.du,b.uu,b.hl,b.big]
  · apply (log_le_log_iff b.kp (by positivity)).mp
    rw [log_pow]
    push_cast
    linarith only [b.jk,b.jl,b.ru,b.du,b.uu,b.hl,b.big]

private theorem log_max_le {a b c : ℝ} (ha : log a ≤ c) (hb : log b ≤ c) :
    log (max a b) ≤ c := by
  rcases le_total a b with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private theorem log_one_add_le {a t : ℝ} (ha : 0 < a) (hu : log a ≤ t) (ht : 0 ≤ t) :
    log (1+a) ≤ 1+t := by
  have hm : 0 < max 1 a := by positivity
  refine (log_le_log (by positivity) (show 1+a ≤ 2 * max 1 a by
    linarith only [le_max_left (1:ℝ) a, le_max_right (1:ℝ) a])).trans ?_
  rw [log_mul (by norm_num) hm.ne']
  exact add_le_add (by linarith only [log_two_lt_d9]) (log_max_le (by simpa using ht) hu)

private theorem correction (b : LogBox x D U r s H J K C) :
    log (1 + √(K/((r:ℝ)*s)) * √(2*J)) ≤ 0.0106 * log (x:ℝ) := by
  have hr := mul_pos b.rp b.sp
  have ha := div_pos b.kp hr
  have ht := mul_pos (by norm_num : (0:ℝ) < 2) b.jp
  rw [show 0.0106 * log (x:ℝ) = 1 + (0.0106 * log (x:ℝ) - 1) by ring]
  refine log_one_add_le (mul_pos (sqrt_pos_of_pos ha) (sqrt_pos_of_pos ht)) ?_
    (by linarith only [b.big])
  rw [log_mul (sqrt_pos_of_pos ha).ne' (sqrt_pos_of_pos ht).ne',log_sqrt ha.le,
    log_sqrt ht.le,log_div b.kp.ne' hr.ne',log_mul b.rp.ne' b.sp.ne',
    log_mul (by norm_num) b.jp.ne']
  linarith only [b.jk,b.sl,b.du,b.uu,b.hl,b.big,log_two_lt_d9]

private theorem freq_pair (b : LogBox x D U r s H J K C) :
    log (max 1 (mixD J K C H r)⁻¹ * √(J*K/((r:ℝ)*s))) ≤ log (U:ℝ) +
      log (D:ℝ) - log (H:ℝ)/2 - log (s:ℝ)/2 + 0.000002 * log (x:ℝ) := by
  have hp := mul_pos b.jp b.kp
  have hr := mul_pos b.rp b.sp
  have ha := div_pos hp hr
  rw [log_mul (by positivity) (sqrt_pos_of_pos ha).ne',log_sqrt ha.le,
    log_div hp.ne' hr.ne',log_mul b.rp.ne' b.sp.ne',log_mul b.jp.ne' b.kp.ne',
    ← le_sub_iff_add_le]
  apply log_max_le
  · rw [log_one]
    linarith only [b.jk,b.big]
  · rw [log_inv,log_mixD b]
    linarith only [b.cu,b.big,log_four_pi.1]

private theorem unit_cost (b : LogBox x D U r s H J K C) :
    mixCost H r s H 0.001 J K C 1 1 ≤ (U:ℝ)*(x:ℝ)^(-0.009:ℝ) := by
  let A := max ((H:ℝ)^(1/4:ℝ)) (√((r*s:ℕ):ℝ))
  let X := max 1 (mixD J K C H r)⁻¹ * √(J*K/((r:ℝ)*s))
  let Y := 1 + √(K/((r:ℝ)*s)) * √(2*J)
  have hh := b.hp
  have hj := b.jp
  have hk := b.kp
  have hr := b.rp
  have hs := b.sp
  have ha : 0 < A := (rpow_pos_of_pos hh _).trans_le (le_max_left _ _)
  have hx : 0 < X := by unfold X; positivity
  have hy : 0 < Y := by unfold Y; positivity
  have hm : log A ≤ log (U:ℝ) - 0.009 * log (x:ℝ) -
      (0.001 * log (H:ℝ) + log (r:ℝ)/2 + log X + log Y) := by
    have hX : log X ≤ log (U:ℝ) + log (D:ℝ) - log (H:ℝ)/2 -
        log (s:ℝ)/2 + 0.000002 * log (x:ℝ) := freq_pair b
    have hY : log Y ≤ 0.0106 * log (x:ℝ) := correction b
    apply log_max_le
    · rw [log_rpow hh]
      linarith only [hX,hY,b.ru,b.sl,b.du,b.hl,b.big]
    · push_cast
      rw [log_sqrt (mul_pos hr hs).le,log_mul hr.ne' hs.ne']
      linarith only [hX,hY,b.ru,b.du,b.hl,b.big]
  simp only [mixCost,one_mul,mul_one]
  change (H:ℝ)^(0.001:ℝ) * A * (√(r:ℝ) * (X * Y)) ≤ _
  apply (log_le_log_iff (by positivity) (mul_pos b.up (rpow_pos_of_pos b.xp _))).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) ha.ne',
    log_mul (sqrt_pos_of_pos hr).ne' (by positivity),log_mul hx.ne' hy.ne',
    log_rpow hh,log_sqrt hr.le,log_mul b.up.ne' (rpow_pos_of_pos b.xp _).ne',log_rpow b.xp]
  linarith only [hm]

theorem kuz_scale : ∀ᶠ x : ℕ in atTop, ∀ {D Q U E d r v : ℕ} {J K : ℝ},
    KuzBox x D Q U E d r v J K →
    let H := E*(2*x)
    let C := (v:ℝ)*U
    ((r*(d*v):ℕ):ℝ) ≤ H ∧
    (H:ℝ)^(-(9:ℝ)) ≤ mixD J K C H r ∧ mixD J K C H r ≤ (H:ℝ)^(0.001/160:ℝ) ∧
    J ≤ (H:ℝ)^10 ∧ K ≤ (H:ℝ)^10 ∧
    ∀ {R Z : ℝ}, 0 ≤ R → 0 ≤ Z →
    mixCost H r (d*v) H 0.001 J K C R Z ≤ R * Z * ((U:ℝ)*(x:ℝ)^(-0.009:ℝ)) := by
  filter_upwards [log_large] with x hx
  intro D Q U E d r v J K h
  dsimp only
  have b := log_box hx h
  obtain ⟨h1,h2,h3,h4,h5⟩ := thresholds b
  refine ⟨h1,h2,h3,h4,h5,?_⟩
  intro R Z hR hZ
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (unit_cost b) (mul_nonneg hR hZ))
  unfold mixCost
  ring

end Tri
end

end
