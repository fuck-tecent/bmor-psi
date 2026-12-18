import Mathlib
import Conjectures.TriangleLogSaving.Lc3.BadHarm
import Conjectures.Goldbach.GrhProgressionError

open Finset Filter
namespace LC3
namespace BadAux

def rest (n : ℕ) := n / n.minFac

theorem rest_spec {n : ℕ} (hn : 2 ≤ n) (hp : 2 < n.minFac) :
    1 ≤ rest n ∧ rest n ≤ n ∧ (rest n = 1 ∨ n.minFac ≤ (rest n).minFac) ∧
    n % 2 = 1 ∧ (rest n).Coprime 2 := by
  have hdiv := Nat.div_dvd_of_dvd (Nat.minFac_dvd n)
  have hcop : n.Coprime 2 := by
    refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    exact (not_le.mpr hp) (Nat.minFac_le_of_dvd (by decide) hd)
  refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd n)) (by omega),
    Nat.div_le_self _ _, ?_, Nat.odd_iff.mp (Nat.coprime_two_right.mp hcop),
    hcop.of_dvd_left hdiv⟩
  by_cases heq : rest n = 1
  · exact Or.inl heq
  · exact Or.inr (Nat.minFac_le_of_dvd (Nat.minFac_prime heq).two_le
      (dvd_trans (Nat.minFac_dvd _) hdiv))

theorem rest_mod {n n' q d : ℕ} (hd : rest n = d) (hd' : rest n' = d)
    (hn : n % 2 = 1) (hn' : n' % 2 = 1)
    (hs : n / 2 % q = n' / 2 % q) (hc : d.Coprime q) :
    n.minFac % q = n'.minFac % q := by
  apply Nat.ModEq.cancel_left_of_coprime hc.symm
  have t : n / 2 ≡ n' / 2 [MOD q] := hs
  have h : n ≡ n' [MOD q] := by
    have w := (t.mul_left 2).add_right 1
    rwa [show 2 * (n / 2) + 1 = n by omega,
      show 2 * (n' / 2) + 1 = n' by omega] at w
  rwa [show d * n.minFac = n by rw [← hd]; exact Nat.div_mul_cancel (Nat.minFac_dvd _),
       show d * n'.minFac = n' by rw [← hd']; exact Nat.div_mul_cancel (Nat.minFac_dvd _)]

def bound (N B : ℕ) : Prop :=
  ∀ a X : ℕ, a.Coprime (2 ^ B) →
    (N : ℝ) ^ ((23 : ℝ) / 1000) < (X : ℝ) → X ≤ 2 * N →
    (∑ p ∈ (range (X + 1)).filter (fun k => k % (2^B) = a % (2^B)),
      ArithmeticFunction.vonMangoldt p) ≤ 3 * (X : ℝ) / (2 : ℝ)^B

theorem prime_fiber {N B d s : ℕ} {T : Finset ℕ}
    (hN : 1 < N) (ht : 2 ≤ (N : ℝ) ^ ((23 : ℝ) / 1000)) (hb : bound N B)
    (hT : ∀ n ∈ T, 2 ≤ n ∧ n ≤ 2 * N ∧
      (N : ℝ) ^ ((23 : ℝ) / 1000) < (n.minFac : ℝ) ∧
      rest n = d ∧ n / 2 % (2^B) = s) :
    (T.card : ℝ) ≤ 300 * (N:ℝ) / (2 : ℝ)^B / Real.log N * (1 / (d:ℝ)) := by
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  have hL := Real.log_pos hN'
  rcases T.eq_empty_or_nonempty with h | ⟨n,hn⟩
  · rw [h,card_empty,Nat.cast_zero]
    positivity
  have hp : ∀ u ∈ T, 2 < u.minFac := by
    intro u hu
    exact_mod_cast ht.trans_lt (hT u hu).2.2.1
  have hst := hT n hn
  obtain ⟨hd,_,_,ho,hc⟩ := rest_spec hst.1 (hp n hn)
  rw [hst.2.2.2.1] at hd hc
  let X := 2 * N / d
  let a := n.minFac
  have hax : ∀ u ∈ T, u.minFac ≤ X := by
    intro u hu
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [← (hT u hu).2.2.2.1]
    exact (Nat.mul_div_cancel' (Nat.minFac_dvd u)).trans_le (hT u hu).2.1
  have ha2 := hp n hn
  have hn2 : 2 ≤ n := hst.1
  have ha : a.Coprime (2^B) :=
    (Nat.coprime_two_right.mpr ((Nat.minFac_prime (by omega : n ≠ 1)).odd_of_ne_two
      (by omega))).pow_right B
  have hap := hb a X ha (hst.2.2.1.trans_le (by exact_mod_cast hax n hn))
    (Nat.div_le_self _ _)
  have hsub : T.image Nat.minFac ⊆ (range (X+1)).filter (fun k => k % (2^B) = a % (2^B)) := by
    intro p h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    have hv := hT u hu
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hax u hu)),
      rest_mod hv.2.2.2.1 hst.2.2.2.1 (rest_spec hv.1 (hp u hu)).2.2.2.1 ho
        (hv.2.2.2.2.trans hst.2.2.2.2.symm) (hc.pow_right B)⟩
  have hinj : Set.InjOn Nat.minFac (T : Set ℕ) := by
    intro u hu v hv huv
    have eqn : ∀ j ∈ T, d * j.minFac = j := by
      intro j hj
      rw [← (hT j hj).2.2.2.1]
      exact Nat.div_mul_cancel (Nat.minFac_dvd _)
    exact (eqn u hu).symm.trans ((congrArg (d * ·) huv).trans (eqn v hv))
  have hmain : (T.card:ℝ) * ((23:ℝ)/1000 * Real.log N) ≤
      3 * (X:ℝ) / (2:ℝ)^B := by
    rw [← card_image_iff.mpr hinj, ← nsmul_eq_mul, ← sum_const]
    apply le_trans _ hap
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg))
    refine sum_le_sum ?_
    intro p h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    have h2 := (hT u hu).1
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.minFac_prime (by omega : u ≠ 1)),
      ← Real.log_rpow (by linarith : (0:ℝ) < N)]
    exact Real.log_le_log (by positivity) (hT u hu).2.2.1.le
  have hx : (X:ℝ) ≤ 2 * (N:ℝ) / (d:ℝ) := by
    have h : (↑(2*N/d) : ℝ) ≤ ↑(2*N) / (d:ℝ) := Nat.cast_div_le
    push_cast at h
    exact h
  have hx' := hmain.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 3)) (by positivity))
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 23/1000 * Real.log N)).mp
  apply hx'.trans
  field_simp
  norm_num

theorem bound_count {N B : ℕ} (hN : 1 < N) (ht : 2 ≤ (N : ℝ) ^ ((23 : ℝ) / 1000))
    (hb : bound N B)
    (har : (∑ d ∈ (Icc 1 (2 * N)).filter (fun d =>
      d = 1 ∨ (N:ℝ)^((23:ℝ)/1000) < (d.minFac:ℝ)), (1:ℝ)/(d:ℝ)) ≤ 200)
    (S : Finset ℕ) :
    (((Icc 2 (2*N)).filter (fun n => (N:ℝ)^((23:ℝ)/1000) < (n.minFac:ℝ) ∧
      n / 2 % (2^B) ∈ S)).card:ℝ) ≤
      60000 * (S.card:ℝ) / (2:ℝ)^B * (N:ℝ) / Real.log N := by
  let D := (Icc 1 (2 * N)).filter (fun d => d = 1 ∨ (N:ℝ)^((23:ℝ)/1000) < (d.minFac:ℝ))
  let T := (Icc 2 (2*N)).filter (fun n => (N:ℝ)^((23:ℝ)/1000) < (n.minFac:ℝ) ∧
    n / 2 % (2^B) ∈ S)
  let f := fun n : ℕ => n / 2 % (2^B)
  have hmaps : Set.MapsTo f T S := by
    intro u hu
    exact (mem_filter.mp hu).2.2
  have hmaps' : ∀ s : ℕ, Set.MapsTo rest (↑(T.filter (fun n => f n = s)) : Set ℕ) D := by
    intro s n hn
    obtain ⟨hni,ht',_⟩ := mem_filter.mp (mem_filter.mp hn).1
    obtain ⟨hn2,hnN⟩ := mem_Icc.mp hni
    obtain ⟨hle,hu,ho,_⟩ := rest_spec hn2 (by exact_mod_cast ht.trans_lt ht')
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hle,hu.trans hnN⟩, ho.imp_right ?_⟩
    intro h
    exact ht'.trans_le (by exact_mod_cast h)
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  have hL := Real.log_pos hN'
  change (T.card:ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise hmaps,Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ S, (300 * (N:ℝ) / (2 : ℝ)^B / Real.log N) * 200 := by
      refine sum_le_sum (fun s _ => ?_)
      rw [card_eq_sum_card_fiberwise (hmaps' s), Nat.cast_sum]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left har
        (by positivity : 0 ≤ 300 * (N:ℝ) / (2:ℝ)^B / Real.log N))
      rw [mul_sum]
      refine sum_le_sum (fun d _ => prime_fiber (s := s) hN ht hb ?_)
      intro n hn
      obtain ⟨hu,hd⟩ := mem_filter.mp hn
      obtain ⟨hv,hs⟩ := mem_filter.mp hu
      obtain ⟨hi,hl,_⟩ := mem_filter.mp hv
      exact ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,hl,hd,hs⟩
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem small_error {N X R C : ℝ} (hN : 4 ≤ N) (hX : 2 ≤ X) (hR : 1 ≤ R)
    (hC : 0 < C) (hx : N ^ ((23:ℝ)/1000) < X) (hx' : X ≤ 2 * N)
    (hq : R ≤ N ^ ((1:ℝ)/1000))
    (hc : 16 * C * (Real.log N)^2 ≤ N ^ ((1:ℝ)/100)) :
    C * Real.sqrt X * (Real.log (2 * R * X))^2 ≤ X / R := by
  have hN' : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hx0 : 0 < X := by linarith
  have hr0 : 0 < R := by linarith
  have hq' : R ≤ N := by
    apply hq.trans
    simpa using Real.rpow_le_rpow_of_exponent_le hN' (by norm_num : (1:ℝ)/1000 ≤ 1)
  have hlog : (Real.log (2*R*X))^2 ≤ (4 * Real.log N)^2 := by
    have harg : 2 * R * X ≤ N^3 := by
      calc
        _ ≤ 2 * N * (2 * N) := by gcongr
        _ = 4 * N^2 := by ring
        _ ≤ N * N^2 := by gcongr
        _ = _ := by ring
    have h := Real.log_le_log (by positivity) harg
    rw [Real.log_pow] at h
    norm_num at h
    exact pow_le_pow_left₀ (Real.log_nonneg (by nlinarith))
      (by linarith [Real.log_nonneg hN']) _
  have hsq : N ^ ((1:ℝ)/1000) * N ^ ((1:ℝ)/100) ≤ Real.sqrt X := by
    rw [← Real.rpow_add hN0]
    apply (Real.le_sqrt (by positivity) hx0.le).mpr
    rw [← Real.rpow_mul_natCast hN0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hN' (by norm_num)).trans hx.le
  apply (le_div_iff₀ hr0).2
  calc
    _ ≤ C * Real.sqrt X * (4 * Real.log N)^2 * R := by gcongr
    _ = R * (16 * C * (Real.log N)^2) * Real.sqrt X := by ring
    _ ≤ N ^ ((1:ℝ)/1000) * N ^ ((1:ℝ)/100) * Real.sqrt X := by gcongr
    _ ≤ Real.sqrt X * Real.sqrt X := by gcongr
    _ = X := Real.mul_self_sqrt hx0.le

theorem ap_aux (hg : Goldbach.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ B : ℕ, 0 < B →
      (2:ℝ)^B ≤ (N:ℝ)^((1:ℝ)/1000) → bound N B := by
  obtain ⟨C,hC,hap⟩ := Conjectures.Goldbach.GrhProgressionError hg
  have hu : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/100)).bound
    (show 0 < (16*C)⁻¹ by positivity)
  filter_upwards [hu.eventually he, hu.eventually (eventually_ge_atTop 4),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<23/1000)).comp hu).eventually
      (eventually_ge_atTop 2)] with N herr hN ht B hB hq a X ha hx hx'
  change 4 ≤ (N:ℝ) at hN
  change 2 ≤ (N:ℝ)^((23:ℝ)/1000) at ht
  have hn0 : 0 < (N:ℝ) := by linarith
  have hw : 16 * C * (Real.log N)^2 ≤ (N:ℝ) ^ ((1:ℝ)/100) := by
    simp only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (Real.log N)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ) ^ ((1:ℝ)/100))] at herr
    exact (le_inv_mul_iff₀ (by positivity : 0 < 16 * C)).mp herr
  have hX : 2 ≤ (X:ℝ) := ht.trans hx.le
  have hq' : 1 ≤ (2:ℝ)^B := one_le_pow₀ (by norm_num)
  have ha0 := (abs_le.mp (hap (2^B) a X (by positivity) ha (by exact_mod_cast hX))).2
  rw [Nat.totient_prime_pow Nat.prime_two hB, Nat.cast_pow,
    show (2:ℕ)-1 = 1 by norm_num, mul_one] at ha0
  push_cast at ha0
  have herr' := small_error hN hX hq' hC hx (by exact_mod_cast hx') hq hw
  have hm : (X:ℝ) / (2:ℝ)^(B-1) = 2 * (X:ℝ) / (2:ℝ)^B := by
    rw [show (2:ℝ)^B = 2^(B-1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hB]]
    field_simp
  rw [hm] at ha0
  exact (sub_le_iff_le_add.mp ha0).trans
    ((add_le_add_left herr' _).trans_eq (by ring))

theorem block_bounds {L : ℝ} (hL : 2 ≤ L)
    (hup : 1000 ≤ L^((9:ℝ)/10)) :
    let B := 2*((⌊L^((1:ℝ)/10)⌋₊ - 1)/2)+1
    0 < B ∧ (B:ℝ) * Real.log 2 ≤ (1:ℝ)/1000 * L ∧
    L^((1:ℝ)/20) ≤ 2 * Real.sqrt B := by
  intro B
  have hL0 : 0 < L := by linarith
  let y := L ^ ((1:ℝ)/10)
  have hy : 1 ≤ y := Real.one_le_rpow (by linarith) (by norm_num)
  have hu : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  change 1 ≤ ⌊L ^ ((1:ℝ)/10)⌋₊ at hu
  have hb : 0 < B := by unfold B; omega
  have hb1 : B ≤ ⌊y⌋₊ := by unfold B y; omega
  have hb2 : ⌊y⌋₊ + 1 ≤ 4*B := by unfold B y; omega
  have hby : (B:ℝ) ≤ y := (Nat.cast_le.mpr hb1).trans (Nat.floor_le (by linarith))
  refine ⟨hb, ?_, ?_⟩
  · calc
      _ ≤ (B:ℝ) * 1 := by gcongr; linarith [Real.log_two_lt_d9]
      _ ≤ y := by rw [mul_one]; exact hby
      _ = (1:ℝ)/1000 * (y * 1000) := by ring
      _ ≤ (1:ℝ)/1000 * (y * L^((9:ℝ)/10)) := by gcongr
      _ = _ := by unfold y; rw [← Real.rpow_add hL0]; norm_num
  · have ht : y < ((⌊y⌋₊ + 1 : ℕ):ℝ) := Nat.lt_succ_floor y
    have hu' : y ≤ 4 * (B:ℝ) := ht.le.trans (by exact_mod_cast hb2)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hL0.le]
    convert hu' using 1 <;> norm_num [y]

theorem log_bits {M : ℕ} (hM : 1 ≤ M) {L : ℝ} (hL : 2 ≤ L) (hL' : 1 ≤ Real.log L)
    (hm : (M:ℝ) * Real.log 2 ≤ L) :
    (Nat.log 2 (M ^ 6000) : ℝ) + 1 ≤ 24001 * Real.log L := by
  let r := Nat.log 2 (M ^ 6000)
  have hr : (2:ℝ)^r ≤ (M:ℝ)^6000 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by positivity : M^6000 ≠ 0)
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow,Real.log_pow] at hl
  have hM' : 0 < (M:ℝ) := by positivity
  have hM2 : (M:ℝ) ≤ L^2 := by nlinarith only [hm, hL, hM', Real.log_two_gt_d9]
  have hM3 := Real.log_le_log hM' hM2
  rw [Real.log_pow] at hM3
  norm_num at hl hM3
  change (r:ℝ) + 1 ≤ _
  nlinarith only [hL', hl, hM3, Real.log_two_gt_d9, show (0:ℝ) ≤ r by positivity]

theorem card_small {L ε r : ℝ} {B : ℕ} {S : Finset ℕ}
    (he : 0 < ε) (hB : 0 < B)
    (hhi : L ^ ((1:ℝ)/20) ≤ 2 * Real.sqrt B)
    (hr : r + 1 ≤ 24001 * Real.log L)
    (hlo : Real.log L ≤ ε / 300000000000 * L ^ ((1:ℝ)/20))
    (hs : (S.card:ℝ) ≤ 100 * (r + 1) * (2:ℝ)^B / Real.sqrt B) :
    60000 * (S.card:ℝ) / (2:ℝ)^B ≤ ε := by
  have hl : 6000000 * (r + 1) ≤ ε * Real.sqrt B := by
    calc
      _ ≤ 6000000 * (24001 * (ε / 300000000000 * L ^ ((1:ℝ)/20))) := by
        exact mul_le_mul_of_nonneg_left (hr.trans
          (mul_le_mul_of_nonneg_left hlo (by norm_num))) (by norm_num)
      _ ≤ 6000000 * (24001 * (ε / 300000000000 * (2 * Real.sqrt B))) := by gcongr
      _ ≤ _ := by nlinarith [show 0 ≤ ε * Real.sqrt B by positivity]
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^B)).mpr
  have hb := Real.sqrt_pos_of_pos (by positivity : (0:ℝ) < B)
  calc
    _ ≤ 60000 * (100 * (r+1) * (2:ℝ)^B / Real.sqrt B) := by gcongr
    _ = 6000000 * (r+1) / Real.sqrt B * (2:ℝ)^B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mpr hl) (by positivity)

end BadAux

open BadAux in
theorem badAP (hg : Goldbach.GRH) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ M : ℕ in Filter.atTop,
      let N := 4 * (2:ℕ)^M
      let B := 2 * ((⌊(Real.log (N:ℝ))^((1:ℝ)/10)⌋₊ - 1)/2)+1
      let r := Nat.log 2 (M^6000)
      ∀ S : Finset ℕ, S ⊆ Finset.range (2^B) →
        (S.card:ℝ) ≤ 100 * (r+1) * (2:ℝ)^B / Real.sqrt B →
        (((Finset.Icc 2 (2*N)).filter (fun n =>
          (N:ℝ)^((23:ℝ)/1000) < (n.minFac:ℝ) ∧ (n/2) % (2^B) ∈ S)).card:ℝ)
          ≤ ε * N / Real.log N := by
  have hn : Tendsto (fun M : ℕ => 4 * (2:ℕ)^M) atTop atTop := by
    exact tendsto_atTop_mono (f := fun M : ℕ => (2:ℕ)^M)
      (fun M => by omega) (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  have hu : Tendsto (fun M : ℕ => ((4 * (2:ℕ)^M:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hL := Real.tendsto_log_atTop.comp hu
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/20)).bound
    (show 0 < ε / 300000000000 by positivity)
  filter_upwards [eventually_ge_atTop 1, hn.eventually (eventually_gt_atTop 1),
    hn.eventually (ap_aux hg), hn.eventually badHarm,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<23/1000)).comp hu).eventually
      (eventually_ge_atTop 2),
    hL.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/10)).comp hL).eventually
      (eventually_ge_atTop 1000), hL.eventually hlo] with M hM hN hap har ht hL2 hL1 hL9 hs
  intro N B r S _ hS
  let L := Real.log (N:ℝ)
  change 2 ≤ L at hL2
  change 1 ≤ Real.log L at hL1
  change 1000 ≤ L^((9:ℝ)/10) at hL9
  change ‖Real.log L‖ ≤ ε / 300000000000 * ‖L^((1:ℝ)/20)‖ at hs
  have hlp : 0 < L := by linarith only [hL2]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith only [hL1] : 0 ≤ Real.log L),
    abs_of_nonneg (by positivity : 0 ≤ L^((1:ℝ)/20))] at hs
  obtain ⟨hB,hb,hhi⟩ := block_bounds hL2 hL9
  have hn0 : (0:ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hq : (2:ℝ)^B ≤ (N:ℝ)^((1:ℝ)/1000) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_rpow hn0]
    exact hb
  have hm : (M:ℝ) * Real.log 2 ≤ L := by
    unfold L N
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    exact le_add_of_nonneg_left (Real.log_nonneg (by norm_num))
  have hsmall := card_small he hB hhi (log_bits hM hL2 hL1 hm) hs hS
  have hcount := bound_count hN ht (hap B hB hq) har S
  exact hcount.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsmall hn0.le) hlp.le)

end LC3
