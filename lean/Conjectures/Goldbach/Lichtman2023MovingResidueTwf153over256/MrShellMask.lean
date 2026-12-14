import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrShellBasics

/-! The low moduli and the discarded prime powers.
The prime-power estimate adapts ABL.Mesh.nonunit_mass in
AssingBlomerLi2021UniformPrimesApBeyondRoot.MeshEdge, following ABL.Low.nonunits
in LowPrefix and OAI.LargePrimeGaps.vonMangoldt_noncoprime_sum_le in
Conjectures.Goldbach.ArcMajorFloor (OpenAI, openai/math, revision
f5702854040e97fa7675c21ba37a9608f5f92dd3, Apache 2.0). -/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter ArithmeticFunction
open Wang2.Pack (save clean clean_apply)
open BB.Blocks (cut cut_apply)
open scoped Classical

namespace MR.Completion

private theorem nonunit_mass {x D : ℕ} (hx : 2 ≤ x) (hD : 0 < D)
    (hDX : (D:ℝ) ≤ (x:ℝ)^2) (y : ℕ) :
    (∑ t ∈ Ioc y x with ¬ t.Coprime D, vonMangoldt t)
      ≤ 4 * Real.log x ^ 2 := by
  have log_two_low : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    linarith
  let r := Nat.log 2 x
  have hsub :
      ((Ioc y x).filter (fun t => ¬t.Coprime D)).filter (fun t => vonMangoldt t ≠ 0)
      ⊆ (D^r).divisors := by
    intro t ht
    obtain ⟨h, hΛ⟩ := mem_filter.mp ht
    obtain ⟨hm, hc⟩ := mem_filter.mp h
    obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hΛ)
    have hd : p ∣ D := by
      by_contra h'
      exact hc ((hp.coprime_iff_not_dvd.mpr h').pow_left k)
    have hk : k ≤ r := by
      apply Nat.le_log_of_pow_le (by decide : 1 < 2)
      exact (Nat.pow_le_pow_left hp.two_le k).trans (mem_Ioc.mp hm).2
    exact Nat.mem_divisors.mpr
      ⟨(pow_dvd_pow_of_dvd hd k).trans (pow_dvd_pow D hk), pow_ne_zero _ (by omega)⟩
  have hr : (r : ℝ) ≤ 2 * Real.log x := by
    have h2 : (2 : ℝ)^r ≤ x := by exact_mod_cast Nat.pow_log_le_self 2 (show x ≠ 0 by omega)
    have h := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h
    linarith only [h, mul_le_mul_of_nonneg_left log_two_low (Nat.cast_nonneg r)]
  have hl : Real.log D ≤ 2 * Real.log x := by
    have h' := Real.log_le_log (by positivity) hDX
    rw [Real.log_pow] at h'
    norm_num at h'
    exact h'
  calc
    _ = ∑ t ∈ ((Ioc y x).filter (fun t => ¬t.Coprime D)).filter
          (fun t => vonMangoldt t ≠ 0), vonMangoldt t := (sum_filter_ne_zero _).symm
    _ ≤ ∑ t ∈ (D^r).divisors, vonMangoldt t :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    _ = (r : ℝ) * Real.log D := by rw [vonMangoldt_sum, Nat.cast_pow, Real.log_pow]
    _ ≤ 2 * Real.log x * (2 * Real.log x) :=
      mul_le_mul hr hl (Real.log_natCast_nonneg D) ((Nat.cast_nonneg _).trans hr)
    _ = _ := by ring

private lemma kernel_bound {q : ℕ} (hq : 0 < q) (J n : ℕ) :
    |hbKernel J q n| ≤ 1 := by
  have ht : 1 ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hv := inv_le_one_of_one_le₀ ht
  have hn : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  rw [hbKernel, abs_le]
  split_ifs <;> constructor <;> linarith

variable {ε : ℝ} {H q : ℕ} {x : Shell}

private lemma clean_error (h : Site ε H x) (hq : 0 < q) (hqh : q ≤ H) :
    |ABL.original x.a q x.lo x.hi -
        centered H x.J q (cut x.lo x.hi (clean x.W vonMangoldt))| ≤
      4 * Real.log H ^ 2 := by
  have hb := h.big
  have hi := h.high
  have hw : 0 < x.W := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr h.ne)
  have hr := h.rep q hq (hqh.trans (Nat.le_self_pow (by decide : 10 ≠ 0) H))
  let S := (Ioc x.lo x.hi).filter fun n => n.Coprime x.W
  have hs : S ⊆ (Ico 1 H).filter Odd := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    have := mem_Ioc.mp hn1
    refine mem_filter.mpr ⟨mem_Ico.mpr (by omega), ?_⟩
    exact Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp hn2).1
  have he : centered H x.J q (cut x.lo x.hi (clean x.W vonMangoldt)) =
      ∑ n ∈ S, vonMangoldt n * hbKernel x.J q n := by
    unfold centered
    rw [← sum_subset hs]
    · refine sum_congr rfl fun n hn => ?_
      obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
      rw [cut_apply, ite_eq_left hn1, clean_apply, ite_eq_left hn2.symm]
    · intro n _ hn
      rw [cut_apply, clean_apply]
      by_cases hn1 : n ∈ Ioc x.lo x.hi
      · have hn2 : ¬ x.W.Coprime n := fun e => hn (mem_filter.mpr ⟨hn1, e.symm⟩)
        rw [ite_eq_left hn1, ite_eq_right hn2, zero_mul]
      · rw [ite_eq_right hn1, zero_mul]
  have hh : ABL.original x.a q x.lo x.hi =
      (∑ n ∈ S, vonMangoldt n * hbKernel x.J q n) +
      ∑ n ∈ Ioc x.lo x.hi with ¬n.Coprime x.W, vonMangoldt n * hbKernel x.J q n := by
    unfold S
    rw [sum_filter_add_sum_filter_not]
    exact sum_congr rfl fun n _ => by rw [kernel_eq hr]
  rw [he, hh, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (nonunit_mass (D := x.W) (x := H) (by omega) hw
    (by exact_mod_cast h.gate) x.lo)
  refine le_trans (sum_le_sum (g := fun n => vonMangoldt n) ?_) ?_
  · intro n _
    rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (kernel_bound hq _ _)
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    have := mem_Ioc.mp hn1
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega), hn2⟩

private lemma short_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℤ} {q H l u : ℕ},
      4 ≤ H → l ≤ u → u ≤ H → 0 < q → q ≤ H → q.Coprime a.natAbs →
      |ABL.original a q l u| ≤ C * Real.sqrt H * (Real.log H)^2 := by
  obtain ⟨C, hC, hb⟩ := ABL.Low.comparison
  refine ⟨2 * C, by linarith, ?_⟩
  intro a q H l u hH hl hu hq hqh huq
  rw [eq_sub_of_add_eq (original_add a q hl hu)]
  exact (abs_sub _ _).trans ((add_le_add
    (hb hH (hl.trans hu) hq hqh huq).1 (hb hH hu hq hqh huq).1).trans_eq (by ring))

private lemma weighted {s : Finset ℕ} {B K : ℝ} {f : ℕ → ℝ}
    (h : Site ε H x) (hB : 0 ≤ B) (hc : (s.card : ℝ) ≤ K)
    (hf : ∀ q ∈ s, |f q| ≤ B) :
    |∑ q ∈ s, x.lam q * f q| ≤ K * B := by
  calc
    _ ≤ ∑ q ∈ s, |x.lam q * f q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ s, B := by
      refine sum_le_sum fun q hq => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (h.bound q).1).trans (hf q hq)
    _ = (s.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hB

private lemma mod_info (h : Site ε H x) (hq : q ∈ allMods x.D x.a) :
    0 < q ∧ q ≤ H ∧ q.Coprime x.a.natAbs := by
  obtain ⟨hm, hc⟩ := mem_filter.mp hq
  obtain ⟨hp, hr⟩ := mem_Ioc.mp hm
  refine ⟨hp, Nat.cast_le (α := ℝ) |>.mp ?_, hc⟩
  exact (Nat.cast_le.mpr hr).trans ((Nat.floor_le (zero_le_one.trans h.level)).trans h.le)

private lemma comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {H : ℕ} {x : Shell}, Site ε H x →
      |amount x.D x.a x.lam x.lo x.hi - probe H x (clean x.W vonMangoldt)| ≤
        (H : ℝ) ^ (0.999 : ℝ) * (C * (Real.log H)^2) +
        (H : ℝ) ^ (0.598 : ℝ) * (4 * (Real.log H)^2) := by
  obtain ⟨C, hC, hb⟩ := short_bound
  refine ⟨C, hC, ?_⟩
  intro ε H x h
  have hH := h.big
  have hi := h.high
  let S := allMods x.D x.a
  let T := S.filter fun q => q ≤ threshold H
  have hm : S.filter (fun q => ¬ q ≤ threshold H) = mods H x := by
    ext q
    unfold S allMods mods
    rw [mem_filter, mem_filter, mem_filter, mem_Ioc, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hu⟩, hc⟩, hv⟩
      exact ⟨⟨lt_of_not_ge hv, hu⟩, hc⟩
    · rintro ⟨⟨hv, hu⟩, hc⟩
      exact ⟨⟨⟨by omega, hu⟩, hc⟩, not_le.mpr hv⟩
  have hms : mods H x ⊆ S := by
    rw [← hm]
    exact filter_subset _ _
  have htc : (T.card : ℝ) ≤ (H : ℝ) ^ (0.499 : ℝ) := by
    have ht : T ⊆ Ioc 0 (threshold H) := by
      intro q hq
      obtain ⟨hs, hu⟩ := mem_filter.mp hq
      exact mem_Ioc.mpr ⟨(mod_info h hs).1, hu⟩
    refine (Nat.cast_le.mpr (card_le_card ht)).trans ?_
    rw [Nat.card_Ioc, Nat.sub_zero]
    exact Nat.floor_le (by positivity)
  have hmc : ((mods H x).card : ℝ) ≤ (H : ℝ) ^ (0.598 : ℝ) := by
    have hs : S ⊆ Ioc 0 ⌊x.D⌋₊ := filter_subset _ _
    refine (Nat.cast_le.mpr (card_le_card (hms.trans hs))).trans ?_
    rw [Nat.card_Ioc, Nat.sub_zero]
    exact (Nat.floor_le (zero_le_one.trans h.level)).trans h.cap
  have hlo : |∑ q ∈ T, x.lam q * ABL.original x.a q x.lo x.hi| ≤
      (H : ℝ) ^ (0.999 : ℝ) * (C * (Real.log H)^2) := by
    calc
      _ ≤ (H : ℝ) ^ (0.499 : ℝ) * (C * Real.sqrt H * (Real.log H)^2) := by
        refine weighted h (by positivity) htc ?_
        intro q hq
        obtain ⟨hp, hqh, hc⟩ := mod_info h (mem_filter.mp hq).1
        exact hb (by omega) h.live.le (by omega) hp hqh hc
      _ = _ := by
        rw [Real.sqrt_eq_rpow, show (0.999 : ℝ) = 0.499 + 1 / 2 by norm_num,
          Real.rpow_add (by positivity : (0 : ℝ) < H)]
        ring
  unfold amount probe action
  rw [← sum_filter_add_sum_filter_not (s := S) (p := fun q => q ≤ threshold H), hm, add_sub_assoc,
    ← sum_sub_distrib]
  simp only [← mul_sub]
  refine (abs_add_le _ _).trans (add_le_add hlo (weighted h (by positivity) hmc ?_))
  intro q hq
  obtain ⟨hp, hqh, _⟩ := mod_info h (hms hq)
  exact clean_error h hp hqh

private lemma power_save (p : ℕ) {e C : ℝ} (he : e < 1) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
      (H : ℝ)^e * (C * Real.log H^2) ≤ save H p := by
  have ht : Tendsto (fun k : ℕ => ((2^k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  filter_upwards [ht.eventually (abl_eventually_logPower_mul_le_rpow (2+p) hC (sub_pos.mpr he)),
    eventually_ge_atTop 1] with k hk hkp
  let H := (2^k : ℕ)
  have hp : 1 < (H : ℝ) := by
    exact_mod_cast (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : k ≠ 0))
  have hl := Real.log_pos hp
  change (H : ℝ)^e * (C * Real.log H^2) ≤ (H : ℝ) / Real.log H^p
  rw [le_div_iff₀ (by positivity), mul_assoc, mul_assoc C, ← pow_add]
  refine (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (H : ℝ)^e)).trans_eq ?_
  change (H : ℝ)^e * (H : ℝ)^(1-e) = H
  rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]

theorem local_bound (h : ShellBound ε) (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
      ∀ x : Shell, Site ε H x →
        |amount x.D x.a x.lam x.lo x.hi| ≤ 3 * save H p := by
  obtain ⟨C, hC, hb⟩ := comparison
  filter_upwards [h p, power_save p (by norm_num : (0.999:ℝ) < 1) hC,
    power_save p (by norm_num : (0.598:ℝ) < 1) (by norm_num : (0:ℝ) < 4)]
    with k hk hlo hhi
  intro H x hx
  let V := probe H x (clean x.W vonMangoldt)
  calc
    _ = |amount x.D x.a x.lam x.lo x.hi - V + V| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans
      ((add_le_add ((hb hx).trans (add_le_add hlo hhi)) (hk x hx)).trans_eq (by ring))

end MR.Completion
end
