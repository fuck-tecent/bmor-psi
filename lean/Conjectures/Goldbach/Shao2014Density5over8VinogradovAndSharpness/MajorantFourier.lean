import Mathlib
import Conjectures.Goldbach.Helfgott2013MinorArcPrimeExponentialSum
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.Transference
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.Sharpness
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.FourierHelpers

namespace Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness

open Finset Filter
open scoped BigOperators Topology

noncomputable section

set_option maxHeartbeats 1600000 in
private lemma major_arc_bound {W b w M Q' Q₀ q : ℕ} [NeZero M]
    {ε C_grh : ℝ} {a : ℤ} {r : G M}
    (hε : 0 < ε) (hCgrh_pos : 0 < C_grh)
    (hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |psiAP q a X - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (hw_pos : 0 < w) (hw_inv : (1 : ℝ) / (w : ℝ) ≤ ε / 2)
    (htot_ge_w : ∀ q' : ℕ, 2 ≤ q' → Nat.Coprime q' W → w ≤ Nat.totient q')
    (hW_pos : 1 ≤ W) (hb1 : 1 ≤ b) (hbW : b < W) (hcop_b : Nat.Coprime b W)
    (hM100 : 100 ≤ M) (hr0 : r ≠ 0)
    (hQ'_pos : 1 ≤ Q') (hQ'_ge_half : (((W * M : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) / 2 ≤ (Q' : ℝ))
    (hQ0_le : (Q₀ : ℝ) ≤ (Real.log ((W * M : ℕ) : ℝ)) ^ 12)
    (hlogX2 : 2 ≤ Real.log ((W * M : ℕ) : ℝ))
    (hlogX_small : 2 * (W : ℝ) * (Real.log ((W * M : ℕ) : ℝ)) ^ 12 ≤ ((W * M : ℕ) : ℝ))
    (hlog15 : (Real.log ((W * M : ℕ) : ℝ)) ^ 15 / (((W * M : ℕ) : ℝ) ^ ((1 : ℝ) / 8)) <
      min 1 (ε / (100 * (C_grh + 1) * ((W : ℝ) ^ 2 + 1) * (Real.pi + 1))))
    (hlog27 : (Real.log ((W * M : ℕ) : ℝ)) ^ 27 / (((W * M : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) <
      ε / (100 * ((W : ℝ) ^ 2 + 1)))
    (hq1 : 1 ≤ q) (hqQ0 : q ≤ Q₀) (hcop_a : Nat.Coprime (Int.natAbs a) q)
    (hbeta_le : |-(r.val : ℝ) / (M : ℝ) - (a : ℝ) / (q : ℝ)| ≤ (W : ℝ) / ((q : ℝ) * (Q' : ℝ))) :
    ‖F (wtrickedLambda W b M) r‖ ≤ ε := by
  classical
  let X : ℕ := W * M
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  have htotW_pos : (0 : ℝ) < (Nat.totient W : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htotW_le_W : (Nat.totient W : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by dsimp [X]; nlinarith)
  have hX1 : 1 ≤ X := by dsimp [X]; nlinarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  let β : ℝ := -(r.val : ℝ) / (M : ℝ) - (a : ℝ) / (q : ℝ)
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hQ'R_pos : (0 : ℝ) < (Q' : ℝ) := by exact_mod_cast hQ'_pos
  have hF_rew : F (wtrickedLambda W b M) r =
      ((((Nat.totient W : ℝ) / (W : ℝ)) / (M : ℝ) : ℝ) : ℂ) *
        ∑ x ∈ Finset.range M,
          ((ArithmeticFunction.vonMangoldt (W * x + b) : ℝ) : ℂ) *
            eExp (-(r.val : ℝ) / (M : ℝ) * (x : ℝ)) := by
    unfold F C wtrickedLambda
    have hsum : (∑ x : G M, ((((Nat.totient W : ℝ) / (W : ℝ)) *
          ArithmeticFunction.vonMangoldt (W * x.val + b) : ℝ) : ℂ) * ch r x) =
        ((((Nat.totient W : ℝ) / (W : ℝ)) : ℝ) : ℂ) *
          ∑ x ∈ Finset.range M,
            ((ArithmeticFunction.vonMangoldt (W * x + b) : ℝ) : ℂ) *
              eExp (-(r.val : ℝ) / (M : ℝ) * (x : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_range.mpr x.val_lt)
        (fun x _ y _ h => ZMod.val_injective M h)
        (fun x hx => ⟨(x : G M), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)⟩)
        (fun x _ => ?_)
      rw [ch_eq_eExp, Complex.ofReal_mul]; ring
    rw [hsum]; push_cast; ring
  have hsplit_q : ∑ x ∈ Finset.range M,
        ((ArithmeticFunction.vonMangoldt (W * x + b) : ℝ) : ℂ) *
          eExp (-(r.val : ℝ) / (M : ℝ) * (x : ℝ)) =
      ∑ c ∈ Finset.range q, eExp ((a : ℝ) * (c : ℝ) / (q : ℝ)) *
        ∑ x ∈ (Finset.range M).filter (fun x => x % q = c),
          ((ArithmeticFunction.vonMangoldt (W * x + b) : ℝ) : ℂ) * eExp (β * (x : ℝ)) := by
    have hpart : ∑ x ∈ Finset.range M,
          ((ArithmeticFunction.vonMangoldt (W * x + b) : ℝ) : ℂ) *
            eExp (-(r.val : ℝ) / (M : ℝ) * (x : ℝ)) =
        ∑ c ∈ Finset.range q, ∑ x ∈ (Finset.range M).filter (fun x => x % q = c),
          ((ArithmeticFunction.vonMangoldt (W * x + b) : ℝ) : ℂ) *
            eExp (-(r.val : ℝ) / (M : ℝ) * (x : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x hq1))]
    rw [hpart]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxmod : x % q = c := (Finset.mem_filter.mp hx).2
    have hx_eq : (x : ℝ) = (q : ℝ) * ((x / q : ℕ) : ℝ) + (c : ℝ) := by
      have : q * (x / q) + c = x := by rw [← hxmod]; exact Nat.div_add_mod x q
      exact_mod_cast this.symm
    have hexp : eExp (-(r.val : ℝ) / (M : ℝ) * (x : ℝ)) =
        eExp ((a : ℝ) * (c : ℝ) / (q : ℝ)) * eExp (β * (x : ℝ)) := by
      rw [← eExp_add]
      have h1 : -(r.val : ℝ) / (M : ℝ) * (x : ℝ) =
          ((a : ℝ) * (c : ℝ) / (q : ℝ) + β * (x : ℝ)) + ((a * ((x / q : ℕ) : ℤ) : ℤ) : ℝ) := by
        have h2 : (a : ℝ) / (q : ℝ) * (x : ℝ) =
            (a : ℝ) * (c : ℝ) / (q : ℝ) + (a : ℝ) * ((x / q : ℕ) : ℝ) := by
          rw [hx_eq]; field_simp [hqR_pos.ne']; ring
        have h3 : β * (x : ℝ) = -(r.val : ℝ) / (M : ℝ) * (x : ℝ) - (a : ℝ) / (q : ℝ) * (x : ℝ) := by
          dsimp only [β]; ring
        rw [Int.cast_mul, Int.cast_natCast]
        linarith
      rw [h1, eExp_add, eExp_int, mul_one]
    rw [hexp]; ring
  let C_cop := (Finset.range q).filter (fun c => Nat.Coprime (W * c + b) (W * q))
  let C_nc := (Finset.range q).filter (fun c => ¬ Nat.Coprime (W * c + b) (W * q))
  let main_term : ℂ := ((((Nat.totient W : ℝ) / (W : ℝ)) / (M : ℝ) : ℝ) : ℂ) *
    (((W : ℝ) / (Nat.totient (W * q) : ℝ) : ℝ) : ℂ) *
    (∑ c ∈ C_cop, eExp ((a : ℝ) * (c : ℝ) / (q : ℝ))) *
    (∑ x ∈ Finset.range M, eExp (β * (x : ℝ)))
  have hmain_le : ‖main_term‖ ≤ ε / 2 := by
    by_cases hq_eq1 : q = 1
    · subst hq_eq1
      have hsum_zero : ∑ x ∈ Finset.range M, eExp (β * (x : ℝ)) = 0 := by
        have h1 : ∑ x ∈ Finset.range M, eExp (β * (x : ℝ)) = ∑ x : G M, ch r x := by
          refine Finset.sum_bij (fun x _ => (x : G M)) (fun _ _ => Finset.mem_univ _)
            (fun x hx y hy h => by
              have hval := congrArg ZMod.val h
              rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hx),
                ZMod.val_natCast_of_lt (Finset.mem_range.mp hy)] at hval)
            (fun x _ => ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩)
            (fun x hx => ?_)
          rw [ch_eq_eExp, ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)]
          have harg : β * (x : ℝ) = -(r.val : ℝ) / (M : ℝ) * (x : ℝ) + ((-(a * (x : ℤ)) : ℤ) : ℝ) := by
            dsimp only [β]; push_cast; ring
          rw [harg, eExp_add, eExp_int, mul_one]
        rw [h1]
        have hf := Fone (N := M) r
        rw [if_neg hr0] at hf
        unfold F C at hf
        simp only [Complex.ofReal_one, one_mul] at hf
        exact (div_eq_zero_iff.mp hf).resolve_right (Nat.cast_ne_zero.mpr (NeZero.ne M))
      simp [main_term, hsum_zero]
      linarith
    · have hq2 : 2 ≤ q := by omega
      have hram := wtricked_ramanujan_bound hW_pos hcop_b hq2 hcop_a
      by_cases hcop_qW : Nat.Coprime q W
      · have hR1 : ‖∑ c ∈ C_cop, eExp ((a : ℝ) * (c : ℝ) / (q : ℝ))‖ ≤ 1 := hram.2 hcop_qW
        have htot_mul : Nat.totient (W * q) = Nat.totient W * Nat.totient q :=
          Nat.totient_mul hcop_qW.symm
        have htotq_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (by omega)
        have hcoeff : (((Nat.totient W : ℝ) / (W : ℝ)) / (M : ℝ)) *
            ((W : ℝ) / (Nat.totient (W * q) : ℝ)) = 1 / ((Nat.totient q : ℝ) * (M : ℝ)) := by
          rw [htot_mul]; push_cast; field_simp [hW_posR.ne', htotW_pos.ne', htotq_pos.ne', hMpos.ne']
        have hbeta_sum : ‖∑ x ∈ Finset.range M, eExp (β * (x : ℝ))‖ ≤ (M : ℝ) := by
          calc ‖∑ x ∈ Finset.range M, eExp (β * (x : ℝ))‖
              ≤ ∑ x ∈ Finset.range M, ‖eExp (β * (x : ℝ))‖ := norm_sum_le _ _
            _ = (M : ℝ) := by simp [eExp_norm]
        have hnorm_main : ‖main_term‖ ≤ 1 / (Nat.totient q : ℝ) := by
          dsimp only [main_term]
          rw [← Complex.ofReal_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hcoeff,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / ((Nat.totient q : ℝ) * (M : ℝ)))]
          calc (1 / ((Nat.totient q : ℝ) * (M : ℝ))) *
                ‖∑ c ∈ C_cop, eExp ((a : ℝ) * (c : ℝ) / (q : ℝ))‖ *
                ‖∑ x ∈ Finset.range M, eExp (β * (x : ℝ))‖
              ≤ (1 / ((Nat.totient q : ℝ) * (M : ℝ))) * 1 * (M : ℝ) := by gcongr
            _ = 1 / (Nat.totient q : ℝ) := by field_simp [htotq_pos.ne', hMpos.ne']
        have hge_w : (w : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast htot_ge_w q hq2 hcop_qW
        have h1w : 1 / (Nat.totient q : ℝ) ≤ 1 / (w : ℝ) :=
          one_div_le_one_div_of_le (by exact_mod_cast hw_pos) hge_w
        exact hnorm_main.trans (h1w.trans hw_inv)
      · have hR0 : ∑ c ∈ C_cop, eExp ((a : ℝ) * (c : ℝ) / (q : ℝ)) = 0 := hram.1 hcop_qW
        simp [main_term, hR0]
        linarith
  let B_grh : ℝ := C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * ((W * q : ℕ) : ℝ) * (X : ℝ))) ^ 2 + (W : ℝ)
  have hBgrh_nn : 0 ≤ B_grh := by positivity
  have hcop_err : ∀ c ∈ C_cop,
      ‖(∑ x ∈ (Finset.range M).filter (fun x => x % q = c),
          ((ArithmeticFunction.vonMangoldt (W * x + b) : ℝ) : ℂ) * eExp (β * (x : ℝ))) -
        (((W : ℝ) / (Nat.totient (W * q) : ℝ) : ℝ) : ℂ) *
          ∑ x ∈ Finset.range M, eExp (β * (x : ℝ))‖ ≤
      (1 + 2 * Real.pi * |β| * (M : ℝ)) * B_grh := by
    intro c hc
    have hc_lt : c < q := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
    have hc_cop : Nat.Coprime (W * c + b) (W * q) := (Finset.mem_filter.mp hc).2
    let f_c : ℕ → ℝ := fun x =>
      (if x % q = c then ArithmeticFunction.vonMangoldt (W * x + b) else 0) -
        (W : ℝ) / (Nat.totient (W * q) : ℝ)
    have hrew_diff : (∑ x ∈ (Finset.range M).filter (fun x => x % q = c),
          ((ArithmeticFunction.vonMangoldt (W * x + b) : ℝ) : ℂ) * eExp (β * (x : ℝ))) -
        (((W : ℝ) / (Nat.totient (W * q) : ℝ) : ℝ) : ℂ) *
          ∑ x ∈ Finset.range M, eExp (β * (x : ℝ)) =
        ∑ x ∈ Finset.range M, (f_c x : ℂ) * eExp (β * (x : ℝ)) := by
      rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [f_c]
      split_ifs <;> push_cast <;> ring
    rw [hrew_diff]
    refine abel_sum_bound M f_c β B_grh hBgrh_nn fun t ht => ?_
    have hsum_fc : ∑ x ∈ Finset.range (t + 1), f_c x =
        psiAP (W * q) (W * c + b) (W * t + b) -
          ((t + 1 : ℕ) : ℝ) * ((W : ℝ) / (Nat.totient (W * q) : ℝ)) := by
      dsimp only [f_c]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_filter]
      congr 1
      unfold psiAP
      let img := ((Finset.range (t + 1)).filter (fun x => x % q = c)).image (fun x => W * x + b)
      have hinj : Set.InjOn (fun x => W * x + b)
          (((Finset.range (t + 1)).filter (fun x => x % q = c) : Finset ℕ) : Set ℕ) := by
        intro x _ y _ hxy
        dsimp only at hxy
        exact Nat.eq_of_mul_eq_mul_left hW_pos (by omega)
      have hset : img = (Finset.range (W * t + b + 1)).filter
          (fun k => k % (W * q) = (W * c + b) % (W * q)) := by
        ext k
        simp only [img, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨x, ⟨hxt, hxq⟩, rfl⟩
          have hle : W * x + b ≤ W * t + b := Nat.add_le_add_right (Nat.mul_le_mul_left W (by omega)) b
          have hmod : (W * x + b) % (W * q) = (W * c + b) % (W * q) := by
            have h1 : (W * x) % (W * q) = (W * c) % (W * q) := by
              rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hxq, Nat.mod_eq_of_lt hc_lt]
            calc (W * x + b) % (W * q)
                = ((W * x) % (W * q) + b % (W * q)) % (W * q) := Nat.add_mod _ _ _
              _ = ((W * c) % (W * q) + b % (W * q)) % (W * q) := by rw [h1]
              _ = (W * c + b) % (W * q) := (Nat.add_mod _ _ _).symm
          exact ⟨by omega, hmod⟩
        · rintro ⟨hk_le, hkmod⟩
          have hW_dvd : W ∣ W * q := dvd_mul_right W q
          have hkW : k % W = b := by
            have h1 := congrArg (fun n => n % W) hkmod
            rw [Nat.mod_mod_of_dvd _ hW_dvd, Nat.mod_mod_of_dvd _ hW_dvd,
              Nat.mul_add_mod, Nat.mod_eq_of_lt hbW] at h1
            exact h1
          let x := k / W
          have hx_eq : W * x + b = k := by
            dsimp only [x]; rw [← hkW]; exact Nat.div_add_mod k W
          have hxt : x < t + 1 := by
            have : W * x ≤ W * t := by omega
            have := Nat.le_of_mul_le_mul_left this hW_pos
            omega
          have hxq : x % q = c := by
            have h1 : (W * x + b) % (W * q) = (W * c + b) % (W * q) := by rw [hx_eq]; exact hkmod
            have : NeZero (W * q) := ⟨(Nat.mul_pos hW_pos hq1).ne'⟩
            have h2 : ((W * x : ℕ) : ZMod (W * q)) = ((W * c : ℕ) : ZMod (W * q)) := by
              have h3 : ((W * x + b : ℕ) : ZMod (W * q)) = ((W * c + b : ℕ) : ZMod (W * q)) :=
                (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h1
              push_cast at h3 ⊢
              exact add_right_cancel h3
            have h4 : (W * x) % (W * q) = (W * c) % (W * q) :=
              (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
            rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt hc_lt] at h4
            exact Nat.eq_of_mul_eq_mul_left hW_pos h4
          exact ⟨x, ⟨hxt, hxq⟩, hx_eq⟩
      rw [← hset, Finset.sum_image hinj]
    rw [hsum_fc]
    have htotWq_pos : (0 : ℝ) < (Nat.totient (W * q) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hW_pos hq1)
    have htotWq_ge1 : (1 : ℝ) ≤ (Nat.totient (W * q) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hW_pos hq1)
    have hWt_le : W * t + b ≤ X := by
      have h1 : W * t + b < W * (t + 1) := by rw [mul_add, mul_one]; omega
      have h2 : W * (t + 1) ≤ X := Nat.mul_le_mul_left W (by omega)
      omega
    by_cases h2 : 2 ≤ W * t + b
    · have herr := hgrh (W * q) (W * c + b) (W * t + b) (Nat.mul_pos hW_pos hq1) hc_cop h2
      have hshift : |((W * t + b : ℕ) : ℝ) / (Nat.totient (W * q) : ℝ) -
          ((t + 1 : ℕ) : ℝ) * ((W : ℝ) / (Nat.totient (W * q) : ℝ))| ≤ (W : ℝ) := by
        have heq : ((W * t + b : ℕ) : ℝ) / (Nat.totient (W * q) : ℝ) -
            ((t + 1 : ℕ) : ℝ) * ((W : ℝ) / (Nat.totient (W * q) : ℝ)) =
            -(((W - b : ℕ) : ℝ) / (Nat.totient (W * q) : ℝ)) := by
          rw [Nat.cast_sub hbW.le]; push_cast; field_simp [htotWq_pos.ne']; ring
        rw [heq, abs_neg, abs_of_nonneg (by positivity)]
        calc ((W - b : ℕ) : ℝ) / (Nat.totient (W * q) : ℝ)
            ≤ ((W - b : ℕ) : ℝ) / 1 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) one_pos htotWq_ge1
          _ ≤ (W : ℝ) := by rw [div_one]; exact_mod_cast Nat.sub_le W b
      have hgrh_mono : C_grh * Real.sqrt ((W * t + b : ℕ) : ℝ) *
          (Real.log (2 * ((W * q : ℕ) : ℝ) * ((W * t + b : ℕ) : ℝ))) ^ 2 ≤
          C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * ((W * q : ℕ) : ℝ) * (X : ℝ))) ^ 2 := by
        have h1 : Real.sqrt ((W * t + b : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hWt_le)
        have harg_pos : (0 : ℝ) < 2 * ((W * q : ℕ) : ℝ) * ((W * t + b : ℕ) : ℝ) := by
          have : 0 < W * t + b := by omega
          positivity
        have harg_ge1 : (1 : ℝ) ≤ 2 * ((W * q : ℕ) : ℝ) * ((W * t + b : ℕ) : ℝ) := by
          have hWq1 : (1 : ℝ) ≤ ((W * q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hW_pos hq1
          have hWt1 : (1 : ℝ) ≤ ((W * t + b : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ W * t + b by omega)
          nlinarith
        have hlog_le : Real.log (2 * ((W * q : ℕ) : ℝ) * ((W * t + b : ℕ) : ℝ)) ≤
            Real.log (2 * ((W * q : ℕ) : ℝ) * (X : ℝ)) :=
          Real.log_le_log harg_pos (by gcongr)
        have hlog_sq : (Real.log (2 * ((W * q : ℕ) : ℝ) * ((W * t + b : ℕ) : ℝ))) ^ 2 ≤
            (Real.log (2 * ((W * q : ℕ) : ℝ) * (X : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg harg_ge1) hlog_le 2
        gcongr
      calc |psiAP (W * q) (W * c + b) (W * t + b) -
            ((t + 1 : ℕ) : ℝ) * ((W : ℝ) / (Nat.totient (W * q) : ℝ))|
          = |(psiAP (W * q) (W * c + b) (W * t + b) -
              ((W * t + b : ℕ) : ℝ) / (Nat.totient (W * q) : ℝ)) +
             (((W * t + b : ℕ) : ℝ) / (Nat.totient (W * q) : ℝ) -
              ((t + 1 : ℕ) : ℝ) * ((W : ℝ) / (Nat.totient (W * q) : ℝ)))| := by ring_nf
        _ ≤ |psiAP (W * q) (W * c + b) (W * t + b) -
              ((W * t + b : ℕ) : ℝ) / (Nat.totient (W * q) : ℝ)| +
            |((W * t + b : ℕ) : ℝ) / (Nat.totient (W * q) : ℝ) -
              ((t + 1 : ℕ) : ℝ) * ((W : ℝ) / (Nat.totient (W * q) : ℝ))| := abs_add_le _ _
        _ ≤ B_grh := by dsimp only [B_grh]; linarith
    · have ht0 : t = 0 := by nlinarith
      subst ht0
      have hpsi0 : psiAP (W * q) (W * c + b) (W * 0 + b) = 0 := by
        unfold psiAP
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_lt : k < 2 := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          omega
        interval_cases k
        · exact ArithmeticFunction.map_zero
        · exact ArithmeticFunction.vonMangoldt_apply_one
      rw [hpsi0, zero_sub, abs_neg, Nat.cast_one, one_mul, abs_of_pos (div_pos hW_posR htotWq_pos)]
      have h1 : (W : ℝ) / (Nat.totient (W * q) : ℝ) ≤ (W : ℝ) := by
        calc (W : ℝ) / (Nat.totient (W * q) : ℝ) ≤ (W : ℝ) / 1 :=
              div_le_div_of_nonneg_left hW_posR.le one_pos htotWq_ge1
          _ = (W : ℝ) := div_one _
      dsimp only [B_grh]
      linarith [show 0 ≤ C_grh * Real.sqrt (X : ℝ) *
        (Real.log (2 * ((W * q : ℕ) : ℝ) * (X : ℝ))) ^ 2 by positivity]
  have hdiff_eq : F (wtrickedLambda W b M) r - main_term =
      ((((Nat.totient W : ℝ) / (W : ℝ)) / (M : ℝ) : ℝ) : ℂ) *
        ((∑ c ∈ C_cop, eExp ((a : ℝ) * (c : ℝ) / (q : ℝ)) *
            ((∑ x ∈ (Finset.range M).filter (fun x => x % q = c),
                ((ArithmeticFunction.vonMangoldt (W * x + b) : ℝ) : ℂ) * eExp (β * (x : ℝ))) -
              (((W : ℝ) / (Nat.totient (W * q) : ℝ) : ℝ) : ℂ) *
                ∑ x ∈ Finset.range M, eExp (β * (x : ℝ)))) +
         (∑ c ∈ C_nc, eExp ((a : ℝ) * (c : ℝ) / (q : ℝ)) *
            ∑ x ∈ (Finset.range M).filter (fun x => x % q = c),
              ((ArithmeticFunction.vonMangoldt (W * x + b) : ℝ) : ℂ) * eExp (β * (x : ℝ)))) := by
    rw [hF_rew, hsplit_q]
    have hdisj : Disjoint C_cop C_nc := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : C_cop ∪ C_nc = Finset.range q := by
      ext c; simp only [C_cop, C_nc, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hunion, Finset.sum_union hdisj]
    dsimp only [main_term]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hfac : ∑ c ∈ C_cop, eExp ((a : ℝ) * (c : ℝ) / (q : ℝ)) *
          ((((W : ℝ) / (Nat.totient (W * q) : ℝ) : ℝ) : ℂ) *
            ∑ x ∈ Finset.range M, eExp (β * (x : ℝ))) =
        (((W : ℝ) / (Nat.totient (W * q) : ℝ) : ℝ) : ℂ) *
          (∑ c ∈ C_cop, eExp ((a : ℝ) * (c : ℝ) / (q : ℝ))) *
          (∑ x ∈ Finset.range M, eExp (β * (x : ℝ))) := by
      rw [← Finset.sum_mul]
      ring
    rw [hfac]
    ring
  have herr_norm : ‖F (wtrickedLambda W b M) r - main_term‖ ≤
      (1 / (M : ℝ)) *
        ((q : ℝ) * ((1 + 2 * Real.pi * |β| * (M : ℝ)) * B_grh) +
         (q : ℝ) * (((W * q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ))) := by
    rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (div_pos htotW_pos hW_posR) hMpos)]
    have hratio1 : ((Nat.totient W : ℝ) / (W : ℝ)) / (M : ℝ) ≤ 1 / (M : ℝ) :=
      div_le_div_of_nonneg_right ((div_le_one hW_posR).mpr htotW_le_W) hMpos.le
    have h1 : ‖∑ c ∈ C_cop, eExp ((a : ℝ) * (c : ℝ) / (q : ℝ)) *
          ((∑ x ∈ (Finset.range M).filter (fun x => x % q = c),
              ((ArithmeticFunction.vonMangoldt (W * x + b) : ℝ) : ℂ) * eExp (β * (x : ℝ))) -
            (((W : ℝ) / (Nat.totient (W * q) : ℝ) : ℝ) : ℂ) *
              ∑ x ∈ Finset.range M, eExp (β * (x : ℝ)))‖ ≤
        (q : ℝ) * ((1 + 2 * Real.pi * |β| * (M : ℝ)) * B_grh) := by
      calc _ ≤ ∑ c ∈ C_cop, ‖eExp ((a : ℝ) * (c : ℝ) / (q : ℝ)) *
                ((∑ x ∈ (Finset.range M).filter (fun x => x % q = c),
                    ((ArithmeticFunction.vonMangoldt (W * x + b) : ℝ) : ℂ) * eExp (β * (x : ℝ))) -
                  (((W : ℝ) / (Nat.totient (W * q) : ℝ) : ℝ) : ℂ) *
                    ∑ x ∈ Finset.range M, eExp (β * (x : ℝ)))‖ := norm_sum_le _ _
        _ ≤ ∑ _c ∈ C_cop, ((1 + 2 * Real.pi * |β| * (M : ℝ)) * B_grh) := by
            refine Finset.sum_le_sum fun c hc => ?_
            rw [norm_mul, eExp_norm, one_mul]
            exact hcop_err c hc
        _ = (C_cop.card : ℝ) * ((1 + 2 * Real.pi * |β| * (M : ℝ)) * B_grh) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (q : ℝ) * ((1 + 2 * Real.pi * |β| * (M : ℝ)) * B_grh) := by
            have hcard : (C_cop.card : ℝ) ≤ (q : ℝ) := by
              exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have h2 : ‖∑ c ∈ C_nc, eExp ((a : ℝ) * (c : ℝ) / (q : ℝ)) *
          ∑ x ∈ (Finset.range M).filter (fun x => x % q = c),
            ((ArithmeticFunction.vonMangoldt (W * x + b) : ℝ) : ℂ) * eExp (β * (x : ℝ))‖ ≤
        (q : ℝ) * (((W * q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ)) := by
      calc _ ≤ ∑ c ∈ C_nc, ‖eExp ((a : ℝ) * (c : ℝ) / (q : ℝ)) *
                ∑ x ∈ (Finset.range M).filter (fun x => x % q = c),
                  ((ArithmeticFunction.vonMangoldt (W * x + b) : ℝ) : ℂ) * eExp (β * (x : ℝ))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _c ∈ C_nc, (((W * q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ)) := by
            refine Finset.sum_le_sum fun c hc => ?_
            rw [norm_mul, eExp_norm, one_mul]
            have hc_lt : c < q := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
            have hc_nc : ¬ Nat.Coprime (W * c + b) (W * q) := (Finset.mem_filter.mp hc).2
            calc ‖∑ x ∈ (Finset.range M).filter (fun x => x % q = c),
                    ((ArithmeticFunction.vonMangoldt (W * x + b) : ℝ) : ℂ) * eExp (β * (x : ℝ))‖
                ≤ ∑ x ∈ (Finset.range M).filter (fun x => x % q = c),
                    ‖((ArithmeticFunction.vonMangoldt (W * x + b) : ℝ) : ℂ) * eExp (β * (x : ℝ))‖ :=
                  norm_sum_le _ _
              _ = ∑ x ∈ (Finset.range M).filter (fun x => x % q = c % q),
                    ArithmeticFunction.vonMangoldt (W * x + b) := by
                  rw [Nat.mod_eq_of_lt hc_lt]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [norm_mul, eExp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
                    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              _ ≤ ((W * q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) :=
                  noncoprime_vonMangoldt_sum_le hW_pos hq1 hbW (by omega) hc_nc
        _ = (C_nc.card : ℝ) * (((W * q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (q : ℝ) * (((W * q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ)) := by
            have hcard : (C_nc.card : ℝ) ≤ (q : ℝ) := by
              exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hadd := (norm_add_le _ _).trans (add_le_add h1 h2)
    exact mul_le_mul hratio1 hadd (norm_nonneg _) (by positivity)
  have hq_le_log : (q : ℝ) ≤ (Real.log (X : ℝ)) ^ 12 :=
    (by exact_mod_cast hqQ0 : (q : ℝ) ≤ (Q₀ : ℝ)).trans hQ0_le
  have hlog_arg_le : Real.log (2 * ((W * q : ℕ) : ℝ) * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
    have h1 : 2 * ((W * q : ℕ) : ℝ) ≤ (X : ℝ) := by
      push_cast
      calc 2 * ((W : ℝ) * (q : ℝ)) = 2 * (W : ℝ) * (q : ℝ) := by ring
        _ ≤ 2 * (W : ℝ) * (Real.log (X : ℝ)) ^ 12 := by gcongr
        _ ≤ (X : ℝ) := hlogX_small
    have h2 : 2 * ((W * q : ℕ) : ℝ) * (X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
    calc Real.log (2 * ((W * q : ℕ) : ℝ) * (X : ℝ))
        ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log (by positivity) h2
      _ = 2 * Real.log (X : ℝ) := by rw [Real.log_pow]; norm_num
  have hBgrh_le : B_grh ≤ 5 * (C_grh + 1) * (W : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hsq_le : (Real.log (2 * ((W * q : ℕ) : ℝ) * (X : ℝ))) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
      have hnn : 0 ≤ Real.log (2 * ((W * q : ℕ) : ℝ) * (X : ℝ)) := by
        refine Real.log_nonneg ?_
        have : (1 : ℝ) ≤ ((W * q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hW_pos hq1
        have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
        nlinarith
      have h := pow_le_pow_left₀ hnn hlog_arg_le 2
      linarith [show (2 * Real.log (X : ℝ)) ^ 2 = 4 * (Real.log (X : ℝ)) ^ 2 by ring]
    have hW_le : (W : ℝ) ≤ (W : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt one_pos.le hXpos.le]; norm_num; exact_mod_cast hX1
      have hlg1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
      calc (W : ℝ) = (W : ℝ) * 1 * 1 := by ring
        _ ≤ (W : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by gcongr
    have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_pos
    dsimp only [B_grh]
    have h1 : C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * ((W * q : ℕ) : ℝ) * (X : ℝ))) ^ 2 ≤
        4 * C_grh * (W : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ C_grh * Real.sqrt (X : ℝ) by positivity)
      nlinarith [show 0 ≤ C_grh * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 by positivity]
    nlinarith
  have hfactor_le : (q : ℝ) * (1 + 2 * Real.pi * |β| * (M : ℝ)) ≤
      (Real.log (X : ℝ)) ^ 12 + 4 * Real.pi * (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have hqbeta : (q : ℝ) * |β| ≤ (W : ℝ) / (Q' : ℝ) := by
      have := mul_le_mul_of_nonneg_left hbeta_le hqR_pos.le
      rwa [show (q : ℝ) * ((W : ℝ) / ((q : ℝ) * (Q' : ℝ))) = (W : ℝ) / (Q' : ℝ) by
        field_simp [hqR_pos.ne', hQ'R_pos.ne']] at this
    have hWM : (W : ℝ) * (M : ℝ) = (X : ℝ) := by dsimp [X]; push_cast; ring
    have hqbetaM : (q : ℝ) * |β| * (M : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (q : ℝ) * |β| * (M : ℝ)
          ≤ ((W : ℝ) / (Q' : ℝ)) * (M : ℝ) := mul_le_mul_of_nonneg_right hqbeta hMpos.le
        _ = (X : ℝ) / (Q' : ℝ) := by rw [← hWM]; ring
        _ ≤ (X : ℝ) / ((X : ℝ) ^ ((3 : ℝ) / 4) / 2) :=
            div_le_div_of_nonneg_left hXpos.le (by positivity) hQ'_ge_half
        _ = 2 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
            have hX34_pos : 0 < (X : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hXpos _
            rw [div_div_eq_mul_div, div_eq_iff hX34_pos.ne']
            have hmul : (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) = (X : ℝ) := by
              rw [← Real.rpow_add hXpos]; norm_num
            linarith [show 2 * (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) =
              2 * ((X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) by ring]
    calc (q : ℝ) * (1 + 2 * Real.pi * |β| * (M : ℝ))
        = (q : ℝ) + 2 * Real.pi * ((q : ℝ) * |β| * (M : ℝ)) := by ring
      _ ≤ (Real.log (X : ℝ)) ^ 12 + 2 * Real.pi * (2 * (X : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr
      _ = (Real.log (X : ℝ)) ^ 12 + 4 * Real.pi * (X : ℝ) ^ ((1 : ℝ) / 4) := by ring
  have hpiece1 : (1 / (M : ℝ)) * ((q : ℝ) * ((1 + 2 * Real.pi * |β| * (M : ℝ)) * B_grh)) ≤ ε / 4 := by
    have hlog15_lt1 : (Real.log (X : ℝ)) ^ 15 / (X : ℝ) ^ ((1 : ℝ) / 8) < 1 :=
      lt_of_lt_of_le hlog15 (min_le_left _ _)
    have hlog12_le : (Real.log (X : ℝ)) ^ 12 ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have h12_15 : (Real.log (X : ℝ)) ^ 12 ≤ (Real.log (X : ℝ)) ^ 15 :=
        pow_le_pow_right₀ (by linarith) (by decide : 12 ≤ 15)
      have h15_18 : (Real.log (X : ℝ)) ^ 15 ≤ (X : ℝ) ^ ((1 : ℝ) / 8) :=
        ((div_lt_one (Real.rpow_pos_of_pos hXpos _)).mp hlog15_lt1).le
      have h18_14 : (X : ℝ) ^ ((1 : ℝ) / 8) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by norm_num)
      linarith
    have hfac2 : (q : ℝ) * (1 + 2 * Real.pi * |β| * (M : ℝ)) ≤
        5 * (Real.pi + 1) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have hX14_nn : 0 ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      nlinarith [Real.pi_pos]
    have hX_split : (X : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (X : ℝ) / (X : ℝ) =
        1 / (X : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]
      have hX14_pos : 0 < (X : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hXpos _
      rw [div_eq_div_iff hXpos.ne' hX14_pos.ne', one_mul, ← Real.rpow_add hXpos]
      norm_num
    have h1_over_M : 1 / (M : ℝ) = (W : ℝ) / (X : ℝ) := by
      have hXR : (X : ℝ) = (W : ℝ) * (M : ℝ) := by dsimp [X]; push_cast; ring
      rw [hXR]; field_simp [hW_posR.ne', hMpos.ne']
    have hlog15_eps : (Real.log (X : ℝ)) ^ 15 / (X : ℝ) ^ ((1 : ℝ) / 8) ≤
        ε / (100 * (C_grh + 1) * ((W : ℝ) ^ 2 + 1) * (Real.pi + 1)) :=
      (lt_of_lt_of_le hlog15 (min_le_right _ _)).le
    have hlog2_15 : (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ ((1 : ℝ) / 4) ≤
        (Real.log (X : ℝ)) ^ 15 / (X : ℝ) ^ ((1 : ℝ) / 8) := by
      have hnum : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 15 :=
        pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 15)
      have hden : (X : ℝ) ^ ((1 : ℝ) / 8) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by norm_num)
      exact div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hXpos _) hden
    calc (1 / (M : ℝ)) * ((q : ℝ) * ((1 + 2 * Real.pi * |β| * (M : ℝ)) * B_grh))
        = ((W : ℝ) / (X : ℝ)) * (((q : ℝ) * (1 + 2 * Real.pi * |β| * (M : ℝ))) * B_grh) := by
          rw [h1_over_M]; ring
      _ ≤ ((W : ℝ) / (X : ℝ)) * ((5 * (Real.pi + 1) * (X : ℝ) ^ ((1 : ℝ) / 4)) *
            (5 * (C_grh + 1) * (W : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2)) := by
          gcongr
      _ = 25 * (C_grh + 1) * (W : ℝ) ^ 2 * (Real.pi + 1) *
            (((X : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (X : ℝ) / (X : ℝ)) * (Real.log (X : ℝ)) ^ 2) := by
          ring
      _ = 25 * (C_grh + 1) * (W : ℝ) ^ 2 * (Real.pi + 1) *
            ((Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ ((1 : ℝ) / 4)) := by
          rw [hX_split]; ring
      _ ≤ 25 * (C_grh + 1) * ((W : ℝ) ^ 2 + 1) * (Real.pi + 1) *
            (ε / (100 * (C_grh + 1) * ((W : ℝ) ^ 2 + 1) * (Real.pi + 1))) := by
          have hW2 : (W : ℝ) ^ 2 ≤ (W : ℝ) ^ 2 + 1 := by linarith
          have h1 : 25 * (C_grh + 1) * (W : ℝ) ^ 2 * (Real.pi + 1) ≤
              25 * (C_grh + 1) * ((W : ℝ) ^ 2 + 1) * (Real.pi + 1) := by gcongr
          exact mul_le_mul h1 (hlog2_15.trans hlog15_eps) (by positivity) (by positivity)
      _ = ε / 4 := by
          have hd : (100 * (C_grh + 1) * ((W : ℝ) ^ 2 + 1) * (Real.pi + 1)) ≠ 0 := by positivity
          field_simp [hd]
          ring
  have hpiece2 : (1 / (M : ℝ)) *
        ((q : ℝ) * (((W * q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ))) ≤
      ε / 4 := by
    have hnatlog : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by
      have h2pow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
      have hlg := Real.log_le_log (by positivity) h2pow
      rw [Real.log_pow] at hlg
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hnat : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by nlinarith
      push_cast; linarith
    have hWq1 : ((W * q + 1 : ℕ) : ℝ) ≤ 2 * (W : ℝ) * (Real.log (X : ℝ)) ^ 12 := by
      push_cast
      have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_pos
      have hlg1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 12 := by
        have := pow_le_pow_left₀ (by norm_num) hlogX2 12
        linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 12 by norm_num]
      nlinarith
    have h1_over_M : 1 / (M : ℝ) = (W : ℝ) / (X : ℝ) := by
      have hXR : (X : ℝ) = (W : ℝ) * (M : ℝ) := by dsimp [X]; push_cast; ring
      rw [hXR]; field_simp [hW_posR.ne', hMpos.ne']
    have hX_ge_half : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hX1 : (1 : ℝ) ≤ (X : ℝ)) (by norm_num : (1 : ℝ) / 2 ≤ 1)
    have hlg26_27 : (Real.log (X : ℝ)) ^ 26 ≤ (Real.log (X : ℝ)) ^ 27 :=
      pow_le_pow_right₀ (by linarith) (by decide : 26 ≤ 27)
    calc (1 / (M : ℝ)) *
          ((q : ℝ) * (((W * q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ)))
        ≤ ((W : ℝ) / (X : ℝ)) *
          ((Real.log (X : ℝ)) ^ 12 * ((2 * (W : ℝ) * (Real.log (X : ℝ)) ^ 12) *
            (3 * Real.log (X : ℝ)) * Real.log (X : ℝ))) := by
          rw [h1_over_M]; gcongr
      _ = 6 * (W : ℝ) ^ 2 * ((Real.log (X : ℝ)) ^ 26 / (X : ℝ)) := by ring
      _ ≤ 6 * ((W : ℝ) ^ 2 + 1) * ((Real.log (X : ℝ)) ^ 27 / (X : ℝ) ^ ((1 : ℝ) / 2)) := by
          have hdiv : (Real.log (X : ℝ)) ^ 26 / (X : ℝ) ≤
              (Real.log (X : ℝ)) ^ 27 / (X : ℝ) ^ ((1 : ℝ) / 2) :=
            div_le_div₀ (by positivity) hlg26_27 (Real.rpow_pos_of_pos hXpos _) hX_ge_half
          have hW2 : 6 * (W : ℝ) ^ 2 ≤ 6 * ((W : ℝ) ^ 2 + 1) := by linarith
          exact mul_le_mul hW2 hdiv (by positivity) (by positivity)
      _ ≤ 6 * ((W : ℝ) ^ 2 + 1) * (ε / (100 * ((W : ℝ) ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_left hlog27.le (by positivity)
      _ ≤ ε / 4 := by
          have hd : (100 * ((W : ℝ) ^ 2 + 1)) ≠ 0 := by positivity
          have heq : 6 * ((W : ℝ) ^ 2 + 1) * (ε / (100 * ((W : ℝ) ^ 2 + 1))) = 6 * ε / 100 := by
            field_simp [hd]
          rw [heq]; linarith
  calc ‖F (wtrickedLambda W b M) r‖
      = ‖main_term + (F (wtrickedLambda W b M) r - main_term)‖ := by ring_nf
    _ ≤ ‖main_term‖ + ‖F (wtrickedLambda W b M) r - main_term‖ := norm_add_le _ _
    _ ≤ ε / 2 + (ε / 4 + ε / 4) := by
        have htot_err : ‖F (wtrickedLambda W b M) r - main_term‖ ≤ ε / 4 + ε / 4 := by
          calc ‖F (wtrickedLambda W b M) r - main_term‖
              ≤ (1 / (M : ℝ)) *
                  ((q : ℝ) * ((1 + 2 * Real.pi * |β| * (M : ℝ)) * B_grh) +
                   (q : ℝ) * (((W * q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ))) :=
                herr_norm
            _ = (1 / (M : ℝ)) * ((q : ℝ) * ((1 + 2 * Real.pi * |β| * (M : ℝ)) * B_grh)) +
                (1 / (M : ℝ)) * ((q : ℝ) * (((W * q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ))) := by
                ring
            _ ≤ ε / 4 + ε / 4 := add_le_add hpiece1 hpiece2
        linarith
    _ = ε := by ring

set_option maxHeartbeats 1600000 in
private lemma minor_arc_bound {W b M Q' Q₀ : ℕ} [NeZero M]
    {ε C_min : ℝ} {r : G M}
    (hε : 0 < ε) (hCmin_pos : 0 < C_min)
    (hmin : ∀ (x α : ℝ) (a : ℤ) (q : ℕ),
      3 ≤ x → 1 ≤ q → Nat.Coprime (Int.natAbs a) q →
      |α - ((a : ℝ) / (q : ℝ))| ≤ 1 / ((q : ℝ) ^ 2) →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((α * (n : ℝ)) : ℝ) : ℂ))‖ ≤
        C_min * ((Real.log x) ^ 4) *
          (x * ((q : ℝ) ^ (-((1 : ℝ) / 2))) +
           (x ^ ((4 : ℝ) / 5)) +
           (x ^ ((1 : ℝ) / 2)) * ((q : ℝ) ^ ((1 : ℝ) / 2))))
    (hW_pos : 1 ≤ W) (hb1 : 1 ≤ b) (hbW : b < W) (hM100 : 100 ≤ M)
    (hQ'_pos : 1 ≤ Q') (hQ'_le : (Q' : ℝ) ≤ ((W * M : ℕ) : ℝ) ^ ((3 : ℝ) / 4))
    (hQ0_ge_half : (Real.log ((W * M : ℕ) : ℝ)) ^ 12 / 2 ≤ (Q₀ : ℝ))
    (hlogX2 : 2 ≤ Real.log ((W * M : ℕ) : ℝ))
    (hmin1 : C_min * (2 / (Real.log ((W * M : ℕ) : ℝ)) ^ 2) < ε / (4 * (W : ℝ)))
    (hmin2 : C_min * (Real.log ((W * M : ℕ) : ℝ)) ^ 4 / (((W * M : ℕ) : ℝ) ^ ((1 : ℝ) / 8)) <
      ε / (4 * (W : ℝ)))
    (hnomaj : ∀ (a : ℤ) (q : ℕ), 1 ≤ q → q ≤ Q₀ → Nat.Coprime (Int.natAbs a) q →
      ¬ |-(r.val : ℝ) / (M : ℝ) - (a : ℝ) / (q : ℝ)| ≤ (W : ℝ) / ((q : ℝ) * (Q' : ℝ))) :
    ‖F (wtrickedLambda W b M) r‖ ≤ ε := by
  classical
  let X : ℕ := W * M
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  have htotW_pos : (0 : ℝ) < (Nat.totient W : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htotW_le_W : (Nat.totient W : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by dsimp [X]; nlinarith)
  have hX1 : 1 ≤ X := by dsimp [X]; nlinarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have horth : ∑ x : G M, ((ArithmeticFunction.vonMangoldt (W * x.val + b) : ℝ) : ℂ) * ch r x =
      ((1 : ℂ) / (W : ℂ)) *
        ∑ j ∈ Finset.range W,
          eExp (-(j : ℝ) * (b : ℝ) / (W : ℝ) + (r.val : ℝ) * (b : ℝ) / (X : ℝ)) *
            ∑ n ∈ Finset.Icc 1 X,
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                eExp (((j : ℝ) / (W : ℝ) - (r.val : ℝ) / (X : ℝ)) * (n : ℝ)) := by
    have hinner : ∀ n ∈ Finset.Icc 1 X,
        ((1 : ℂ) / (W : ℂ)) * ∑ j ∈ Finset.range W,
          eExp ((j : ℝ) * ((n : ℝ) - (b : ℝ)) / (W : ℝ)) =
        if n % W = b then 1 else 0 := by
      intro n _
      by_cases hnb : n % W = b
      · have hdvd : (W : ℤ) ∣ ((n : ℤ) - (b : ℤ)) := by
          have : NeZero W := ⟨by omega⟩
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have : ((n : ℕ) : ZMod W) = (b : ZMod W) :=
            (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [hnb, Nat.mod_eq_of_lt hbW])
          push_cast at this ⊢; rw [this, sub_self]
        obtain ⟨k, hk⟩ := hdvd
        have hsumW : ∑ j ∈ Finset.range W, eExp ((j : ℝ) * ((n : ℝ) - (b : ℝ)) / (W : ℝ)) = (W : ℂ) := by
          have h1 : ∀ j ∈ Finset.range W, eExp ((j : ℝ) * ((n : ℝ) - (b : ℝ)) / (W : ℝ)) = 1 := by
            intro j _
            have hkR : (n : ℝ) - (b : ℝ) = (W : ℝ) * (k : ℝ) := by exact_mod_cast hk
            rw [hkR, show (j : ℝ) * ((W : ℝ) * (k : ℝ)) / (W : ℝ) = (((j : ℤ) * k : ℤ) : ℝ) by
              push_cast; field_simp [hW_posR.ne']]
            exact eExp_int _
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [if_pos hnb, hsumW, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
      · rw [if_neg hnb]
        have hne : eExp (((n : ℝ) - (b : ℝ)) / (W : ℝ)) ≠ 1 := by
          intro h1
          obtain ⟨k, hk⟩ := (eExp_eq_one_iff_int _).mp h1
          have hsub : (n : ℝ) - (b : ℝ) = (k : ℝ) * (W : ℝ) := (div_eq_iff hW_posR.ne').mp hk
          have hsubZ : (n : ℤ) - (b : ℤ) = k * (W : ℤ) := by exact_mod_cast hsub
          have : NeZero W := ⟨by omega⟩
          have hmod : ((n : ℕ) : ZMod W) = (b : ZMod W) := by
            have h0 : ((n : ℕ) : ZMod W) - (b : ZMod W) = 0 := by
              rw [← Int.cast_natCast n, ← Int.cast_natCast b, ← Int.cast_sub, hsubZ]
              push_cast; rw [ZMod.natCast_self, mul_zero]
            exact sub_eq_zero.mp h0
          have hmodN : n % W = b % W := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hmod
          rw [Nat.mod_eq_of_lt hbW] at hmodN
          exact hnb hmodN
        have hpow : eExp (((n : ℝ) - (b : ℝ)) / (W : ℝ)) ^ W = 1 := by
          rw [← eExp_nat_mul, mul_div_cancel₀ _ hW_posR.ne']
          exact_mod_cast eExp_int ((n : ℤ) - (b : ℤ))
        have hrew : ∑ j ∈ Finset.range W, eExp ((j : ℝ) * ((n : ℝ) - (b : ℝ)) / (W : ℝ)) =
            ∑ j ∈ Finset.range W, eExp (((n : ℝ) - (b : ℝ)) / (W : ℝ)) ^ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show (j : ℝ) * ((n : ℝ) - (b : ℝ)) / (W : ℝ) =
            (j : ℝ) * (((n : ℝ) - (b : ℝ)) / (W : ℝ)) by ring, eExp_nat_mul]
        rw [hrew]
        have hgeom := geom_sum_mul (eExp (((n : ℝ) - (b : ℝ)) / (W : ℝ))) W
        rw [hpow, sub_self] at hgeom
        rw [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne), mul_zero]
    have hLHS_eq : ∑ x : G M, ((ArithmeticFunction.vonMangoldt (W * x.val + b) : ℝ) : ℂ) * ch r x =
        ∑ n ∈ Finset.Icc 1 X, (if n % W = b then (1 : ℂ) else 0) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          eExp (-(r.val : ℝ) * ((n : ℝ) - (b : ℝ)) / (X : ℝ)) := by
      have hfilt_eq : ∑ n ∈ Finset.Icc 1 X, (if n % W = b then (1 : ℂ) else 0) *
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            eExp (-(r.val : ℝ) * ((n : ℝ) - (b : ℝ)) / (X : ℝ)) =
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % W = b),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            eExp (-(r.val : ℝ) * ((n : ℝ) - (b : ℝ)) / (X : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
      rw [hfilt_eq]
      refine Finset.sum_bij (fun x _ => W * x.val + b) ?_ ?_ ?_ ?_
      · intro x _
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hxlt : x.val < M := x.val_lt
        have h1 : W * x.val + b < W * (x.val + 1) := by rw [mul_add, mul_one]; omega
        have h2 : W * (x.val + 1) ≤ X := Nat.mul_le_mul_left W (by omega)
        exact ⟨⟨by omega, by omega⟩, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbW]⟩
      · intro x _ y _ hxy
        exact ZMod.val_injective M (Nat.eq_of_mul_eq_mul_left hW_pos (by omega))
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        have hdiv : n / W < M := by
          by_contra hge; push Not at hge
          have h1 : X ≤ W * (n / W) := Nat.mul_le_mul_left W hge
          have h2 : W * (n / W) + b = n := by rw [← hn.2]; exact Nat.div_add_mod n W
          omega
        refine ⟨(n / W : G M), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt hdiv, ← hn.2]
        exact Nat.div_add_mod n W
      · intro x _
        rw [ch_eq_eExp]
        congr 2
        have hXR : (X : ℝ) = (W : ℝ) * (M : ℝ) := by dsimp [X]; push_cast; ring
        rw [hXR]; push_cast; field_simp [hW_posR.ne', hMpos.ne']; ring
    rw [hLHS_eq]
    calc ∑ n ∈ Finset.Icc 1 X, (if n % W = b then (1 : ℂ) else 0) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          eExp (-(r.val : ℝ) * ((n : ℝ) - (b : ℝ)) / (X : ℝ))
        = ∑ n ∈ Finset.Icc 1 X,
            (((1 : ℂ) / (W : ℂ)) * ∑ j ∈ Finset.range W,
              eExp ((j : ℝ) * ((n : ℝ) - (b : ℝ)) / (W : ℝ))) *
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            eExp (-(r.val : ℝ) * ((n : ℝ) - (b : ℝ)) / (X : ℝ)) := by
          refine Finset.sum_congr rfl fun n hn => by rw [hinner n hn]
      _ = ((1 : ℂ) / (W : ℂ)) * ∑ n ∈ Finset.Icc 1 X, ∑ j ∈ Finset.range W,
            eExp (-(j : ℝ) * (b : ℝ) / (W : ℝ) + (r.val : ℝ) * (b : ℝ) / (X : ℝ)) *
              (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                eExp (((j : ℝ) / (W : ℝ) - (r.val : ℝ) / (X : ℝ)) * (n : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [mul_assoc ((1 : ℂ) / (W : ℂ)), mul_assoc ((1 : ℂ) / (W : ℂ))]
          congr 1
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hexp : eExp ((j : ℝ) * ((n : ℝ) - (b : ℝ)) / (W : ℝ)) *
                eExp (-(r.val : ℝ) * ((n : ℝ) - (b : ℝ)) / (X : ℝ)) =
              eExp (-(j : ℝ) * (b : ℝ) / (W : ℝ) + (r.val : ℝ) * (b : ℝ) / (X : ℝ)) *
                eExp (((j : ℝ) / (W : ℝ) - (r.val : ℝ) / (X : ℝ)) * (n : ℝ)) := by
            rw [← eExp_add, ← eExp_add]
            congr 1; ring
          calc eExp ((j : ℝ) * ((n : ℝ) - (b : ℝ)) / (W : ℝ)) *
                ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                eExp (-(r.val : ℝ) * ((n : ℝ) - (b : ℝ)) / (X : ℝ))
              = ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                  (eExp ((j : ℝ) * ((n : ℝ) - (b : ℝ)) / (W : ℝ)) *
                    eExp (-(r.val : ℝ) * ((n : ℝ) - (b : ℝ)) / (X : ℝ))) := by ring
            _ = ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                  (eExp (-(j : ℝ) * (b : ℝ) / (W : ℝ) + (r.val : ℝ) * (b : ℝ) / (X : ℝ)) *
                    eExp (((j : ℝ) / (W : ℝ) - (r.val : ℝ) / (X : ℝ)) * (n : ℝ))) := by rw [hexp]
            _ = eExp (-(j : ℝ) * (b : ℝ) / (W : ℝ) + (r.val : ℝ) * (b : ℝ) / (X : ℝ)) *
                  (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                    eExp (((j : ℝ) / (W : ℝ) - (r.val : ℝ) / (X : ℝ)) * (n : ℝ))) := by ring
      _ = ((1 : ℂ) / (W : ℂ)) * ∑ j ∈ Finset.range W,
            eExp (-(j : ℝ) * (b : ℝ) / (W : ℝ) + (r.val : ℝ) * (b : ℝ) / (X : ℝ)) *
              ∑ n ∈ Finset.Icc 1 X,
                ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                  eExp (((j : ℝ) / (W : ℝ) - (r.val : ℝ) / (X : ℝ)) * (n : ℝ)) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hj_bound : ∀ j ∈ Finset.range W,
      ‖∑ n ∈ Finset.Icc 1 X,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            eExp (((j : ℝ) / (W : ℝ) - (r.val : ℝ) / (X : ℝ)) * (n : ℝ))‖ ≤ (ε / (W : ℝ)) * (X : ℝ) := by
    intro j _
    let α : ℝ := (j : ℝ) / (W : ℝ) - (r.val : ℝ) / (X : ℝ)
    obtain ⟨a', q', hq'1, hq'Q', hcop_a', happrox⟩ := dirichlet_approx α Q' hQ'_pos
    have hq'_gt_Q0 : Q₀ < q' := by
      by_contra hle
      push Not at hle
      let anum : ℤ := (W : ℤ) * a' - (j : ℤ) * (q' : ℤ)
      let d : ℕ := Nat.gcd (Int.natAbs anum) q'
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
      have hd_q' : d ∣ q' := Nat.gcd_dvd_right _ _
      have hd_a : (d : ℤ) ∣ anum := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      let q'' : ℕ := q' / d
      let a'' : ℤ := anum / (d : ℤ)
      have hq''1 : 1 ≤ q'' := Nat.div_pos (Nat.le_of_dvd (by omega) hd_q') hd_pos
      have hq''Q0 : q'' ≤ Q₀ := (Nat.div_le_self q' d).trans hle
      have hcop'' : Nat.Coprime (Int.natAbs a'') q'' := by
        have : Int.natAbs a'' = Int.natAbs anum / d := by
          dsimp only [a'']; rw [Int.natAbs_ediv_of_dvd hd_a, Int.natAbs_natCast]
        rw [this]
        exact Nat.coprime_div_gcd_div_gcd hd_pos
      have hfrac : (a'' : ℝ) / (q'' : ℝ) = (anum : ℝ) / (q' : ℝ) := by
        have h1 : (q' : ℝ) = (d : ℝ) * (q'' : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hd_q').symm
        have h2 : (anum : ℝ) = (d : ℝ) * (a'' : ℝ) := by
          exact_mod_cast (Int.mul_ediv_cancel' hd_a).symm
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have hq''R : (q'' : ℝ) ≠ 0 := by exact_mod_cast (show q'' ≠ 0 by omega)
        rw [h1, h2]; field_simp [hdR, hq''R]
      have hq'R_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
      have hq''R_pos : (0 : ℝ) < (q'' : ℝ) := by exact_mod_cast hq''1
      have hQ'R_pos : (0 : ℝ) < (Q' : ℝ) := by exact_mod_cast hQ'_pos
      have hdiff_r : -(r.val : ℝ) / (M : ℝ) - (a'' : ℝ) / (q'' : ℝ) =
          (W : ℝ) * (α - (a' : ℝ) / (q' : ℝ)) := by
        rw [hfrac]
        dsimp only [α, anum]
        have hXR : (X : ℝ) = (W : ℝ) * (M : ℝ) := by dsimp [X]; push_cast; ring
        rw [hXR]; push_cast
        field_simp [hW_posR.ne', hMpos.ne', hq'R_pos.ne']
        ring
      have hbad : |-(r.val : ℝ) / (M : ℝ) - (a'' : ℝ) / (q'' : ℝ)| ≤ (W : ℝ) / ((q'' : ℝ) * (Q' : ℝ)) := by
        rw [hdiff_r, abs_mul, abs_of_pos hW_posR]
        calc (W : ℝ) * |α - (a' : ℝ) / (q' : ℝ)|
            ≤ (W : ℝ) * (1 / ((q' : ℝ) * (Q' : ℝ))) := mul_le_mul_of_nonneg_left happrox hW_posR.le
          _ = (W : ℝ) / ((q' : ℝ) * (Q' : ℝ)) := by ring
          _ ≤ (W : ℝ) / ((q'' : ℝ) * (Q' : ℝ)) := by
              refine div_le_div_of_nonneg_left hW_posR.le (mul_pos hq''R_pos hQ'R_pos) ?_
              have : (q'' : ℝ) ≤ (q' : ℝ) := by exact_mod_cast Nat.div_le_self q' d
              nlinarith
      exact hnomaj a'' q'' hq''1 hq''Q0 hcop'' hbad
    have hq'R_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
    have hQ'R_pos : (0 : ℝ) < (Q' : ℝ) := by exact_mod_cast hQ'_pos
    have happrox_sq : |α - (a' : ℝ) / (q' : ℝ)| ≤ 1 / ((q' : ℝ) ^ 2) := by
      refine happrox.trans ?_
      refine one_div_le_one_div_of_le (sq_pos_of_pos hq'R_pos) ?_
      have : (q' : ℝ) ≤ (Q' : ℝ) := by exact_mod_cast hq'Q'
      nlinarith
    have hX3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 3 ≤ X by dsimp [X]; nlinarith)
    have hhelf := hmin (X : ℝ) α a' q' hX3 hq'1 hcop_a' happrox_sq
    rw [Nat.floor_natCast] at hhelf
    have hsum_eq : (∑ n ∈ Finset.Icc 1 X,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * eExp (α * (n : ℝ))) =
        ∑ n ∈ Finset.Icc 1 X,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((α * (n : ℝ)) : ℝ) : ℂ)) := rfl
    rw [show ((j : ℝ) / (W : ℝ) - (r.val : ℝ) / (X : ℝ)) = α from rfl, hsum_eq]
    refine hhelf.trans ?_
    have hterm1 : C_min * (Real.log (X : ℝ)) ^ 4 * ((X : ℝ) * (q' : ℝ) ^ (-((1 : ℝ) / 2))) ≤
        (ε / (4 * (W : ℝ))) * (X : ℝ) := by
      have hq'_ge : (Real.log (X : ℝ)) ^ 12 / 2 ≤ (q' : ℝ) :=
        hQ0_ge_half.trans (by exact_mod_cast hq'_gt_Q0.le)
      have hq'inv : (q' : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 2 / (Real.log (X : ℝ)) ^ 6 := by
        rw [Real.rpow_neg hq'R_pos.le, ← Real.sqrt_eq_rpow]
        have hsqrt_ge : (Real.log (X : ℝ)) ^ 6 / 2 ≤ Real.sqrt (q' : ℝ) := by
          rw [Real.le_sqrt (by positivity) hq'R_pos.le]
          have : ((Real.log (X : ℝ)) ^ 6 / 2) ^ 2 = (Real.log (X : ℝ)) ^ 12 / 4 := by ring
          have hnn12 : 0 ≤ (Real.log (X : ℝ)) ^ 12 := by positivity
          linarith
        have hpos6 : 0 < (Real.log (X : ℝ)) ^ 6 / 2 := by positivity
        calc (Real.sqrt (q' : ℝ))⁻¹
            ≤ ((Real.log (X : ℝ)) ^ 6 / 2)⁻¹ := inv_anti₀ hpos6 hsqrt_ge
          _ = 2 / (Real.log (X : ℝ)) ^ 6 := by field_simp [hlogX_pos.ne']
      calc C_min * (Real.log (X : ℝ)) ^ 4 * ((X : ℝ) * (q' : ℝ) ^ (-((1 : ℝ) / 2)))
          ≤ C_min * (Real.log (X : ℝ)) ^ 4 * ((X : ℝ) * (2 / (Real.log (X : ℝ)) ^ 6)) := by gcongr
        _ = (C_min * (2 / (Real.log (X : ℝ)) ^ 2)) * (X : ℝ) := by
            field_simp [hlogX_pos.ne']
        _ ≤ (ε / (4 * (W : ℝ))) * (X : ℝ) := mul_le_mul_of_nonneg_right hmin1.le hXpos.le
    have hterm2 : C_min * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ ((4 : ℝ) / 5) ≤
        (ε / (4 * (W : ℝ))) * (X : ℝ) := by
      have h45_78 : (X : ℝ) ^ ((4 : ℝ) / 5) ≤ (X : ℝ) ^ ((7 : ℝ) / 8) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by norm_num)
      have h78_eq : (X : ℝ) ^ ((7 : ℝ) / 8) = (X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 8) := by
        have h18_pos : 0 < (X : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hXpos _
        rw [eq_div_iff h18_pos.ne', ← Real.rpow_add hXpos]
        norm_num
      calc C_min * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ ((4 : ℝ) / 5)
          ≤ C_min * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ ((7 : ℝ) / 8) := by gcongr
        _ = (C_min * (Real.log (X : ℝ)) ^ 4 / (X : ℝ) ^ ((1 : ℝ) / 8)) * (X : ℝ) := by
            rw [h78_eq]; ring
        _ ≤ (ε / (4 * (W : ℝ))) * (X : ℝ) := mul_le_mul_of_nonneg_right hmin2.le hXpos.le
    have hterm3 : C_min * (Real.log (X : ℝ)) ^ 4 * ((X : ℝ) ^ ((1 : ℝ) / 2) * (q' : ℝ) ^ ((1 : ℝ) / 2)) ≤
        (ε / (4 * (W : ℝ))) * (X : ℝ) := by
      have hq'le : (q' : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) :=
        (by exact_mod_cast hq'Q' : (q' : ℝ) ≤ (Q' : ℝ)).trans hQ'_le
      have hq'half : (q' : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((3 : ℝ) / 8) := by
        calc (q' : ℝ) ^ ((1 : ℝ) / 2)
            ≤ ((X : ℝ) ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow hq'R_pos.le hq'le (by norm_num)
          _ = (X : ℝ) ^ ((3 : ℝ) / 8) := by rw [← Real.rpow_mul hXpos.le]; norm_num
      have hprod_le : (X : ℝ) ^ ((1 : ℝ) / 2) * (q' : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((7 : ℝ) / 8) := by
        calc (X : ℝ) ^ ((1 : ℝ) / 2) * (q' : ℝ) ^ ((1 : ℝ) / 2)
            ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((3 : ℝ) / 8) := by gcongr
          _ = (X : ℝ) ^ ((7 : ℝ) / 8) := by rw [← Real.rpow_add hXpos]; norm_num
      have h78_eq : (X : ℝ) ^ ((7 : ℝ) / 8) = (X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 8) := by
        have h18_pos : 0 < (X : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hXpos _
        rw [eq_div_iff h18_pos.ne', ← Real.rpow_add hXpos]
        norm_num
      calc C_min * (Real.log (X : ℝ)) ^ 4 * ((X : ℝ) ^ ((1 : ℝ) / 2) * (q' : ℝ) ^ ((1 : ℝ) / 2))
          ≤ C_min * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ ((7 : ℝ) / 8) := by gcongr
        _ = (C_min * (Real.log (X : ℝ)) ^ 4 / (X : ℝ) ^ ((1 : ℝ) / 8)) * (X : ℝ) := by
            rw [h78_eq]; ring
        _ ≤ (ε / (4 * (W : ℝ))) * (X : ℝ) := mul_le_mul_of_nonneg_right hmin2.le hXpos.le
    have hdist : C_min * (Real.log (X : ℝ)) ^ 4 *
          ((X : ℝ) * (q' : ℝ) ^ (-((1 : ℝ) / 2)) + (X : ℝ) ^ ((4 : ℝ) / 5) +
            (X : ℝ) ^ ((1 : ℝ) / 2) * (q' : ℝ) ^ ((1 : ℝ) / 2)) =
        C_min * (Real.log (X : ℝ)) ^ 4 * ((X : ℝ) * (q' : ℝ) ^ (-((1 : ℝ) / 2))) +
        C_min * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ ((4 : ℝ) / 5) +
        C_min * (Real.log (X : ℝ)) ^ 4 * ((X : ℝ) ^ ((1 : ℝ) / 2) * (q' : ℝ) ^ ((1 : ℝ) / 2)) := by ring
    rw [hdist]
    have h34 : 3 * ((ε / (4 * (W : ℝ))) * (X : ℝ)) ≤ (ε / (W : ℝ)) * (X : ℝ) := by
      have : (0 : ℝ) ≤ (ε / (W : ℝ)) * (X : ℝ) := by positivity
      linarith [show 3 * ((ε / (4 * (W : ℝ))) * (X : ℝ)) = (3 / 4) * ((ε / (W : ℝ)) * (X : ℝ)) by ring]
    linarith
  have hF_minor : F (wtrickedLambda W b M) r =
      ((((Nat.totient W : ℝ) / (W : ℝ)) / (M : ℝ) : ℝ) : ℂ) *
        ∑ x : G M, ((ArithmeticFunction.vonMangoldt (W * x.val + b) : ℝ) : ℂ) * ch r x := by
    unfold F C wtrickedLambda
    have h1 : (∑ x : G M, ((((Nat.totient W : ℝ) / (W : ℝ)) *
          ArithmeticFunction.vonMangoldt (W * x.val + b) : ℝ) : ℂ) * ch r x) =
        ((((Nat.totient W : ℝ) / (W : ℝ)) : ℝ) : ℂ) *
          ∑ x : G M, ((ArithmeticFunction.vonMangoldt (W * x.val + b) : ℝ) : ℂ) * ch r x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [Complex.ofReal_mul]; ring
    rw [h1]; push_cast; ring
  rw [hF_minor, horth, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (div_pos htotW_pos hW_posR) hMpos)]
  have hsum_j : ‖∑ j ∈ Finset.range W,
        eExp (-(j : ℝ) * (b : ℝ) / (W : ℝ) + (r.val : ℝ) * (b : ℝ) / (X : ℝ)) *
          ∑ n ∈ Finset.Icc 1 X,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              eExp (((j : ℝ) / (W : ℝ) - (r.val : ℝ) / (X : ℝ)) * (n : ℝ))‖ ≤
      (W : ℝ) * ((ε / (W : ℝ)) * (X : ℝ)) := by
    calc _ ≤ ∑ j ∈ Finset.range W,
            ‖eExp (-(j : ℝ) * (b : ℝ) / (W : ℝ) + (r.val : ℝ) * (b : ℝ) / (X : ℝ)) *
              ∑ n ∈ Finset.Icc 1 X,
                ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                  eExp (((j : ℝ) / (W : ℝ) - (r.val : ℝ) / (X : ℝ)) * (n : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range W, ((ε / (W : ℝ)) * (X : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, eExp_norm, one_mul]
          exact hj_bound j hj
      _ = (W : ℝ) * ((ε / (W : ℝ)) * (X : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hratio1 : (Nat.totient W : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hW_posR).mpr htotW_le_W
  have hXR : (X : ℝ) = (W : ℝ) * (M : ℝ) := by dsimp [X]; push_cast; ring
  calc ((Nat.totient W : ℝ) / (W : ℝ)) / (M : ℝ) * (1 / (W : ℝ) *
          ‖∑ j ∈ Finset.range W,
            eExp (-(j : ℝ) * (b : ℝ) / (W : ℝ) + (r.val : ℝ) * (b : ℝ) / (X : ℝ)) *
              ∑ n ∈ Finset.Icc 1 X,
                ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                  eExp (((j : ℝ) / (W : ℝ) - (r.val : ℝ) / (X : ℝ)) * (n : ℝ))‖)
      ≤ (1 / (M : ℝ)) * (1 / (W : ℝ) * ((W : ℝ) * ((ε / (W : ℝ)) * (X : ℝ)))) := by
        have h1 : ((Nat.totient W : ℝ) / (W : ℝ)) / (M : ℝ) ≤ 1 / (M : ℝ) :=
          div_le_div_of_nonneg_right hratio1 hMpos.le
        have h2 : 1 / (W : ℝ) * ‖∑ j ∈ Finset.range W,
            eExp (-(j : ℝ) * (b : ℝ) / (W : ℝ) + (r.val : ℝ) * (b : ℝ) / (X : ℝ)) *
              ∑ n ∈ Finset.Icc 1 X,
                ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                  eExp (((j : ℝ) / (W : ℝ) - (r.val : ℝ) / (X : ℝ)) * (n : ℝ))‖ ≤
            1 / (W : ℝ) * ((W : ℝ) * ((ε / (W : ℝ)) * (X : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_j (by positivity)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ε := by rw [hXR]; field_simp [hW_posR.ne', hMpos.ne']

set_option maxHeartbeats 1600000 in
/-- W-tricked von Mangoldt majorant has uniformly small Fourier coefficients on ZMod M
    once W = prod_{p <= w} p with w sufficiently large depending on eps, and M >= M0(W, eps). -/
theorem wtricked_lambda_fourier_small :
    ∀ (ε : ℝ), 0 < ε →
      ∃ (w : ℕ), 5 ≤ w ∧
        let W := ∏ p ∈ (Finset.Icc 1 w).filter Nat.Prime, p
        ∀ (b : ℕ), 1 ≤ b → b < W → Nat.Coprime b W →
          ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
            ∀ r : G M, ‖F (fun x => wtrickedLambda W b M x - 1) r‖ ≤ ε := by
  classical
  intro ε hε
  obtain ⟨C_grh, hCgrh_pos, hgrh⟩ := grh_psiAP_error
  obtain ⟨C_min, hCmin_pos, hmin⟩ := Conjectures.Goldbach.Helfgott2013MinorArcPrimeExponentialSum.1
  let w : ℕ := max 5 (⌈2 / ε⌉₊ + 1)
  have hw5 : 5 ≤ w := le_max_left _ _
  have hw_pos : 0 < w := by omega
  have hw_inv : (1 : ℝ) / (w : ℝ) ≤ ε / 2 := by
    have h1 : 2 / ε ≤ (w : ℝ) := by
      have hc : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have hw' : (⌈2 / ε⌉₊ : ℝ) ≤ (w : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 5 (⌈2 / ε⌉₊ + 1))
      linarith
    have hwR_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
    rw [div_le_iff₀ hwR_pos]
    have := (div_le_iff₀ hε).mp h1
    linarith
  refine ⟨w, hw5, ?_⟩
  dsimp only
  set W : ℕ := ∏ p ∈ (Finset.Icc 1 w).filter Nat.Prime, p
  have hW_pos : 1 ≤ W := by
    have : 0 < W := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    omega
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  have htotW_pos : (0 : ℝ) < (Nat.totient W : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htotW_le_W : (Nat.totient W : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
  intro b hb1 hbW hcop_b
  have htot_ge_w : ∀ q : ℕ, 2 ≤ q → Nat.Coprime q W → w ≤ Nat.totient q := by
    intro q hq hcop_qW
    let p := q.minFac
    have hp_pr : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd_q : p ∣ q := Nat.minFac_dvd q
    have hp_ndvd_W : ¬ p ∣ W := by
      intro hdiv
      have hgcd := Nat.dvd_gcd hp_dvd_q hdiv
      rw [hcop_qW.gcd_eq_one] at hgcd
      exact hp_pr.not_dvd_one hgcd
    have hp_gt_w : w < p := by
      by_contra hle
      push Not at hle
      have hmem : p ∈ (Finset.Icc 1 w).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_le, hle⟩, hp_pr⟩
      exact hp_ndvd_W (Finset.dvd_prod_of_mem id hmem)
    have hphi_dvd : Nat.totient p ∣ Nat.totient q := Nat.totient_dvd_of_dvd hp_dvd_q
    have hphi_le : Nat.totient p ≤ Nat.totient q := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hphi_dvd
    rw [Nat.totient_prime hp_pr] at hphi_le
    omega
  have hargWM : Tendsto (fun M : ℕ => ((W * M : ℕ) : ℝ)) atTop atTop := by
    have : (fun M : ℕ => ((W * M : ℕ) : ℝ)) = fun M : ℕ => (W : ℝ) * (M : ℝ) := by
      funext M; push_cast; ring
    rw [this]
    exact Tendsto.const_mul_atTop hW_posR tendsto_natCast_atTop_atTop
  have hzero_lim : Tendsto (fun M : ℕ =>
      C_grh * Real.sqrt ((W * M : ℕ) : ℝ) * (Real.log (2 * (W : ℝ) * ((W * M : ℕ) : ℝ))) ^ 2 /
        (M : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun y : ℝ => Real.log y / y ^ ((1 : ℝ) / 4)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun y : ℝ => (Real.log y / y ^ ((1 : ℝ) / 4)) ^ 2) atTop (nhds 0) := by
      simpa using h1.pow 2
    have harg : Tendsto (fun M : ℕ => 2 * (W : ℝ) * ((W * M : ℕ) : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hargWM
    have h3 : Tendsto (fun M : ℕ =>
        C_grh * (W : ℝ) * Real.sqrt (2 * (W : ℝ)) *
          (Real.log (2 * (W : ℝ) * ((W * M : ℕ) : ℝ)) /
            (2 * (W : ℝ) * ((W * M : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2) atTop (nhds 0) := by
      simpa using (h2.comp harg).const_mul (C_grh * (W : ℝ) * Real.sqrt (2 * (W : ℝ)))
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hWMpos : (0 : ℝ) < ((W * M : ℕ) : ℝ) := by push_cast; positivity
    have h2Wpos : (0 : ℝ) < 2 * (W : ℝ) := by positivity
    have hprod_pos : (0 : ℝ) < 2 * (W : ℝ) * ((W * M : ℕ) : ℝ) := mul_pos h2Wpos hWMpos
    have hpow : ((2 * (W : ℝ) * ((W * M : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 =
        Real.sqrt (2 * (W : ℝ)) * Real.sqrt ((W * M : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le,
        show ((1 : ℝ) / 4) * ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 by norm_num,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul h2Wpos.le]
    rw [div_pow, hpow]
    have hsq : Real.sqrt ((W * M : ℕ) : ℝ) * Real.sqrt ((W * M : ℕ) : ℝ) = (W : ℝ) * (M : ℝ) := by
      rw [Real.mul_self_sqrt hWMpos.le]; push_cast; ring
    have hsq2 : Real.sqrt (2 * (W : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2Wpos).ne'
    have hsqWM : Real.sqrt ((W * M : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hWMpos).ne'
    field_simp [hsq2, hsqWM, hMpos.ne']
    nlinarith [hsq]
  have hlog_pow_zero : ∀ k : ℕ, ∀ α : ℝ, 0 < α →
      Tendsto (fun M : ℕ => (Real.log ((W * M : ℕ) : ℝ)) ^ k / (((W * M : ℕ) : ℝ) ^ α)) atTop (nhds 0) := by
    intro k α hα
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0' : Tendsto (fun x : ℝ => x ^ (-α)) atTop (nhds 0) := tendsto_rpow_neg_atTop hα
      refine (h0'.comp hargWM).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hWMpos : (0 : ℝ) < ((W * M : ℕ) : ℝ) := by push_cast; positivity
      dsimp only [Function.comp_apply]
      rw [pow_zero, Real.rpow_neg hWMpos.le, one_div]
    · have h1 : Tendsto (fun y : ℝ => Real.log y / y ^ (α / (k : ℝ))) atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (div_pos hα (by exact_mod_cast hk))).tendsto_div_nhds_zero
      have h2 : Tendsto (fun y : ℝ => (Real.log y / y ^ (α / (k : ℝ))) ^ k) atTop (nhds 0) := by
        simpa [zero_pow hk.ne'] using h1.pow k
      refine (h2.comp hargWM).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hWMpos : (0 : ℝ) < ((W * M : ℕ) : ℝ) := by push_cast; positivity
      dsimp only [Function.comp_apply]
      rw [div_pow, ← Real.rpow_natCast (((W * M : ℕ) : ℝ) ^ (α / (k : ℝ))) k, ← Real.rpow_mul hWMpos.le]
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      rw [div_mul_cancel₀ α hk0]
  have hev_zero := Filter.eventually_atTop.mp (hzero_lim.eventually (Iio_mem_nhds hε))
  have hev_log1 : ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
      (Real.log ((W * M : ℕ) : ℝ)) ^ 15 / (((W * M : ℕ) : ℝ) ^ ((1 : ℝ) / 8)) <
        min 1 (ε / (100 * (C_grh + 1) * ((W : ℝ) ^ 2 + 1) * (Real.pi + 1))) := by
    have hpos : 0 < min 1 (ε / (100 * (C_grh + 1) * ((W : ℝ) ^ 2 + 1) * (Real.pi + 1))) := by positivity
    exact Filter.eventually_atTop.mp ((hlog_pow_zero 15 (1 / 8) (by norm_num)).eventually (Iio_mem_nhds hpos))
  have hev_log2 : ∃ M₂ : ℕ, ∀ M : ℕ, M₂ ≤ M →
      (Real.log ((W * M : ℕ) : ℝ)) ^ 27 / (((W * M : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) <
        ε / (100 * ((W : ℝ) ^ 2 + 1)) := by
    have hpos : 0 < ε / (100 * ((W : ℝ) ^ 2 + 1)) := by positivity
    exact Filter.eventually_atTop.mp ((hlog_pow_zero 27 (1 / 2) (by norm_num)).eventually (Iio_mem_nhds hpos))
  have hev_min1 : ∃ M₃ : ℕ, ∀ M : ℕ, M₃ ≤ M →
      C_min * (2 / (Real.log ((W * M : ℕ) : ℝ)) ^ 2) < ε / (4 * (W : ℝ)) := by
    have hlog_top : Tendsto (fun M : ℕ => Real.log ((W * M : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp hargWM
    have hsq_top : Tendsto (fun M : ℕ => (Real.log ((W * M : ℕ) : ℝ)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlog_top
    have hinv0 : Tendsto (fun M : ℕ => C_min * (2 / (Real.log ((W * M : ℕ) : ℝ)) ^ 2)) atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ => 2 / x) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using (h0.comp hsq_top).const_mul C_min
    exact Filter.eventually_atTop.mp (hinv0.eventually (Iio_mem_nhds (by positivity)))
  have hev_min2 : ∃ M₄ : ℕ, ∀ M : ℕ, M₄ ≤ M →
      C_min * (Real.log ((W * M : ℕ) : ℝ)) ^ 4 / (((W * M : ℕ) : ℝ) ^ ((1 : ℝ) / 8)) < ε / (4 * (W : ℝ)) := by
    have hpos : 0 < ε / (4 * (W : ℝ) * C_min) := by positivity
    obtain ⟨M₄, hM₄⟩ := Filter.eventually_atTop.mp
      ((hlog_pow_zero 4 (1 / 8) (by norm_num)).eventually (Iio_mem_nhds hpos))
    refine ⟨M₄, fun M hM => ?_⟩
    have h := hM₄ M hM
    have h1 : C_min * ((Real.log ((W * M : ℕ) : ℝ)) ^ 4 / (((W * M : ℕ) : ℝ) ^ ((1 : ℝ) / 8))) <
        C_min * (ε / (4 * (W : ℝ) * C_min)) := mul_lt_mul_of_pos_left h hCmin_pos
    have hL : C_min * ((Real.log ((W * M : ℕ) : ℝ)) ^ 4 / (((W * M : ℕ) : ℝ) ^ ((1 : ℝ) / 8))) =
        C_min * (Real.log ((W * M : ℕ) : ℝ)) ^ 4 / (((W * M : ℕ) : ℝ) ^ ((1 : ℝ) / 8)) := by ring
    have hR : C_min * (ε / (4 * (W : ℝ) * C_min)) = ε / (4 * (W : ℝ)) := by
      field_simp [hCmin_pos.ne', hW_posR.ne']
    linarith
  have hev_Xbig : ∃ M₅ : ℕ, ∀ M : ℕ, M₅ ≤ M →
      16 ≤ ((W * M : ℕ) : ℝ) ^ ((1 : ℝ) / 8) ∧
      2 ≤ Real.log ((W * M : ℕ) : ℝ) ∧
      2 * (W : ℝ) * (Real.log ((W * M : ℕ) : ℝ)) ^ 12 ≤ ((W * M : ℕ) : ℝ) := by
    have h1 := Filter.eventually_atTop.mp
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hargWM).eventually_ge_atTop 16)
    have h2 := Filter.eventually_atTop.mp
      ((Real.tendsto_log_atTop.comp hargWM).eventually_ge_atTop 2)
    have h3 := Filter.eventually_atTop.mp
      ((hlog_pow_zero 12 1 one_pos).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (W : ℝ)))))
    obtain ⟨a1, ha1⟩ := h1
    obtain ⟨a2, ha2⟩ := h2
    obtain ⟨a3, ha3⟩ := h3
    refine ⟨max (max a1 a2) (max a3 10), fun M hM => ?_⟩
    have hm1 := ha1 M (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM)
    have hm2 := ha2 M (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM)
    have hm3 := ha3 M (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM)
    have hWMpos : (0 : ℝ) < ((W * M : ℕ) : ℝ) := by
      have : 10 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
      exact_mod_cast (show 0 < W * M by nlinarith)
    rw [Real.rpow_one] at hm3
    have h3' : 2 * (W : ℝ) * (Real.log ((W * M : ℕ) : ℝ)) ^ 12 ≤ ((W * M : ℕ) : ℝ) := by
      have hmul := (div_lt_iff₀ hWMpos).mp hm3
      have h2W : 0 < 2 * (W : ℝ) := by positivity
      have hmul2 := mul_lt_mul_of_pos_left hmul h2W
      rw [show 2 * (W : ℝ) * (1 / (2 * (W : ℝ)) * ((W * M : ℕ) : ℝ)) = ((W * M : ℕ) : ℝ) by
        field_simp [hW_posR.ne']] at hmul2
      linarith
    exact ⟨hm1, hm2, h3'⟩
  obtain ⟨M₀z, hM₀z⟩ := hev_zero
  obtain ⟨M₁, hM₁⟩ := hev_log1
  obtain ⟨M₂, hM₂⟩ := hev_log2
  obtain ⟨M₃, hM₃⟩ := hev_min1
  obtain ⟨M₄, hM₄⟩ := hev_min2
  obtain ⟨M₅, hM₅⟩ := hev_Xbig
  let M₀ : ℕ := max (max (max M₀z M₁) (max M₂ M₃)) (max (max M₄ M₅) 100)
  refine ⟨M₀, fun M _ hM r => ?_⟩
  have hMz : M₀z ≤ M := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hM
  have hM1 : M₁ ≤ M := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hM
  have hM2 : M₂ ≤ M := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hM
  have hM3 : M₃ ≤ M := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hM
  have hM4 : M₄ ≤ M := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hM
  have hM5 : M₅ ≤ M := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hM
  have hM100 : 100 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let X : ℕ := W * M
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by dsimp [X]; nlinarith)
  have hX2 : 2 ≤ X := by dsimp [X]; nlinarith
  obtain ⟨hX18, hlogX2, hlogX_small⟩ := hM₅ M hM5
  by_cases hr0 : r = 0
  · subst hr0
    rw [Fzero, Complex.norm_real, Real.norm_eq_abs, Esub, Econst]
    have hE_eq : E (wtrickedLambda W b M) =
        ((Nat.totient W : ℝ) / (W : ℝ)) * psiAP W b X / (M : ℝ) := by
      unfold E wtrickedLambda psiAP
      rw [← Finset.mul_sum]
      apply congrArg (fun s : ℝ => ((Nat.totient W : ℝ) / (W : ℝ)) * s / (M : ℝ))
      let img : Finset ℕ := (Finset.univ : Finset (G M)).image (fun x => W * x.val + b)
      have hinj : Set.InjOn (fun x : G M => W * x.val + b) ((Finset.univ : Finset (G M)) : Set (G M)) := by
        intro x _ y _ hxy
        dsimp only at hxy
        exact ZMod.val_injective M (Nat.eq_of_mul_eq_mul_left hW_pos (by omega))
      have hset : img = (Finset.range (X + 1)).filter (fun k => k % W = b % W) := by
        ext k
        simp only [img, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_range]
        constructor
        · rintro ⟨x, rfl⟩
          have hxlt : x.val < M := x.val_lt
          have h1 : W * x.val + b < W * (x.val + 1) := by rw [mul_add, mul_one]; omega
          have h2 : W * (x.val + 1) ≤ X := Nat.mul_le_mul_left W (by omega)
          exact ⟨by omega, by rw [Nat.mul_add_mod]⟩
        · rintro ⟨hkX, hkmod⟩
          rw [Nat.mod_eq_of_lt hbW] at hkmod
          have hdiv : k / W < M := by
            by_contra hge
            push Not at hge
            have h1 : X ≤ W * (k / W) := Nat.mul_le_mul_left W hge
            have h2 : W * (k / W) + b = k := by rw [← hkmod]; exact Nat.div_add_mod k W
            omega
          refine ⟨(k / W : G M), ?_⟩
          rw [ZMod.val_natCast_of_lt hdiv, ← hkmod]
          exact Nat.div_add_mod k W
      rw [← hset, Finset.sum_image hinj]
    rw [hE_eq]
    have hdiff : ((Nat.totient W : ℝ) / (W : ℝ)) * psiAP W b X / (M : ℝ) - 1 =
        ((Nat.totient W : ℝ) / (W : ℝ)) * (psiAP W b X - (X : ℝ) / (Nat.totient W : ℝ)) / (M : ℝ) := by
      have hXR : (X : ℝ) = (W : ℝ) * (M : ℝ) := by dsimp [X]; push_cast; ring
      rw [hXR]
      field_simp [hW_posR.ne', htotW_pos.ne', hMpos.ne']
    rw [hdiff, abs_div, abs_mul, abs_of_pos (div_pos htotW_pos hW_posR), abs_of_pos hMpos]
    have herr := hgrh W b X hW_pos hcop_b hX2
    have hratio_le1 : (Nat.totient W : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hW_posR).mpr htotW_le_W
    have hbound := hM₀z M hMz
    calc ((Nat.totient W : ℝ) / (W : ℝ)) * |psiAP W b X - (X : ℝ) / (Nat.totient W : ℝ)| / (M : ℝ)
        ≤ 1 * (C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (W : ℝ) * (X : ℝ))) ^ 2) / (M : ℝ) := by gcongr
      _ = C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (W : ℝ) * (X : ℝ))) ^ 2 / (M : ℝ) := by ring
      _ ≤ ε := hbound.le
  · have hFsub : F (fun x => wtrickedLambda W b M x - 1) r = F (wtrickedLambda W b M) r := by
      have h1 : F (fun x => wtrickedLambda W b M x - 1) r =
          F (wtrickedLambda W b M) r - F (fun _ => 1) r := by
        unfold F
        simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_mul]
        exact Csub _ _
      rw [h1, Fone, if_neg hr0, sub_zero]
    rw [hFsub]
    let Q' : ℕ := ⌊(X : ℝ) ^ ((3 : ℝ) / 4)⌋₊
    let Q₀ : ℕ := ⌊(Real.log (X : ℝ)) ^ 12⌋₊
    have hX34_ge : (2 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
      have h1 : ((X : ℝ) ^ ((1 : ℝ) / 8)) ^ 6 = (X : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      have h2 : (16 : ℝ) ^ 6 ≤ ((X : ℝ) ^ ((1 : ℝ) / 8)) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) hX18 6
      linarith [show (2 : ℝ) ≤ (16 : ℝ) ^ 6 by norm_num]
    have hQ'_pos : 1 ≤ Q' := Nat.le_floor (by linarith)
    have hQ'_ge_half : (X : ℝ) ^ ((3 : ℝ) / 4) / 2 ≤ (Q' : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ ((3 : ℝ) / 4))
      linarith
    have hQ'_le : (Q' : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := Nat.floor_le (by positivity)
    have hQ0_le : (Q₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 12 := Nat.floor_le (by positivity)
    have hQ0_ge_half : (Real.log (X : ℝ)) ^ 12 / 2 ≤ (Q₀ : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((Real.log (X : ℝ)) ^ 12)
      have : (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ 12 := by
        have h := pow_le_pow_left₀ (by norm_num) hlogX2 12
        linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 12 by norm_num]
      linarith
    by_cases hmaj : ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q₀ ∧ Nat.Coprime (Int.natAbs a) q ∧
        |-(r.val : ℝ) / (M : ℝ) - (a : ℝ) / (q : ℝ)| ≤ (W : ℝ) / ((q : ℝ) * (Q' : ℝ))
    · obtain ⟨a, q, hq1, hqQ0, hcop_a, hbeta_le⟩ := hmaj
      exact major_arc_bound hε hCgrh_pos hgrh hw_pos hw_inv htot_ge_w hW_pos hb1 hbW hcop_b
        hM100 hr0 hQ'_pos hQ'_ge_half hQ0_le hlogX2 hlogX_small (hM₁ M hM1) (hM₂ M hM2)
        hq1 hqQ0 hcop_a hbeta_le
    · push Not at hmaj
      exact minor_arc_bound hε hCmin_pos hmin hW_pos hb1 hbW hM100 hQ'_pos hQ'_le hQ0_ge_half
        hlogX2 (hM₃ M hM3) (hM₄ M hM4) (fun a q hq1 hqQ0 hcop hle => not_lt_of_ge hle (hmaj a q hq1 hqQ0 hcop))

end

end Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness
