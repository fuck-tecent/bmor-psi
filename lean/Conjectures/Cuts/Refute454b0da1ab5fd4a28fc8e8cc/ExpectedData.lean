import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.ExpectedDefs
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigChi

open Finset

namespace TFI

noncomputable section

variable {q : ℕ} [Fact q.Prime]

private def fibers (N : ℕ) (T : Finset ℕ) (z : ZMod q) : ℝ :=
  ((T.filter fun x : ℕ => coord N ((x : ℕ) : ZMod q) = z).card : ℝ)

private theorem fibers_sum (N : ℕ) (T : Finset ℕ) :
    (∑ z : ZMod q, fibers N T z) = (T.card : ℝ) := by
  simp only [fibers, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, mem_univ, filter_true]

private theorem fibers_A (N : ℕ) (T : Finset ℕ) (h : ZMod q) :
    Rig.A (fibers N T) h =
    (((T ×ˢ T).filter fun v : ℕ × ℕ =>
      coord N (v.2 : ZMod q) = coord N (v.1 : ZMod q) - h).card : ℝ) := by
  have row (z : ZMod q) :
      fibers N T z * fibers N T (z - h) =
      ∑ x ∈ T with coord N ((x : ℕ) : ZMod q) = z,
        fibers N T (coord N (x : ZMod q) - h) := by
    calc
      _ = ∑ _x ∈ T with coord N ((_x : ℕ) : ZMod q) = z, fibers N T (z - h) := by
        rw [sum_const, nsmul_eq_mul]
        rfl
      _ = _ := sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  unfold Rig.A
  simp_rw [row]
  rw [sum_fiberwise T (fun x : ℕ => coord N (x : ZMod q))
      (fun x => fibers N T (coord N (x : ZMod q) - h)), card_filter, sum_product]
  simp only [fibers, card_filter, Nat.cast_sum]

private theorem fibers_count (hq : q ≠ 2) (N : ℕ) (T : Finset ℕ)
    (ht : ∀ x ∈ T, x ≤ N) (h : ZMod q) :
    Rig.A (fibers N T) h =
    (((T ×ˢ T).filter fun v : ℕ × ℕ =>
      v.1 * (N-v.1) % q = (v.2 * (N-v.2) % q + (-h).val) % q).card : ℝ) := by
  rw [fibers_A]
  congr 2
  apply filter_congr
  rintro ⟨x,y⟩ hxy
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have hx' := ht x hx
  have hy' := ht y hy
  change coord N (y : ZMod q) = coord N (x : ZMod q) - h ↔
    x*(N-x) % q = (y*(N-y) % q + (-h).val) % q
  rw [← ZMod.val_natCast q (x*(N-x)), ← ZMod.val_natCast q (y*(N-y) % q + (-h).val),
    ← (ZMod.val_injective q).eq_iff.symm]
  rw [Nat.cast_add, ← ZMod.val_natCast q (y*(N-y)), ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hx', Nat.cast_sub hy',
    coord_prod hq N, coord_prod hq N]
  constructor <;> intro e <;> linear_combination e


private theorem char_square {x : ZMod q} (hx : x^2 ≠ 0) : Rig.χ (x^2) = 1 := by
  have h : x ≠ 0 := fun he => hx (by rw [he]; simp)
  unfold Rig.χ
  rw [quadraticChar_sq_one' h, Int.cast_one]

private theorem adm_iff {N x : ℕ} (hq : q ≠ 2) (hx : x < q) :
    x ∈ Adm N q ↔ coord N (x : ZMod q) ≠ c N := by
  have h0 : (x : ZMod q) = 0 ↔ x = 0 := by
    rw [← (ZMod.val_injective q).eq_iff, ZMod.val_natCast_of_lt hx, ZMod.val_zero]
  have hN : (N : ZMod q) = x ↔ x = N % q := by
    rw [← (ZMod.val_injective q).eq_iff, ZMod.val_natCast_of_lt hx, ZMod.val_natCast, eq_comm]
  simp only [Adm, mem_filter, mem_range, hx, true_and, ne_eq, coord_eq_c hq, h0, hN, not_or]

private theorem adm_fibers (hq : q ≠ 2) (N : ℕ) :
    fibers N (Adm N q) = Rig.D (c (q:=q) N) := by
  classical
  funext z
  by_cases hz : z = c N
  · subst z
    have hem : ((Adm N q).filter fun x : ℕ => coord N (x : ZMod q) = c N) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact ((adm_iff hq (mem_range.mp (mem_filter.mp hx).1)).mp hx) he
    unfold fibers
    rw [hem]
    by_cases hc : c (q:=q) N = 0
    · simp [Rig.D, Rig.dwt, Rig.δ, hc]
    · have hχ : Rig.χ (c (q:=q) N) = 1 := char_square hc
      norm_num [Rig.D, Rig.dwt, Rig.δ, hc, hχ]
  let R := {x : ZMod q | x ^ 2 = z}.toFinset
  have he : ((Adm N q).filter fun x : ℕ => coord N (x : ZMod q) = z).card = R.card := by
    apply card_bij (fun (x : ℕ) _ => (x : ZMod q) - (N : ZMod q) / 2)
    · intro x hx
      simpa [R, coord] using (mem_filter.mp hx).2
    · intro x hx y hy he
      have hx' := mem_range.mp (mem_filter.mp (mem_filter.mp hx).1).1
      have hy' := mem_range.mp (mem_filter.mp (mem_filter.mp hy).1).1
      simpa [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] using
        congrArg ZMod.val (sub_left_inj.mp he)
    · intro b hb
      have hb' : b^2 = z := by simpa [R] using hb
      let x := b + (N : ZMod q) / 2
      have hx : coord N (x.val : ZMod q) = z := by
        rw [ZMod.natCast_zmod_val, coord, show x = b + (N : ZMod q) / 2 from rfl, add_sub_cancel_right, hb']
      exact ⟨x.val, mem_filter.mpr ⟨(adm_iff hq x.val_lt).mpr (hx.trans_ne hz),hx⟩,
        by rw [ZMod.natCast_zmod_val]; exact add_sub_cancel_right _ _⟩
  have hcard : (R.card : ℤ) = quadraticChar (ZMod q) z + 1 :=
    quadraticChar_card_sqrts (by rw [ZMod.ringChar_zmod_n]; exact hq) z
  unfold fibers
  rw [he]
  simp only [Rig.D, Rig.δ, ite_eq_right hz, mul_zero, sub_zero, Rig.χ]
  rw [add_comm]
  exact_mod_cast hcard


private theorem C_missing (hq : q ≠ 2) (N : ℕ) : |C N (c (q:=q) N)| ≤ 2 := by
  have sub : ((S N).filter fun x : ℕ => coord N (x : ZMod q) = c N) ⊆ {q, N - q} := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := mem_filter.mp hx
    obtain ⟨hx2, hx3, hx4⟩ := mem_filter.mp hx0
    have hle : x ≤ N := by have := (mem_Icc.mp hx2).2; omega
    rcases (coord_eq_c hq N x).mp hx1 with hxp | hxp
    · have e := (Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime q) hx3).mp
        ((ZMod.natCast_eq_zero_iff x q).mp hxp)
      simp [e]
    · have hxp' : (↑(N-x) : ZMod q) = 0 := by rw [Nat.cast_sub hle, hxp, sub_self]
      have e := (Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime q) hx4).mp
        ((ZMod.natCast_eq_zero_iff (N-x) q).mp hxp')
      rw [mem_insert, mem_singleton]
      omega
  have h := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_singleton] at h
  unfold C
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast h

theorem expected_data {N : ℕ} (hN : q^2 ≤ N) (hq : 10^12 ≤ q) (h8 : q % 8 = 3)
    (he : Expected N q) : Rig.Data (c (q:=q) N) (mu N q) (H N) (C N) := by
  have hp : q ≠ 2 := by intro e; rw [e] at h8; contradiction
  have hqN : q ≤ N := (Nat.le_self_pow (by decide : 2 ≠ 0) q).trans hN
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hH : (N : ℝ) ≤ H N := by
    unfold H
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h1)
  have hadm : 1 ≤ (Adm N q).card := by
    apply card_pos.mpr
    by_cases h : N % q = 1
    · exact ⟨2, mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩⟩
    · exact ⟨1, mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩⟩
  have ha : (1 : ℝ) ≤ (Adm N q).card := by exact_mod_cast hadm
  have hM : M N ≤ (N : ℝ) := by
    unfold M S
    have h := card_filter_le (Icc 1 (N-1)) (fun x => x.Prime ∧ Nat.Prime (N-x))
    rw [Nat.card_Icc] at h
    exact_mod_cast h.trans (show N - 1 + 1 - 1 ≤ N by omega)
  have hD := adm_fibers hp N
  have hC : C (q:=q) N = fibers N (S N) := rfl
  constructor
  · unfold mu M
    positivity
  · linarith
  · exact (div_le_self (show 0 ≤ M N by unfold M; positivity) ha).trans (hM.trans hH)
  · exact or_iff_not_imp_left.mpr fun hc => char_square hc
  · intro z hz ht
    have hem : ((S N).filter fun x : ℕ => coord N (x : ZMod q) = z) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hh := (mem_filter.mp hx).2
      apply ht
      rw [← hh]
      exact char_square (hh.trans_ne hz)
    unfold C
    rw [hem, card_empty, Nat.cast_zero]
  · exact C_missing hp N
  · rw [hC, ← hD, fibers_sum, fibers_sum, mu, div_mul_cancel₀ _ (by linarith : ((Adm N q).card : ℝ) ≠ 0)]
    rfl
  · intro h hh
    have hh' : 0 < (-h).val := by
      apply Nat.pos_of_ne_zero
      intro hv
      exact (neg_ne_zero.mpr hh) (by simpa [hv] using (ZMod.natCast_zmod_val (-h)).symm)
    rw [hC, ← hD, fibers_count hp N (S N) (fun x hx => by
      have := (mem_Icc.mp (mem_filter.mp hx).1).2; omega),
      fibers_count hp N (Adm N q) (fun x hx => le_trans (mem_range.mp (mem_filter.mp hx).1).le hqN),
      mu, div_pow, div_mul_eq_mul_div]
    exact he (-h).val hh' (-h).val_lt

end
end TFI
