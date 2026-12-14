import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod

/- TwoSupport -/
section

/-! The prime and power-of-two support of the signed witness and the
passage from its first two moments to a density statement. -/

namespace Lin2

open Finset Filter
open scoped Classical Topology

private lemma P_nonzero {f : ℕ → ℝ} {L n : ℕ} (h : P L f n ≠ 0) :
    ∃ i ∈ Icc 1 L, f (n - jump i) ≠ 0 :=
  exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp h).2

private lemma inner_support {W : ℕ → ℝ} {N L n : ℕ}
    (h : weighted W L (prime N) n ≠ 0) :
    ∃ p i : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ i ∧ n = p + jump i := by
  obtain ⟨i,hi,hi'⟩ := P_nonzero (mul_ne_zero_iff.mp h).2
  have he : n - jump i ≤ N ∧ Odd (n - jump i) ∧ (n - jump i).Prime := by
    by_contra hne
    apply hi'
    exact ite_eq_right hne
  exact ⟨_,i,he.2.2,he.2.1,(mem_Icc.mp hi).1,
    (Nat.sub_add_cancel (Nat.lt_of_sub_pos he.2.2.pos).le).symm⟩

private lemma jump_even (i : ℕ) : Even (jump i) :=
  even_two.pow_of_ne_zero (Nat.succ_ne_zero i)

theorem signal_support (W : ℕ → ℝ) (t : ℝ) (N L n : ℕ) (hn : signal W t N L n ≠ 0) :
    Odd n ∧ represented n := by
  by_cases hw : weighted W L (prime N) n = 0
  · rw [signal, signed, hw, mul_zero, sub_zero] at hn
    obtain ⟨i,_,hi⟩ := P_nonzero (mul_ne_zero_iff.mp hn).2
    obtain ⟨p,j,hp,ho,_,he⟩ := inner_support hi
    have hpos : 0 < n - jump i := he.symm ▸ Nat.add_pos_left hp.pos _
    have hsum : n = p + jump j + jump i := by
      rw [← he,Nat.sub_add_cancel (Nat.lt_of_sub_pos hpos).le]
    exact ⟨hsum.symm ▸ (ho.add_even (jump_even j)).add_even (jump_even i),
      p,j,i,hp,hsum⟩
  · obtain ⟨p,i,hp,ho,hi,he⟩ := inner_support hw
    refine ⟨he.symm ▸ ho.add_even (jump_even i), p,i-1,i-1,hp,?_⟩
    rw [Nat.sub_add_cancel hi, he, jump, pow_succ, mul_two, add_assoc]

private theorem mean_support (N B : ℕ) (f : ℕ → ℝ) :
    mean N B f ^ 2 ≤
      (2 / (N:ℝ) * (((Icc 1 B).filter fun n => f n ≠ 0).card:ℝ)) * mass N B f := by
  let S := (Icc 1 B).filter fun n => f n ≠ 0
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  have hfy : (∑ n ∈ S, f n) = ∑ n ∈ Icc 1 B, f n := sum_filter_ne_zero _
  have hfy2 : (∑ n ∈ S, f n ^ 2) = ∑ n ∈ Icc 1 B, f n ^ 2 :=
    sum_filter_of_ne (fun _ _ hn => fun h => hn (by rw [h]; norm_num))
  rw [hfy,hfy2] at hcs
  unfold mass mean
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq ?_
  change (2 / (N:ℝ)) ^ 2 * ((S.card:ℝ) * ∑ n ∈ Icc 1 B, f n ^ 2) =
    2 / (N:ℝ) * S.card * (2 / (N:ℝ) * ∑ n ∈ Icc 1 B, f n ^ 2)
  ring

private theorem odd_count {N : ℕ} (he : Even N) :
    ((Ioo 0 N).filter Odd).card ≤ N / 2 := by
  rw [← card_range (N / 2)]
  refine card_le_card_of_injOn (fun x => x / 2) ?_ ?_
  · intro x hx
    have hlt := (mem_Ioo.mp (mem_filter.mp hx).1).2
    have hN := Nat.even_iff.mp he
    exact mem_range.mpr (show x / 2 < N / 2 by omega)
  · intro x hx y hy hxy
    have h₁ := Nat.odd_iff.mp (mem_filter.mp hx).2
    have h₂ := Nat.odd_iff.mp (mem_filter.mp hy).2
    change x / 2 = y / 2 at hxy
    omega

private theorem bad_support_bound {W : ℕ → ℝ} {t : ℝ} {N L : ℕ} (he : Even N)
    (hN : 0 < N)
    (hbad : 3 * (((Ioo 0 N).filter Odd).filter represented).card <
      2 * ((Ioo 0 N).filter Odd).card) :
    mean N (cap N L) (signal W t N L) ^ 2 ≤
      (2/3 + 10*((2:ℝ)^L/N)) * mass N (cap N L) (signal W t N L) := by
  let S := (Icc 1 (cap N L)).filter (fun n => signal W t N L n ≠ 0)
  let A := ((Ioo 0 N).filter Odd).filter represented
  have hsub : S ⊆ A ∪ Icc N (cap N L) := by
    intro n hn
    obtain ⟨hi,hf⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    by_cases h : n < N
    · obtain ⟨ho,hr⟩ := signal_support W t N L n hf
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hl,h⟩,ho⟩,hr⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨le_of_not_gt h,hu⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Icc,cap] at hc
  have ha : 3*A.card ≤ N := by
    change 3 * A.card < _ at hbad
    have := odd_count he
    omega
  have hcount : 3*S.card ≤ N + 15*2^L := by
    have hpos : 0 < (2:ℕ)^L := by positivity
    omega
  have hc' : 3*(S.card:ℝ) ≤ (N:ℝ)+15*2^L := by exact_mod_cast hcount
  have hscale : 2/(N:ℝ) * S.card ≤ 2/3 + 10*((2:ℝ)^L/N) := by
    have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
    field_simp
    linarith
  refine (mean_support N (cap N L) (signal W t N L)).trans
    (mul_le_mul_of_nonneg_right hscale ?_)
  unfold mass mean
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

theorem support_limit {W : ℕ → ℝ} {t μ b : ℝ} {L : ℕ → ℕ} (hb : b < 3/2 * μ^2)
    (hL : Tendsto (fun N : ℕ => (2:ℝ)^(L N) / N) atTop (𝓝 0))
    (hm : Tendsto (fun N => mean N (cap N (L N)) (signal W t N (L N))) atTop (𝓝 μ))
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      mass N (cap N (L N)) (signal W t N (L N)) ≤ b + ε) :
    ∃ T : ℕ, ∀ N ≥ T, Even N → let U := (Ioo 0 N).filter Odd;
                                 2 * U.card ≤ 3 * (U.filter represented).card := by
  let ε := (3/2 * μ^2 - b) / 2
  have he : 0 < ε := by unfold ε; linarith
  have he' : (2/3 + 10*0)*(b+ε) < μ^2 := by unfold ε; linarith
  have hl := ((tendsto_const_nhds (x := (2:ℝ)/3)).add
    (hL.const_mul 10)).mul_const (b+ε)
  have hsep := hl.eventually_lt (hm.pow 2) he'
  apply eventually_atTop.mp
  filter_upwards [hsep,hs ε he,eventually_gt_atTop (0:ℕ)] with N hsepN hsN hN
  intro hEven
  dsimp only
  by_contra! hbad
  exact hsepN.not_ge ((bad_support_bound (W := W) (t := t) (L := L N) hEven hN hbad).trans
    (mul_le_mul_of_nonneg_left hsN (by positivity)))

end Lin2

end
