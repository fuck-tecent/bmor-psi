import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15Base

noncomputable section

namespace M69c.Psi15

open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF
open ChebyshevRangeA94d ChebyshevRangeA94d.PsiLogGrid ChebyshevRangeA94d.PsiHybrid
open ChebyshevRangeA94d.PsiAffine ChebyshevRangeA94d.PsiVariantWalk
open scoped Classical

/-! ## Histogram hB5, bankSlice5, low-range equality with Psi14, and high sieve words -/

noncomputable def hB5 (t : ℕ) : ℕ := occ (atoms pCap5) Psi14.tg t

noncomputable def bankSlice5 (t len : ℕ) : ℕ :=
  pack 16 len (fun i => hB5 (t + i))

theorem p6e_fits5 {lo hi : ℕ} (hlo : 1 ≤ lo) (hhi : hi ≤ pCap5) (k : ℕ) :
    occ (roughRange 562 lo hi) Psi14.tg k < 64 := by
  have hsub : roughRange 562 lo hi ⊆ atoms pCap5 := by
    intro a ha
    rw [Psi14.p6e_mem] at ha
    rw [mem_atoms]
    exact ⟨by omega, ha.2.1.trans hhi, ha.2.2⟩
  exact (Psi14.p6e_occ_le hsub k).trans_lt (tg_fiber_ext k)

theorem readsB5 : Psi14.Reads bankSlice5 hB5 := by
  refine ⟨fun _ _ => rfl, fun t => ?_⟩
  exact (tg_fiber_ext t).trans (by norm_num)

theorem hB5_low {t : ℕ} (h1 : t < TA) : hB5 t = 0 := by
  unfold hB5
  apply Psi14.p6f_occ_zero
  intro a ha
  obtain ⟨ha1, ha2, _⟩ := atoms_bounds ha
  have hta : TA + 1 ≤ Psi14.tg 563 := by decide
  have hm := tg_bound_ext (by decide : 385 ≤ 563) (by decide : 563 ≤ 3400000000)
  have hma := tg_bound_ext (by omega) (ha2.trans (by decide : pCap5 ≤ 3400000000))
  have hl : Real.log (563 : ℝ) ≤ Real.log (a : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast ha1)
  have hS : (Psi14.S' : ℝ) = 16777216 := by norm_num [Psi14.S']
  rw [hS] at hm hma
  have htg_le : Psi14.tg 563 ≤ Psi14.tg a + 1 := by
    by_contra hc
    have hc1 : Psi14.tg a + 1 + 1 ≤ Psi14.tg 563 := by omega
    have hc2 : (Psi14.tg a : ℝ) + 2 ≤ (Psi14.tg 563 : ℝ) := by exact_mod_cast hc1
    nlinarith only [hm.1, hma.2, hl, hc2]
  omega

theorem tg_weak_mono_ext {a b : ℕ} (ha : 385 ≤ a) (hab : a ≤ b) (hb : b ≤ 3400000000) :
    Psi14.tg a ≤ Psi14.tg b + 1 := by
  have t1 := (tg_bound_ext ha (hab.trans hb)).1
  have t2 := (tg_bound_ext (ha.trans hab) hb).2
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hl : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log ha0 (by exact_mod_cast hab)
  have hS : (Psi14.S' : ℝ) = 16777216 := by norm_num [Psi14.S']
  rw [hS] at t1 t2
  have hm := mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 16777216)
  by_contra hc
  have hgt : (Psi14.tg b : ℝ) + 2 ≤ (Psi14.tg a : ℝ) := by exact_mod_cast (by omega : Psi14.tg b + 2 ≤ Psi14.tg a)
  linarith only [t1, t2, hm, hgt]

theorem hB5_eq_hB_low {t : ℕ} (ht : t < 357268060) : hB5 t = Psi14.hB t := by
  unfold hB5 Psi14.hB occ
  refine congrArg Finset.card ?_
  ext a
  simp only [mem_filter]
  constructor <;> rintro ⟨ha, htg⟩
  · refine ⟨?_, htg⟩
    rw [mem_atoms] at ha ⊢
    refine ⟨ha.1, ?_, ha.2.2⟩
    by_contra hgt
    have hlo : 1774190592 ≤ a := by
      have : 1774190592 ≤ Psi14.pCap4 := by decide
      omega
    have hm := tg_weak_mono_ext (by decide) hlo (ha.2.1.trans (by decide : pCap5 ≤ 3400000000))
    have htg_w : Psi14.tg 1774190592 = 357297828 := by decide
    omega
  · refine ⟨?_, htg⟩
    exact atoms_mono (by decide : Psi14.pCap4 ≤ pCap5) ha

theorem bankSlice5_eq_low {t len : ℕ} (h : t + len ≤ 357268060) :
    bankSlice5 t len = Psi14.bankSlice t len := by
  rw [bankSlice5, Psi14.bankSlice_spec]
  apply pack_congr
  intro i hi
  exact hB5_eq_hB_low (by omega)

theorem cutF5_eq_low : Psi14.cutF hB5 0 TP = Psi14.cutF Psi14.hB 0 TP := by
  funext t
  unfold Psi14.cutF
  split_ifs with h
  · exact hB5_eq_hB_low (lt_of_lt_of_le h.2 (by decide : TP ≤ 357268060))
  · rfl

theorem readsQ5 : Psi14.Reads Psi14.slQ (Psi14.cv (Psi14.cutF hB5 0 TP) (Psi14.cutF hB5 0 TP)) := by
  rw [cutF5_eq_low]
  exact Psi14.readsQL

/-! ## High sieve words 563 .. 1057 -/

def jv5 (a : ℕ) : ℕ :=
  cond (Nat.ble (Nat.add a WORD) pCap5) 1048576 (cond (Nat.ble pCap5 a) 0 (Psi14.jcap (Nat.pred (Nat.sub pCap5 a))))

noncomputable def wbits5 (a : ℕ) : ℕ := Nat.land (W11bPairs.sieve a) (Psi14.lowMask (jv5 a))

noncomputable def leafW5 (w : ℕ) : ℕ × ℕ :=
  let a := Nat.mul WORD w
  Psi14.tree (Psi14.leafH (wbits5 a) a) 5 0

theorem p6c_wbits5 {a J : ℕ} (ha : a % 6 = 0) :
    (wbits5 a).testBit J = true ↔ J < 1048576 ∧ Rough 562 (a + 3 * J + 1 + J % 2) ∧ J < jv5 a := by
  have hs := W11bPairs.sieve_spec (a := a) (j := J) ha
  show ((W11bPairs.sieve a) &&& ((1 <<< jv5 a) - 1)).testBit J = true ↔ _
  rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, hs, decide_eq_true_eq]
  exact and_assoc

theorem p6c_quad_lin_ext {n : ℕ} (h26 : 67108864 ≤ n) (hcap : n ≤ 3400000000) :
    196608 * Psi14.quad71 n ≤ Psi14.lin72 n := by
  have hpos : 0 < n := by omega
  have hN : n * n ≤ 3400000000 * 3400000000 := Nat.mul_le_mul hcap hcap
  have hq : Psi14.quad71 n * (n * n) ≤ 2361183241434822606848 + (n * n - 1) := by
    show (2361183241434822606848 + (n * n - 1)) / (n * n) * (n * n) ≤ 2361183241434822606848 + (n * n - 1)
    exact Nat.div_mul_le_self _ _
  have hQ : Psi14.quad71 n * n * 67108864 ≤ Psi14.quad71 n * n * n := Nat.mul_le_mul_left _ h26
  have e1 := Nat.mul_assoc (Psi14.quad71 n) n n
  have e2 := Nat.mul_assoc 196608 (Psi14.quad71 n) n
  show 196608 * Psi14.quad71 n ≤ 4722366482869645213696 / n
  rw [Nat.le_div_iff_mul_le hpos]
  omega

theorem p6c_flag5 {w p j n0 : ℕ} (hp : p < 32) (hn0 : 3145728 * w + 98304 * p + 1 = n0) (hj : j < 32768) :
    ((W11bHighBank.quickSlice (wbits5 (3145728 * w)) 1 (32768 * p) 32768).testBit j = true ↔
      Rough 562 (n0 + (3 * j + j % 2)) ∧ n0 + (3 * j + j % 2) ≤ pCap5) := by
  have hJ : 32768 * p + j < 1048576 := by omega
  rw [Psi14.p6c_slice_bit, Bool.and_eq_true, decide_eq_true_eq,
    p6c_wbits5 (a := 3145728 * w) (J := 32768 * p + j) (by omega)]
  unfold jv5
  rw [Psi14.p6c_jv_gen (C := pCap5) (a := 3145728 * w) hJ,
    show 3145728 * w + 3 * (32768 * p + j) + 1 + (32768 * p + j) % 2 = n0 + (3 * j + j % 2) by omega]
  constructor
  · rintro ⟨⟨_, hR, hC⟩, _⟩; exact ⟨hR, hC⟩
  · rintro ⟨hR, hC⟩; exact ⟨⟨hJ, hR, hC⟩, hj⟩

theorem leafH5_ok {w p : ℕ} (h1 : 563 ≤ w) (h2 : w ≤ 1057) (hp : p < 32) :
    Psi14.IsBank (min (WORD * w + 98304 * p) pCap5) (min (WORD * w + 98304 * (p + 1)) pCap5)
        (Psi14.leafH (wbits5 (WORD * w)) (WORD * w) p).2 (Psi14.leafH (wbits5 (WORD * w)) (WORD * w) p).1 ∧
      (Psi14.leafH (wbits5 (WORD * w)) (WORD * w) p).2 = Psi14.tg (WORD * w + 98304 * p + 1) := by
  have hleaf1 : (Psi14.leafH (wbits5 (3145728 * w)) (3145728 * w) p).1 =
      Psi14.pageH (W11bHighBank.quickSlice (wbits5 (3145728 * w)) 1 (32768 * p) 32768)
        (Psi14.c0 (3145728 * w + 98304 * p + 1)) (Psi14.lin72 (3145728 * w + 98304 * p + 1))
        (Psi14.quad71 (3145728 * w + 98304 * p + 1)) := rfl
  have hleaf2 : (Psi14.leafH (wbits5 (3145728 * w)) (3145728 * w) p).2 =
      Psi14.base72 (3145728 * w + 98304 * p + 1) >>> 48 := rfl
  show Psi14.IsBank (min (3145728 * w + 98304 * p) pCap5) (min (3145728 * w + 98304 * (p + 1)) pCap5) _ _ ∧ _
  rw [hleaf1, hleaf2]
  clear hleaf1 hleaf2
  unfold Psi14.IsBank
  generalize hn0 : 3145728 * w + 98304 * p + 1 = n0
  have hw_lo : 563 ≤ w := h1
  have hw_hi : w ≤ 1057 := h2
  have hn0_lo : 67108864 ≤ n0 := by omega
  have hn0_hi : n0 ≤ 3400000000 := by
    have : 3145728 * 1057 + 98304 * 32 + 1 ≤ 3400000000 := by decide
    omega
  have hk : n0 = 98304 * (32 * w + p) + 1 := by omega
  have hps : ∀ u, u < 98304 → Psi14.pageStart (n0 + u) = n0 := by
    intro u hu; rw [hk]; exact Psi14.pageStart_high (by omega) hu
  have hps0 : Psi14.pageStart n0 = n0 := hps 0 (by norm_num)
  rw [← Psi14.tg_start hps0]
  have hc0 := Psi14.p6c_c0 n0
  have hlin := Psi14.p6c_lin hn0_lo
  have hql := p6c_quad_lin_ext hn0_lo hn0_hi
  have htag : ∀ j, j < 32768 → Psi14.tg (n0 + (3 * j + j % 2)) = Psi14.tg n0 +
      (Psi14.c0 n0 + Psi14.lin72 n0 * (3 * j + j % 2) -
        Psi14.quad71 n0 * ((3 * j + j % 2) * (3 * j + j % 2))) >>> 48 :=
    fun j hj => Psi14.tg_in_page hps0 (hps _ (by omega)) (Psi14.p6c_hq hql hj)
  have hset : roughRange 562 (min (3145728 * w + 98304 * p) pCap5)
      (min (3145728 * w + 98304 * (p + 1)) pCap5) =
      ((range 32768).filter (fun j =>
        (W11bHighBank.quickSlice (wbits5 (3145728 * w)) 1 (32768 * p) 32768).testBit j = true)).image
        (fun j => n0 + (3 * j + j % 2)) := by
    ext n
    simp only [roughRange, mem_filter, mem_Ioc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hR⟩
      obtain ⟨m2, m3⟩ := Psi14.p6c_rough6 hR
      obtain ⟨hj, e, hC, _⟩ := Psi14.p6c_idx hn0 hlo hhi m2 m3
      exact ⟨(n - n0) / 3, ⟨hj, (p6c_flag5 hp hn0 hj).mpr (by rw [e]; exact ⟨hR, hC⟩)⟩, e⟩
    · rintro ⟨j, ⟨hj, hb⟩, rfl⟩
      obtain ⟨hR, hC⟩ := (p6c_flag5 hp hn0 hj).mp hb
      exact ⟨Psi14.p6c_idx' hn0 hj hC, hR⟩
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · rw [Psi14.pageH_spec (Psi14.p6c_slice_lt (wbits5 (3145728 * w)) p) hc0 hlin hql, hset]
    unfold atomCode
    rw [sum_image (fun x _ y _ (h : n0 + (3 * x + x % 2) = n0 + (3 * y + y % 2)) => by omega)]
    apply sum_congr rfl; intro j hj
    have hj' := mem_range.mp (mem_filter.mp hj).1
    show 2 ^ (16 * ((Psi14.c0 n0 + Psi14.lin72 n0 * (3 * j + j % 2) -
        Psi14.quad71 n0 * ((3 * j + j % 2) * (3 * j + j % 2))) >>> 48)) =
      2 ^ (16 * (Psi14.tg (n0 + (3 * j + j % 2)) - Psi14.tg n0))
    rw [htag j hj', Nat.add_sub_cancel_left]
  · intro n hn
    rw [hset] at hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    rw [htag j (mem_range.mp (mem_filter.mp hj).1)]
    exact Nat.le_add_right _ _

theorem p6c_tgmono5 {w j : ℕ} (h1 : 563 ≤ w) (h2 : w ≤ 1057) (hj : j + 1 < 32) :
    Psi14.tg (3145728 * w + 98304 * j + 1) < Psi14.tg (3145728 * w + 98304 * (j + 1) + 1) := by
  have a1 : 385 ≤ 3145728 * w + 98304 * j + 1 := by omega
  have a2 : 3145728 * w + 98304 * j + 1 < 3145728 * w + 98304 * (j + 1) + 1 := by omega
  have b2 : 3145728 * w + 98304 * (j + 1) + 1 ≤ 3400000000 := by
    have hm : 3145728 * 1057 + 98304 * 32 + 1 ≤ 3400000000 := by decide
    have hw : 3145728 * w ≤ 3145728 * 1057 := Nat.mul_le_mul_left 3145728 h2
    have hj32 : 98304 * (j + 1) ≤ 98304 * 32 := Nat.mul_le_mul_left 98304 hj.le
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add hw hj32) 1) hm
  have hdiff : 3145728 * w + 98304 * (j + 1) + 1 - (3145728 * w + 98304 * j + 1) = 98304 := by omega
  have hnum : 33 * 3400000000 ≤ 98304 * 536870912 := by decide
  have hgap : 33 * (3145728 * w + 98304 * (j + 1) + 1) ≤
      (3145728 * w + 98304 * (j + 1) + 1 - (3145728 * w + 98304 * j + 1)) * 536870912 := by
    rw [hdiff]
    exact le_trans (Nat.mul_le_mul_left 33 b2) hnum
  exact p6a_strict_ext a1 a2 b2 hgap

theorem leafW5_ok {w : ℕ} (h1 : 563 ≤ w) (h2 : w ≤ 1057) :
    Psi14.IsBank (min (WORD * w) pCap5) (min (WORD * (w + 1)) pCap5) (leafW5 w).2 (leafW5 w).1 ∧
      (leafW5 w).2 = Psi14.tg (WORD * w + 1) := by
  have hbs : ∀ j, j + 1 < 32 → (Psi14.leafH (wbits5 (WORD * w)) (WORD * w) j).2 ≤
      (Psi14.leafH (wbits5 (WORD * w)) (WORD * w) (j + 1)).2 := by
    intro j hj
    rw [(leafH5_ok h1 h2 (show j < 32 by omega)).2, (leafH5_ok h1 h2 hj).2]
    exact Nat.le_of_lt (p6c_tgmono5 h1 h2 hj)
  obtain ⟨k1, k2⟩ := Psi14.tree_spec (leaf := Psi14.leafH (wbits5 (WORD * w)) (WORD * w))
    (cp := fun p => min (3145728 * w + 98304 * p) pCap5) 5 0
    (fun j _ _ => Psi14.p6c_cp_mono pCap5 (3145728 * w) j)
    (fun j _ hj => hbs j (by omega))
    (fun j _ hj => (leafH5_ok h1 h2 (by omega)).1)
  have e1 : 3145728 * w + 98304 * (0 * 2 ^ 5) = WORD * w := by show 3145728 * w + 98304 * (0 * 2 ^ 5) = 3145728 * w; omega
  have e2 : 3145728 * w + 98304 * ((0 + 1) * 2 ^ 5) = WORD * (w + 1) := by show 3145728 * w + 98304 * ((0 + 1) * 2 ^ 5) = 3145728 * (w + 1); omega
  rw [e1, e2] at k1
  refine ⟨k1, ?_⟩
  have e0 := (leafH5_ok h1 h2 (show 0 < 32 by norm_num)).2
  show (Psi14.tree (Psi14.leafH (wbits5 (WORD * w)) (WORD * w)) 5 0).2 = Psi14.tg (WORD * w + 1)
  rw [k2, Nat.zero_mul, e0, Nat.mul_zero, Nat.add_zero]

/-! ## Word units, bankPart correctness, catP and quickSlice for bankSlice5 -/

def p6f_unit5 (lo hi : ℕ) (J : ℕ × ℕ) : Prop :=
  384 ≤ lo ∧ lo < hi ∧ hi ≤ pCap5 ∧ Psi14.IsBank lo hi J.2 J.1 ∧ J.2 ≤ Psi14.tg (lo + 1) ∧
    Psi14.tg (lo + 1) ≤ J.2 + 1 ∧ (hi = pCap5 ∨ 33 * (hi + 1) ≤ (hi - lo) * 536870912)

theorem p6f_jn5 {u r : ℕ × ℕ} {lo mid hi : ℕ} (hu : p6f_unit5 lo mid u) (hr : p6f_unit5 mid hi r) :
    p6f_unit5 lo hi (Psi14.jn u r) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hu
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hr
  have hcap : pCap5 ≤ 3400000000 := by decide
  have hg : 33 * (mid + 1) ≤ (mid - lo) * 536870912 := by
    rcases a7 with h | h
    · omega
    · exact h
  have hst : Psi14.tg (lo + 1) < Psi14.tg (mid + 1) := by
    refine p6a_strict_ext (by omega) (by omega) (by omega) ?_
    have e : mid + 1 - (lo + 1) = mid - lo := by omega
    rw [e]; exact hg
  have hb : u.2 ≤ r.2 := by omega
  unfold p6f_unit5
  refine ⟨a1, by omega, b3, ?_, a5, a6, ?_⟩
  · show Psi14.IsBank lo hi u.2 (u.1 + r.1 <<< (16 * (r.2 - u.2)))
    exact Psi14.isBank_join a4 b4 (by omega) (by omega) hb
  · rcases b7 with h | h
    · exact Or.inl h
    · exact Or.inr (le_trans h (Nat.mul_le_mul_right _ (by omega)))

theorem p6f_word5 (w lo hi : ℕ)
    (h : 563 ≤ w ∧ w ≤ 1057 ∧ lo = WORD * w ∧ lo < hi ∧ hi ≤ pCap5 ∧
      (hi = WORD * (w + 1) ∨ (hi = pCap5 ∧ pCap5 ≤ WORD * (w + 1)))) :
    p6f_unit5 lo hi (leafW5 w) := by
  obtain ⟨hw1, hw2, rfl, hlt, hle, hor⟩ := h
  obtain ⟨hA, hB⟩ := leafW5_ok hw1 hw2
  have h2 : WORD * w < pCap5 := Nat.lt_of_lt_of_le hlt hle
  have c1 : min (WORD * w) pCap5 = WORD * w := Nat.min_eq_left h2.le
  have hmin : min (WORD * (w + 1)) pCap5 = hi := by
    rcases hor with h | ⟨h, h'⟩
    · rw [← h]; exact Nat.min_eq_left hle
    · rw [h]; exact Nat.min_eq_right h'
  rw [c1, hmin] at hA
  have hgap : hi = pCap5 ∨ 33 * (hi + 1) ≤ (hi - WORD * w) * 536870912 := by
    rcases hor with h | ⟨h, _⟩
    · exact Or.inr (by
        have hwm : WORD * w ≤ WORD * 1057 := Nat.mul_le_mul_left WORD hw2
        have hcap : WORD * 1057 ≤ 3400000000 := by decide
        have heq : WORD * (w + 1) - WORD * w = 3145728 := by change 3145728 * (w + 1) - 3145728 * w = 3145728; omega
        have hnum : 33 * (3400000000 + 3145729) ≤ 3145728 * 536870912 := by decide
        have hbd : 33 * (WORD * (w + 1) + 1) ≤ 3145728 * 536870912 := by
          change 33 * (3145728 * (w + 1) + 1) ≤ _
          have : 3145728 * (w + 1) + 1 ≤ 3400000000 + 3145729 := by
            have : 3145728 * w ≤ 3400000000 := le_trans hwm hcap
            change 3145728 * w + 3145728 + 1 ≤ 3400000000 + 3145729
            omega
          exact le_trans (Nat.mul_le_mul_left 33 this) hnum
        rw [h, heq]; exact hbd)
    · exact Or.inl h
  exact ⟨Nat.le_trans (by decide : 384 ≤ WORD * 563) (Nat.mul_le_mul_left WORD hw1), hlt, hle, hA, by omega, by omega, hgap⟩

theorem p6f_digit_pos5 {lo hi base x : ℕ} (h : Psi14.IsBank lo hi base x) (hlo : 1 ≤ lo) (hhi : hi ≤ pCap5)
    {y : ℕ} (hy : y ∈ roughRange 562 lo hi) : 1 ≤ digit x 16 (Psi14.tg y - base) := by
  obtain ⟨hx, hb⟩ := h
  have hfits : Fits 16 (hi - lo) (fun _ => 0) := fun _ _ => by norm_num
  have hdig : digit x 16 (Psi14.tg y - base) = occ (roughRange 562 lo hi) Psi14.tg (Psi14.tg y) := by
    rw [hx, atom_digit]
    · have hf : ((roughRange 562 lo hi).filter (fun a => Psi14.tg a - base = Psi14.tg y - base)).card =
          occ (roughRange 562 lo hi) Psi14.tg (base + (Psi14.tg y - base)) := by
        unfold occ; congr 1; apply filter_congr; intro a ha; have := hb a ha; constructor <;> intro h' <;> omega
      have hby := hb y hy
      rw [hf, show base + (Psi14.tg y - base) = Psi14.tg y by omega]
    · intro j
      have hf : ((roughRange 562 lo hi).filter (fun a => Psi14.tg a - base = j)).card =
          occ (roughRange 562 lo hi) Psi14.tg (base + j) := by
        unfold occ; congr 1; apply filter_congr; intro a ha; have := hb a ha; constructor <;> intro h' <;> omega
      rw [hf]
      exact (p6e_fits5 hlo hhi _).trans (by norm_num)
  rw [hdig]
  unfold occ
  exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, rfl⟩⟩)

theorem p6f_ge5 {J : ℕ × ℕ} {lo hi a : ℕ} (hJ : p6f_unit5 lo hi J)
    (h : Nat.beq (Nat.land J.1 (Psi14.lowMask (Nat.mul 16 (Nat.sub a J.2)))) 0 = true) :
    ∀ y ∈ roughRange 562 lo hi, a ≤ Psi14.tg y := by
  obtain ⟨h1, _, h3, hI, _⟩ := hJ
  have h0 : J.1 &&& Psi14.lowMask (16 * (a - J.2)) = 0 := Nat.eq_of_beq_eq_true h
  intro y hy
  by_contra hc
  have hd := p6f_digit_pos5 hI (by omega) h3 hy
  obtain ⟨_, hb⟩ := hI
  have hby := hb y hy
  have hz : digit J.1 16 (Psi14.tg y - J.2) = 0 :=
    Psi14.p6f_digit_zero (fun t ht => Psi14.p6f_bit_low h0 (by omega))
  omega

theorem p6f_le5 {J : ℕ × ℕ} {lo hi b : ℕ} (hJ : p6f_unit5 lo hi J)
    (h : Nat.beq (Nat.shiftRight J.1 (Nat.mul 16 (Nat.sub (Nat.succ b) J.2))) 0 = true) :
    (∀ y ∈ roughRange 562 lo hi, Psi14.tg y ≤ b) ∧
      W11bHighBank.quickSlice J.1 16 (Nat.sub b J.2) 1 = occ (roughRange 562 lo hi) Psi14.tg b := by
  obtain ⟨h1, _, h3, hI, _⟩ := hJ
  have h0 : J.1 >>> (16 * (b + 1 - J.2)) = 0 := Nat.eq_of_beq_eq_true h
  obtain ⟨hx, hbase⟩ := hI
  have hle : ∀ y ∈ roughRange 562 lo hi, Psi14.tg y ≤ b := by
    intro y hy
    by_contra hc
    have hd := p6f_digit_pos5 ⟨hx, hbase⟩ (by omega) h3 hy
    have hby := hbase y hy
    have hz : digit J.1 16 (Psi14.tg y - J.2) = 0 :=
      Psi14.p6f_digit_zero (fun t ht => Psi14.p6f_bit_high h0 (by omega))
    omega
  refine ⟨hle, ?_⟩
  have hs : W11bHighBank.quickSlice J.1 16 (b - J.2) 1 = digit J.1 16 (b - J.2) := by
    rw [W11bHighBank.quickSlice_eq]; unfold digitPage digit; rw [Nat.mul_one]
  have hdig : ∀ i, digit J.1 16 i = occ (roughRange 562 lo hi) Psi14.tg (J.2 + i) := by
    intro i
    rw [hx, atom_digit]
    · unfold occ; congr 1; apply filter_congr; intro a ha; have := hbase a ha; constructor <;> intro h' <;> omega
    · intro j
      have hf : ((roughRange 562 lo hi).filter (fun a => Psi14.tg a - J.2 = j)).card =
          occ (roughRange 562 lo hi) Psi14.tg (J.2 + j) := by
        unfold occ; congr 1; apply filter_congr; intro a ha; have := hbase a ha; constructor <;> intro h' <;> omega
      rw [hf]; exact (p6e_fits5 (by omega) h3 _).trans (by norm_num)
  change W11bHighBank.quickSlice J.1 16 (b - J.2) 1 = occ (roughRange 562 lo hi) Psi14.tg b
  rw [hs, hdig]
  by_cases hbb : J.2 ≤ b
  · rw [show J.2 + (b - J.2) = b by omega]
  · rw [Psi14.p6f_occ_zero (fun y hy he => by have := hle y hy; omega),
        Psi14.p6f_occ_zero (fun y hy he => by have := hbase y hy; omega)]

def p6f_below5 (lo a c : ℕ) : Prop :=
  (∀ x ∈ roughRange 562 384 lo, Psi14.tg x ≤ a) ∧ occ (roughRange 562 384 lo) Psi14.tg a = c

def p6f_above5 (hi b : ℕ) : Prop := ∀ x ∈ roughRange 562 hi pCap5, b ≤ Psi14.tg x

theorem p6f_top5 (hi b : ℕ) (h : pCap5 ≤ hi) : p6f_above5 hi b := by
  intro x hx; have := Psi14.p6e_mem.mp hx; omega

theorem p6f_below5_start {J : ℕ × ℕ} {lo hi a : ℕ} (hJ : p6f_unit5 lo hi J)
    (h : Nat.blt (Nat.succ (Psi14.tg lo)) a = true) : p6f_below5 lo a 0 := by
  obtain ⟨_, h2, h3, _⟩ := hJ
  have hcap : pCap5 ≤ 3400000000 := by decide
  have h' : Psi14.tg lo + 1 < a := by rw [Nat.blt_eq] at h; exact h
  have hx : ∀ x ∈ roughRange 562 384 lo, Psi14.tg x < a := by
    intro x hx
    rw [Psi14.p6e_mem] at hx
    have hm := tg_weak_mono_ext (by omega) hx.2.1 (by omega)
    omega
  exact ⟨fun x hx' => Nat.le_of_lt (hx x hx'), Psi14.p6f_occ_zero (fun x hx' he => by have := hx x hx'; omega)⟩

theorem p6f_below5_step {J : ℕ × ℕ} {lo hi a b cin : ℕ} (hJ : p6f_unit5 lo hi J) (hB : p6f_below5 lo a cin)
    (h : Nat.beq (Nat.shiftRight J.1 (Nat.mul 16 (Nat.sub (Nat.succ b) J.2))) 0 = true) (hab : a < b) :
    p6f_below5 hi b (W11bHighBank.quickSlice J.1 16 (Nat.sub b J.2) 1) := by
  obtain ⟨hle, hcy⟩ := p6f_le5 hJ h
  obtain ⟨h1, h2, _⟩ := hJ
  obtain ⟨hB1, _⟩ := hB
  obtain ⟨hs, _⟩ := Psi14.p6e_split (lo := 384) (mid := lo) (hi := hi) h1 h2.le
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [hs, mem_union] at hx
    rcases hx with hx | hx
    · have := hB1 x hx; omega
    · exact hle x hx
  · have e : occ (roughRange 562 384 lo) Psi14.tg b = 0 :=
      Psi14.p6f_occ_zero (fun x hx he => by have := hB1 x hx; omega)
    rw [hcy, Psi14.p6e_occ_split (lo := 384) (mid := lo) (hi := hi) h1 h2.le b, e, Nat.zero_add]

theorem p6f_occ3_5 {lo hi : ℕ} (h1 : 384 ≤ lo) (h2 : lo ≤ hi) (h3 : hi ≤ pCap5) (t : ℕ) :
    occ (atoms pCap5) Psi14.tg t = occ (roughRange 562 384 lo) Psi14.tg t +
      occ (roughRange 562 lo hi) Psi14.tg t + occ (roughRange 562 hi pCap5) Psi14.tg t := by
  have ha : roughRange 562 384 pCap5 = atoms pCap5 := by
    ext a
    rw [Psi14.p6e_mem, mem_atoms]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      have hn : ¬ a ≤ 384 := by
        intro hc
        have hd : ∃ p, Nat.Prime p ∧ p ≤ 562 ∧ p ∣ a := by
          rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
          · exact ⟨2, Nat.prime_two, by decide, by decide⟩
          · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
            exact ⟨p, hp, (Nat.le_of_dvd (by omega) hdvd).trans (by omega), hdvd⟩
        obtain ⟨p, hp, hle, hdvd⟩ := hd
        exact absurd (h3 p hp hdvd) (by omega)
      exact ⟨by omega, h2, h3⟩
  rw [← ha, Psi14.p6e_occ_split (lo := 384) (mid := lo) (hi := pCap5) h1 (h2.trans h3) t,
    Psi14.p6e_occ_split (lo := lo) (mid := hi) (hi := pCap5) h2 h3 t, Nat.add_assoc]

theorem p6f_part5_eq {J : ℕ × ℕ} {lo hi a n b cin X : ℕ} (hJ : p6f_unit5 lo hi J) (hB : p6f_below5 lo a cin)
    (hA : p6f_above5 hi b) (hX : X = Nat.add (Psi14.cutSeg J.1 J.2 a n) cin) (hn : b = a + n ∧ 1 ≤ n) :
    X = bankSlice5 a n := by
  obtain ⟨h1, h2, h3, hI, _⟩ := hJ
  obtain ⟨hB1, hB2⟩ := hB
  obtain ⟨hb, hn1⟩ := hn
  have hc : Psi14.cutSeg J.1 J.2 a n = pack 16 n (fun i => occ (roughRange 562 lo hi) Psi14.tg (a + i)) := by
    obtain ⟨hx, hbase⟩ := hI
    have hdig : ∀ s m, W11bHighBank.quickSlice J.1 16 s m =
        pack 16 m (fun i => occ (roughRange 562 lo hi) Psi14.tg (J.2 + (s + i))) := by
      intro s m
      rw [W11bHighBank.quickSlice_eq, page_pack J.1 16 s m (by norm_num)]
      apply pack_congr; intro i _
      rw [hx, atom_digit]
      · exact congrArg Finset.card (filter_congr fun q hq => by have := hbase q hq; omega)
      · intro j
        have hf : ((roughRange 562 lo hi).filter (fun q => Psi14.tg q - J.2 = j)).card =
            occ (roughRange 562 lo hi) Psi14.tg (J.2 + j) :=
          congrArg Finset.card (filter_congr fun q hq => by have := hbase q hq; omega)
        rw [hf]; exact (p6e_fits5 (by omega) h3 _).trans (by norm_num)
    by_cases hbt : J.2 ≤ a
    · unfold Psi14.cutSeg
      rw [Nat.ble_eq_true_of_le hbt, Bool.cond_true]
      show W11bHighBank.quickSlice J.1 16 (a - J.2) n = _
      rw [hdig]
      apply pack_congr; intro i _
      rw [show J.2 + (a - J.2 + i) = a + i by omega]
    · unfold Psi14.cutSeg
      rw [Psi14.p6c_ble_false (Nat.lt_of_not_le hbt), Bool.cond_false]
      by_cases hlt : a + n ≤ J.2
      · have ez : a + n - J.2 = 0 := by omega
        show (W11bHighBank.quickSlice J.1 16 0 (a + n - J.2)) <<< (16 * (J.2 - a)) = _
        rw [ez, W11bHighBank.quickSlice_eq, page_pack _ _ _ _ (by norm_num)]
        simp only [pack, range_zero, sum_empty, Nat.zero_shiftLeft]
        exact (Psi14.p6e_pack_zero (fun i hi => Psi14.p6f_occ_zero (fun q hq he => by have := hbase q hq; omega))).symm
      · have e2 : ∀ m, J.1 &&& Psi14.lowMask (16 * m) = W11bHighBank.quickSlice J.1 16 0 m := by
          intro m
          show J.1 &&& Psi14.lowMask (16 * m) = (J.1 >>> (16 * 0)) &&& Psi14.lowMask (16 * m)
          rw [Nat.mul_zero, Nat.shiftRight_zero]
        obtain ⟨m, hm⟩ : ∃ m, m = a + n - J.2 := ⟨_, rfl⟩
        obtain ⟨k, hk⟩ : ∃ k, k = J.2 - a := ⟨_, rfl⟩
        change (J.1 &&& Psi14.lowMask (16 * (a + n - J.2))) <<< (16 * (J.2 - a)) = _
        rw [← hm, ← hk, e2, hdig]
        have hlen : n = k + m := by omega
        have hz := Psi14.p6e_pack_zero (n := k) (f := fun i => occ (roughRange 562 lo hi) Psi14.tg (a + i))
          (fun i hi => Psi14.p6f_occ_zero (fun q hq he => by have := hbase q hq; omega))
        rw [hlen, pack_cat 16 k m, hz, Nat.zero_add]
        refine congrArg (fun z => z <<< (16 * k)) ?_
        apply pack_congr; intro i _
        rw [show J.2 + (0 + i) = a + (k + i) by omega]
  have e_pack : pack 16 n (fun i => hB5 (a + i)) =
      pack 16 n (fun i => occ (roughRange 562 lo hi) Psi14.tg (a + i) + (if i = 0 then cin else 0)) := by
    apply pack_congr; intro i hin
    show occ (atoms pCap5) Psi14.tg (a + i) =
      occ (roughRange 562 lo hi) Psi14.tg (a + i) + (if i = 0 then cin else 0)
    have ez : occ (roughRange 562 hi pCap5) Psi14.tg (a + i) = 0 :=
      Psi14.p6f_occ_zero (fun x hx he => by have := hA x hx; omega)
    rw [p6f_occ3_5 (by omega) h2.le h3 (a + i), ez]
    by_cases hi0 : i = 0
    · rw [Psi14.p5a_if_pos hi0, show a + i = a by omega, hB2]; omega
    · have ey : occ (roughRange 562 384 lo) Psi14.tg (a + i) = 0 :=
        Psi14.p6f_occ_zero (fun x hx he => by have := hB1 x hx; omega)
      rw [Psi14.p5a_if_neg hi0, ey]; omega
  have e2 := pack_add 16 n (fun i => occ (roughRange 562 lo hi) Psi14.tg (a + i))
    (fun i => if i = 0 then cin else 0)
  rw [Psi14.p6f_pack_one hn1] at e2
  rw [hX, bankSlice5, hc, e_pack]
  exact e2

theorem p6f_lo5 {J : ℕ × ℕ} {lo hi a n cin c h v : ℕ} {dl dh : Bool} (hJ : p6f_unit5 lo hi J)
    (hv : v = Psi14.bankPart J a n cin c h dl dh (Nat.blt (Nat.succ (Psi14.tg lo)) a)) (h1 : 1 ≤ v) :
    p6f_below5 lo a 0 :=
  p6f_below5_start hJ (Psi14.p6f_open hv h1).1

theorem p6f_up5 {J : ℕ × ℕ} {lo hi a n b cin c h v : ℕ} {dh ok : Bool} (hJ : p6f_unit5 lo hi J)
    (hv : v = Psi14.bankPart J a n cin c h true dh ok) (h1 : 1 ≤ v) (hA : p6f_above5 hi b)
    (hn : b = a + n ∧ 1 ≤ n) : p6f_above5 lo a := by
  have hL := (Psi14.p6f_open hv h1).2.1
  rw [Bool.cond_true] at hL
  have hge := p6f_ge5 hJ hL
  obtain ⟨_, h2, h3, _⟩ := hJ
  obtain ⟨hb, _⟩ := hn
  intro x hx
  obtain ⟨hs, _⟩ := Psi14.p6e_split (lo := lo) (mid := hi) (hi := pCap5) h2.le h3
  rw [hs, mem_union] at hx
  rcases hx with hx | hx
  · exact hge x hx
  · have := hA x hx; omega

theorem p6f_mid5 {J : ℕ × ℕ} {lo hi a n b cin c h v : ℕ} {dl ok : Bool} (hJ : p6f_unit5 lo hi J)
    (hv : v = Psi14.bankPart J a n cin c h dl true ok) (h1 : 1 ≤ v) (hB : p6f_below5 lo a cin)
    (hA : p6f_above5 hi b) (hn : b = a + n ∧ 1 ≤ n) :
    Psi14.unfO c h (Psi14.partO v h) = bankSlice5 a n ∧ p6f_below5 hi b (Psi14.partC v h) := by
  obtain ⟨_, _, hH, hX, hC⟩ := Psi14.p6f_open hv h1
  refine ⟨p6f_part5_eq hJ hB hA hX hn, ?_⟩
  have hb : Nat.add a n = b := hn.1.symm
  rw [Bool.cond_true, hb] at hH
  rw [hC, hb]
  exact p6f_below5_step hJ hB hH (by omega)

theorem p6f_last5 {J : ℕ × ℕ} {lo hi a n b cin c h v : ℕ} {dl dh ok : Bool} (hJ : p6f_unit5 lo hi J)
    (hv : v = Psi14.bankPart J a n cin c h dl dh ok) (h1 : 1 ≤ v) (hB : p6f_below5 lo a cin) (hA : p6f_above5 hi b)
    (hn : b = a + n ∧ 1 ≤ n) : Psi14.unfO c h (Psi14.partO v h) = bankSlice5 a n :=
  p6f_part5_eq hJ hB hA (Psi14.p6f_open hv h1).2.2.2.1 hn

theorem p6f_cat5 {x y a n1 b n2 s : ℕ} (n : ℕ) (hx : x = bankSlice5 a n1) (hy : y = bankSlice5 b n2)
    (hn : b = a + n1 ∧ s = 16 * n1 ∧ n = n1 + n2) : Psi14.catP x y s = bankSlice5 a n := by
  obtain ⟨hb, hs, hn'⟩ := hn
  subst hb hs hn' hx hy
  exact (Psi14.reads_cat_of readsB5 a (n1 + n2) n1 n2 (a + n1) rfl rfl).symm

theorem p6f_sub5 {x t n a t' : ℕ} (m : ℕ) (hx : x = bankSlice5 t n) (hn : t' = t + a ∧ a + m ≤ n) :
    W11bHighBank.quickSlice x 16 a m = bankSlice5 t' m := by
  subst hx
  exact (Psi14.reads_part_of readsB5 t a m n t' hn.1 hn.2).symm

theorem p6f_zero5 (t : ℕ) : bankSlice5 t 0 = 0 := Psi14.reads_zero readsB5 t

end M69c.Psi15
