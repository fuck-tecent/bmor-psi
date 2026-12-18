import Mathlib

namespace EEX9L

open Finset

def tri (M : ℕ) (s : ℤ) : ℤ := max 0 (min s (2*(M:ℤ) - s))

def pat (M : ℕ) (s : ℤ) : ℤ :=
  if 0 ≤ s ∧ s < (M:ℤ) then 1 else if (M:ℤ) ≤ s ∧ s < 2*(M:ℤ) then -1 else 0

lemma tri_step (M : ℕ) (s : ℤ) : tri M (s+1) - tri M s = pat M s := by
  unfold tri pat
  split_ifs <;> omega

lemma tri_step_real (M : ℕ) (s : ℤ) : ((tri M (s+1) : ℤ) : ℝ) - (tri M s : ℝ) = (pat M s : ℝ) := by
  rw [← tri_step M s]; push_cast; ring

lemma tri_zero_of (M : ℕ) (s : ℤ) (h : s ≤ 0 ∨ 2*(M:ℤ) ≤ s) : tri M s = 0 := by
  unfold tri; omega

lemma tri_nonneg (M : ℕ) (s : ℤ) : 0 ≤ tri M s := by unfold tri; omega

lemma tri_le (M : ℕ) (s : ℤ) : tri M s ≤ M := by unfold tri; omega

lemma tri_pos (M : ℕ) (s : ℤ) (h : tri M s ≠ 0) : 0 < s ∧ s < 2*(M:ℤ) := by
  unfold tri at h; omega

lemma pat_zero_of (M : ℕ) (s : ℤ) (h : s < 0 ∨ 2*(M:ℤ) ≤ s) : pat M s = 0 := by
  unfold pat; split_ifs <;> omega

lemma pat_abs (M : ℕ) (s : ℤ) : |(pat M s : ℝ)| ≤ 1 := by
  unfold pat; split_ifs <;> norm_num

lemma tri_abs (M : ℕ) (s : ℤ) : |(tri M s : ℝ)| ≤ M := by
  rw [abs_of_nonneg (by exact_mod_cast tri_nonneg M s)]
  exact_mod_cast tri_le M s

lemma fin_mul (M d : ℕ) (m : Fin d) : 4*(M:ℤ)*((m:ℕ):ℤ) + 4*M ≤ 4*M*d := by
  have h1 : ((m:ℕ):ℤ) + 1 ≤ d := by have := m.isLt; omega
  have h2 : (0:ℤ) ≤ 4*M := by positivity
  nlinarith

lemma one_term {d M : ℕ} (hM : 0 < M) (f : ℤ → ℝ)
    (hf : ∀ s, s < 0 ∨ 4*(M:ℤ) ≤ s → f s = 0)
    (B : ℝ) (hB : ∀ s, |f s| ≤ B) (t : Fin d → ℝ) (ht : ∀ m, |t m| ≤ 1) (n : ℤ) :
    |∑ m : Fin d, t m * f (n - 4*(M:ℤ)*((m:ℕ):ℤ))| ≤ B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  by_cases h : ∃ m0 : Fin d, 0 ≤ n - 4*(M:ℤ)*((m0:ℕ):ℤ) ∧ n - 4*(M:ℤ)*((m0:ℕ):ℤ) < 4*M
  · obtain ⟨m0, h0, h1⟩ := h
    rw [Finset.sum_eq_single m0]
    · rw [abs_mul]
      calc |t m0| * |f _| ≤ 1 * B := mul_le_mul (ht m0) (hB _) (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    · intro m _ hm
      rw [hf, mul_zero]
      by_contra hc
      push Not at hc
      apply hm
      apply Fin.ext
      have hMpos : (0:ℤ) < 4*M := by positivity
      have e : 4*(M:ℤ)*(((m:ℕ):ℤ) - ((m0:ℕ):ℤ)) =
          (n - 4*(M:ℤ)*((m0:ℕ):ℤ)) - (n - 4*(M:ℤ)*((m:ℕ):ℤ)) := by ring
      have a1 : 4*(M:ℤ)*(((m:ℕ):ℤ) - ((m0:ℕ):ℤ)) < 4*M*1 := by rw [e]; linarith
      have a2 : 4*(M:ℤ)*(-1) < 4*M*(((m:ℕ):ℤ) - ((m0:ℕ):ℤ)) := by rw [e]; linarith
      have b1 := lt_of_mul_lt_mul_left a1 hMpos.le
      have b2 := lt_of_mul_lt_mul_left a2 hMpos.le
      omega
    · intro h; exact absurd (Finset.mem_univ m0) h
  · push Not at h
    rw [Finset.sum_eq_zero]
    · simpa using hB0
    intro m _
    rw [hf, mul_zero]
    by_contra hc
    push Not at hc
    exact absurd (h m hc.1) (not_le.mpr hc.2)

lemma vertex {d : ℕ} {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (Φ : (Fin d → ℝ) →ₗ[ℝ] W) (c : ℕ) (hc : c + Module.finrank ℝ W ≤ d) :
    ∃ t : Fin d → ℝ, Φ t = 0 ∧ (∀ m, |t m| ≤ 1) ∧
      c ≤ (univ.filter (fun m => |t m| = 1)).card := by
  induction c with
  | zero => exact ⟨0, map_zero Φ, fun m => by simp, Nat.zero_le _⟩
  | succ c ih =>
    obtain ⟨t, ht0, ht1, htc⟩ := ih (by omega)
    by_cases hA : c + 1 ≤ (univ.filter (fun m => |t m| = 1)).card
    · exact ⟨t, ht0, ht1, hA⟩
    set A := univ.filter (fun m => |t m| = 1) with hAdef
    have hAc : A.card = c := by omega
    let Ψ : (Fin d → ℝ) →ₗ[ℝ] W × (A → ℝ) :=
      Φ.prod (LinearMap.pi fun m : A => LinearMap.proj (m : Fin d))
    have hrank : Module.finrank ℝ (W × (A → ℝ)) < Module.finrank ℝ (Fin d → ℝ) := by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun,
        Fintype.card_coe]
      omega
    have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Ψ) hrank
    obtain ⟨s, hsK, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    rw [LinearMap.mem_ker] at hsK
    have hsΦ : Φ s = 0 := congrArg Prod.fst hsK
    have hsA : ∀ m ∈ A, s m = 0 := fun m hm => congrFun (congrArg Prod.snd hsK) ⟨m, hm⟩
    have hne : (univ.filter (fun m => s m ≠ 0)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      exact hs0 (funext fun m => by simpa using h (mem_univ m))
    let lam : Fin d → ℝ := fun m => if 0 < s m then (1 - t m) / s m else (-1 - t m) / s m
    obtain ⟨m0, hm0, hmin⟩ := Finset.exists_min_image _ lam hne
    have hs_m0 : s m0 ≠ 0 := (Finset.mem_filter.mp hm0).2
    have lam_nonneg : ∀ m, s m ≠ 0 → 0 ≤ lam m := by
      intro m hm
      have := abs_le.mp (ht1 m)
      simp only [lam]
      split_ifs with hp
      · exact div_nonneg (by linarith) hp.le
      · have hn : s m < 0 := lt_of_le_of_ne (not_lt.mp hp) hm
        exact div_nonneg_of_nonpos (by linarith) hn.le
    set l := lam m0 with hl
    have hl0 : 0 ≤ l := lam_nonneg m0 hs_m0
    refine ⟨t + l • s, ?_, ?_, ?_⟩
    · rw [map_add, map_smul, ht0, hsΦ, smul_zero, add_zero]
    · intro m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have htm := abs_le.mp (ht1 m)
      by_cases hsm : s m = 0
      · rw [hsm, mul_zero, add_zero]; exact ht1 m
      have hle : l ≤ lam m := hmin m (Finset.mem_filter.mpr ⟨mem_univ m, hsm⟩)
      rw [abs_le]
      by_cases hp : 0 < s m
      · have e : lam m = (1 - t m) / s m := if_pos hp
        rw [e, le_div_iff₀ hp] at hle
        constructor <;> nlinarith
      · have hn : s m < 0 := lt_of_le_of_ne (not_lt.mp hp) hsm
        have e : lam m = (-1 - t m) / s m := if_neg hp
        rw [e, le_div_iff_of_neg hn] at hle
        constructor <;> nlinarith
    · have hsub : insert m0 A ⊆ univ.filter (fun m => |(t + l • s) m| = 1) := by
        intro m hm
        rw [Finset.mem_filter]
        refine ⟨mem_univ m, ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases Finset.mem_insert.mp hm with h | h
        · subst h
          by_cases hp : 0 < s m
          · have e : l = (1 - t m) / s m := if_pos hp
            rw [e, div_mul_cancel₀ _ hs_m0]
            norm_num
          · have e : l = (-1 - t m) / s m := if_neg hp
            rw [e, div_mul_cancel₀ _ hs_m0]
            norm_num
        · rw [hsA m h, mul_zero, add_zero]
          exact (Finset.mem_filter.mp h).2
      have hm0A : m0 ∉ A := fun h => hs_m0 (hsA m0 h)
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hm0A] at this
      omega

lemma vertex' {d : ℕ} {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (Φ : (Fin d → ℝ) →ₗ[ℝ] W) :
    ∃ t : Fin d → ℝ, Φ t = 0 ∧ (∀ m, |t m| ≤ 1) ∧
      d ≤ (univ.filter (fun m => |t m| = 1)).card + Module.finrank ℝ W := by
  by_cases h : Module.finrank ℝ W ≤ d
  · obtain ⟨t, h1, h2, h3⟩ := vertex Φ (d - Module.finrank ℝ W) (by omega)
    exact ⟨t, h1, h2, by omega⟩
  · exact ⟨0, map_zero Φ, fun m => by simp, by omega⟩

end EEX9L

namespace EEX9L

open Finset

noncomputable def V (M d : ℕ) (t : Fin d → ℝ) (n : ℤ) : ℝ :=
  ∑ m : Fin d, t m * (tri M (n - 4*(M:ℤ)*((m:ℕ):ℤ)) : ℝ)

noncomputable def Bq (N M d : ℕ) (σ : Fin d → ℝ) (n : ℤ) : ℝ :=
  -∑ m : Fin d, σ m * (tri (2*M) ((N:ℤ) - n - 1 - 4*(M:ℤ)*((m:ℕ):ℤ)) : ℝ)

noncomputable def Q (N M d : ℕ) (t σ : Fin d → ℝ) (ε : ℝ) (n : ℤ) : ℝ :=
  ε * V M d t n + Bq N M d σ n

noncomputable def arr (N M d : ℕ) (t σ : Fin d → ℝ) (ε : ℝ) (i : ℕ) : ℝ :=
  Q N M d t σ ε (i:ℤ) - Q N M d t σ ε ((i:ℤ) - 1)

lemma V_zero_le (M d : ℕ) (t : Fin d → ℝ) (n : ℤ) (hn : n ≤ 0) : V M d t n = 0 := by
  unfold V
  refine Finset.sum_eq_zero fun m _ => ?_
  have h0 : (0:ℤ) ≤ 4*(M:ℤ)*((m:ℕ):ℤ) := by positivity
  rw [tri_zero_of M _ (Or.inl (by linarith))]
  simp

lemma V_zero_ge (M d : ℕ) (t : Fin d → ℝ) (n : ℤ) (hn : 4*(M:ℤ)*d ≤ n) : V M d t n = 0 := by
  unfold V
  refine Finset.sum_eq_zero fun m _ => ?_
  have := fin_mul M d m
  have h0 : (0:ℤ) ≤ M := by positivity
  rw [tri_zero_of M _ (Or.inr (by linarith))]
  simp

lemma Bq_zero_le (N M d : ℕ) (σ : Fin d → ℝ) (hN : 8*M*d + 1 ≤ N) (n : ℤ)
    (hn : n ≤ 4*(M:ℤ)*d) : Bq N M d σ n = 0 := by
  unfold Bq
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun m _ => ?_
  have := fin_mul M d m
  have hN' : (8:ℤ)*M*d + 1 ≤ N := by exact_mod_cast hN
  rw [tri_zero_of (2*M) _ (Or.inr (by push_cast; linarith))]
  simp

lemma Bq_zero_ge (N M d : ℕ) (σ : Fin d → ℝ) (n : ℤ) (hn : (N:ℤ) ≤ n) : Bq N M d σ n = 0 := by
  unfold Bq
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun m _ => ?_
  have h0 : (0:ℤ) ≤ 4*(M:ℤ)*((m:ℕ):ℤ) := by positivity
  rw [tri_zero_of (2*M) _ (Or.inl (by linarith))]
  simp

lemma Q_zero_le (N M d : ℕ) (t σ : Fin d → ℝ) (ε : ℝ) (hN : 8*M*d + 1 ≤ N) (n : ℤ)
    (hn : n ≤ 0) : Q N M d t σ ε n = 0 := by
  unfold Q
  rw [V_zero_le M d t n hn, Bq_zero_le N M d σ hN n (by
    have : (0:ℤ) ≤ 4*(M:ℤ)*d := by positivity
    linarith)]
  ring

lemma Q_zero_ge (N M d : ℕ) (t σ : Fin d → ℝ) (ε : ℝ) (hN : 8*M*d + 1 ≤ N) (n : ℤ)
    (hn : (N:ℤ) ≤ n) : Q N M d t σ ε n = 0 := by
  unfold Q
  have hN' : (8:ℤ)*M*d + 1 ≤ N := by exact_mod_cast hN
  have : (0:ℤ) ≤ 4*(M:ℤ)*d := by positivity
  rw [V_zero_ge M d t n (by linarith), Bq_zero_ge N M d σ n hn]
  ring

lemma V_abs (M d : ℕ) (hM : 0 < M) (t : Fin d → ℝ) (ht : ∀ m, |t m| ≤ 1) (n : ℤ) :
    |V M d t n| ≤ M := by
  unfold V
  refine one_term hM (fun s => (tri M s : ℝ)) ?_ M (tri_abs M) t ht n
  intro s hs
  rw [tri_zero_of M s (by omega)]
  simp

lemma Bq_abs (N M d : ℕ) (hM : 0 < M) (σ : Fin d → ℝ) (hσ : ∀ m, |σ m| ≤ 1) (n : ℤ) :
    |Bq N M d σ n| ≤ 2*M := by
  unfold Bq
  rw [abs_neg]
  have := one_term hM (fun s => (tri (2*M) s : ℝ)) ?_ ((2*M:ℕ):ℝ) (tri_abs (2*M)) σ hσ
    ((N:ℤ) - n - 1)
  · simpa using this
  intro s hs
  rw [tri_zero_of (2*M) s (by push_cast; omega)]
  simp

lemma Q_abs (N M d : ℕ) (hM : 0 < M) (t σ : Fin d → ℝ) (ht : ∀ m, |t m| ≤ 1)
    (hσ : ∀ m, |σ m| ≤ 1) (ε : ℝ) (hε : |ε| ≤ 1) (n : ℤ) :
    |Q N M d t σ ε n| ≤ 3*M := by
  unfold Q
  have h1 := V_abs M d hM t ht n
  have h2 := Bq_abs N M d hM σ hσ n
  calc |ε * V M d t n + Bq N M d σ n| ≤ |ε| * |V M d t n| + |Bq N M d σ n| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 * M + 2*M := by gcongr
    _ = 3*M := by ring

lemma dV (M d : ℕ) (t : Fin d → ℝ) (n : ℤ) :
    V M d t n - V M d t (n-1) = ∑ m : Fin d, t m * (pat M (n - 1 - 4*(M:ℤ)*((m:ℕ):ℤ)) : ℝ) := by
  unfold V
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_sub, ← tri_step_real]
  congr 3
  ring

lemma dB (N M d : ℕ) (σ : Fin d → ℝ) (n : ℤ) :
    Bq N M d σ n - Bq N M d σ (n-1) =
      ∑ m : Fin d, σ m * (pat (2*M) ((N:ℤ) - n - 1 - 4*(M:ℤ)*((m:ℕ):ℤ)) : ℝ) := by
  unfold Bq
  rw [sub_eq_add_neg, neg_neg, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_sub, ← tri_step_real]
  congr 3
  ring

lemma arr_eq (N M d : ℕ) (t σ : Fin d → ℝ) (ε : ℝ) (i : ℕ) :
    arr N M d t σ ε i = ε * (V M d t i - V M d t ((i:ℤ)-1)) +
      (Bq N M d σ i - Bq N M d σ ((i:ℤ)-1)) := by
  unfold arr Q; ring

lemma arr_abs (N M d : ℕ) (hM : 0 < M) (hN : 8*M*d + 1 ≤ N) (t σ : Fin d → ℝ)
    (ht : ∀ m, |t m| ≤ 1) (hσ : ∀ m, |σ m| ≤ 1) (ε : ℝ) (hε : |ε| ≤ 1) (i : ℕ) :
    |arr N M d t σ ε i| ≤ 1 := by
  rw [arr_eq]
  by_cases hi : (i:ℤ) ≤ 4*(M:ℤ)*d
  · rw [Bq_zero_le N M d σ hN _ hi, Bq_zero_le N M d σ hN _ (by linarith), sub_zero, add_zero,
      dV, abs_mul]
    have := one_term hM (fun s => (pat M s : ℝ)) ?_ 1 (pat_abs M) t ht ((i:ℤ) - 1)
    · calc |ε| * _ ≤ 1 * 1 := mul_le_mul hε this (abs_nonneg _) zero_le_one
        _ = 1 := by ring
    intro s hs
    rw [pat_zero_of M s (by omega)]
    simp
  · push Not at hi
    rw [V_zero_ge M d t _ hi.le, V_zero_ge M d t _ (by linarith), sub_zero, mul_zero, zero_add, dB]
    have := one_term hM (fun s => (pat (2*M) s : ℝ)) ?_ 1 (pat_abs (2*M)) σ hσ ((N:ℤ) - i - 1)
    · exact this
    intro s hs
    rw [pat_zero_of (2*M) s (by push_cast; omega)]
    simp

lemma tele (g : ℤ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (g (i:ℤ) - g ((i:ℤ) - 1)) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring_nf

lemma arr_sum (N M d : ℕ) (hN : 8*M*d + 1 ≤ N) (t σ : Fin d → ℝ) (ε : ℝ) :
    ∑ i ∈ Finset.Icc 1 N, arr N M d t σ ε i = 0 := by
  unfold arr
  rw [tele (Q N M d t σ ε) N, Q_zero_ge N M d t σ ε hN _ le_rfl,
    Q_zero_le N M d t σ ε hN _ le_rfl]
  ring

lemma window (N M d : ℕ) (hN : 8*M*d + 1 ≤ N) (t σ : Fin d → ℝ) (ε : ℝ) (x h : ℕ) :
    (∑ j ∈ Finset.range h, if x-j ∈ Finset.Icc 1 N then arr N M d t σ ε (x-j) else 0) =
      Q N M d t σ ε x - Q N M d t σ ε ((x - h : ℕ) : ℤ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hx : h < x
    · have e : ((x - (h+1) : ℕ) : ℤ) = ((x - h : ℕ) : ℤ) - 1 := by omega
      rw [e]
      by_cases hN' : x - h ≤ N
      · rw [if_pos (Finset.mem_Icc.mpr ⟨by omega, hN'⟩)]
        unfold arr; ring
      · rw [if_neg (fun hm => hN' (Finset.mem_Icc.mp hm).2)]
        rw [Q_zero_ge N M d t σ ε hN ((x - h : ℕ) : ℤ) (by omega),
          Q_zero_ge N M d t σ ε hN (((x - h : ℕ) : ℤ) - 1) (by omega)]
        ring
    · rw [if_neg (fun hm => by have := (Finset.mem_Icc.mp hm).1; omega)]
      have e : x - (h+1) = x - h := by omega
      rw [e]; ring

end EEX9L

namespace EEX9L

open Finset

lemma tri_sym (N : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N-i), f i j = ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N-i), f j i := by
  rw [Finset.sum_comm' (t' := Icc 1 N) (s' := fun j => Icc 1 (N-j))]
  intro x y
  simp only [Finset.mem_Icc]
  omega

lemma S_diff (N : ℕ) (u w : ℕ → ℝ) :
    (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N-i), (u i + w i) * (u j + w j)) -
    (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N-i), (-u i + w i) * (-u j + w j)) =
    4 * ∑ i ∈ Icc 1 N, w i * ∑ j ∈ Icc 1 (N-i), u j := by
  have h := tri_sym N (fun i j => u i * w j)
  calc _ = ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N-i), (2*(u i * w j) + 2*(w i * u j)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = 2*(∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N-i), u i * w j) +
          2*(∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N-i), w i * u j) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 2*(∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N-i), u j * w i) +
          2*(∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N-i), w i * u j) := by rw [h]
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

lemma pat_pos (M : ℕ) (s : ℤ) (h : pat M s ≠ 0) : 0 ≤ s ∧ s < 2*(M:ℤ) := by
  unfold pat at h; split_ifs at h <;> omega

lemma reindex (N c r : ℕ) (hcr : c + r ≤ N) (ψ : ℤ → ℝ)
    (hψ : ∀ s, ψ s ≠ 0 → 0 ≤ s ∧ s < r) :
    ∑ i ∈ Icc 1 N, ψ ((N:ℤ) - i - c) = ∑ s ∈ range r, ψ s := by
  symm
  calc ∑ s ∈ range r, ψ s = ∑ s ∈ range r, (fun i : ℕ => ψ ((N:ℤ) - i - c)) (N - c - s) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs' := Finset.mem_range.mp hs
        have e : (N:ℤ) - ((N - c - s : ℕ) : ℤ) - c = s := by omega
        simp only [e]
    _ = ∑ i ∈ (range r).image (fun s => N - c - s), ψ ((N:ℤ) - i - c) := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        have := Finset.mem_range.mp hx
        have := Finset.mem_range.mp hy
        simp only at hxy
        omega
    _ = ∑ i ∈ Icc 1 N, ψ ((N:ℤ) - i - c) := by
        apply Finset.sum_subset
        · intro i hi
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
          have := Finset.mem_range.mp hs
          rw [Finset.mem_Icc]
          omega
        · intro i hi hni
          by_contra hne
          obtain ⟨h0, h1⟩ := hψ _ hne
          apply hni
          rw [Finset.mem_image]
          refine ⟨N - c - i, Finset.mem_range.mpr (by omega), ?_⟩
          have := (Finset.mem_Icc.mp hi)
          omega

lemma tri_sum (M : ℕ) : ∑ s ∈ range (2*M), (tri M (s:ℤ) : ℝ) = (M:ℝ)^2 := by
  rw [two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib]
  have h : ∀ s ∈ range M, (tri M (s:ℤ) : ℝ) + (tri M ((M + s : ℕ) : ℤ) : ℝ) = M := by
    intro s hs
    have := Finset.mem_range.mp hs
    have e : tri M (s:ℤ) + tri M ((M + s : ℕ) : ℤ) = M := by
      unfold tri; push_cast; omega
    exact_mod_cast e
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

lemma diag (N M d : ℕ) (hN : 8*M*d + 1 ≤ N) (m : Fin d) :
    ∑ i ∈ Icc 1 N, (pat (2*M) ((N:ℤ) - i - 1 - 4*(M:ℤ)*((m:ℕ):ℤ)) : ℝ) *
      (tri M ((N:ℤ) - i - 4*(M:ℤ)*((m:ℕ):ℤ)) : ℝ) = (M:ℝ)^2 := by
  have hm := fin_mul M d m
  have hN' : (8:ℤ)*M*d + 1 ≤ N := by exact_mod_cast hN
  let ψ : ℤ → ℝ := fun s => (pat (2*M) (s - 1) : ℝ) * (tri M s : ℝ)
  have e1 : ∀ i ∈ Icc 1 N, (pat (2*M) ((N:ℤ) - i - 1 - 4*(M:ℤ)*((m:ℕ):ℤ)) : ℝ) *
      (tri M ((N:ℤ) - i - 4*(M:ℤ)*((m:ℕ):ℤ)) : ℝ) = ψ ((N:ℤ) - i - ((4*M*(m:ℕ) : ℕ) : ℤ)) := by
    intro i _
    simp only [ψ]
    push_cast
    ring_nf
  have hc : 4*M*(m:ℕ) + 2*M ≤ N := by
    have : ((4*M*(m:ℕ) + 2*M : ℕ) : ℤ) ≤ N := by push_cast; linarith
    exact_mod_cast this
  rw [Finset.sum_congr rfl e1, reindex N (4*M*(m:ℕ)) (2*M) hc ψ]
  · rw [← tri_sum M]
    refine Finset.sum_congr rfl fun s hs => ?_
    have := Finset.mem_range.mp hs
    simp only [ψ]
    by_cases h0 : s = 0
    · subst h0
      have : tri M ((0:ℕ):ℤ) = 0 := tri_zero_of M _ (Or.inl (by simp))
      rw [this]; simp
    · have : pat (2*M) ((s:ℤ) - 1) = 1 := by
        unfold pat; push_cast; split_ifs <;> omega
      rw [this]; simp
  · intro s hs
    simp only [ψ] at hs
    have : tri M s ≠ 0 := by
      intro h; apply hs; rw [h]; simp
    have := tri_pos M s this
    push_cast
    omega

lemma offdiag (N M d : ℕ) (m m' : Fin d) (hmm : m ≠ m') (i : ℕ) :
    (pat (2*M) ((N:ℤ) - i - 1 - 4*(M:ℤ)*((m:ℕ):ℤ)) : ℝ) *
      (tri M ((N:ℤ) - i - 4*(M:ℤ)*((m':ℕ):ℤ)) : ℝ) = 0 := by
  by_contra hne
  have h1 : pat (2*M) ((N:ℤ) - i - 1 - 4*(M:ℤ)*((m:ℕ):ℤ)) ≠ 0 := by
    intro h; apply hne; rw [h]; simp
  have h2 : tri M ((N:ℤ) - i - 4*(M:ℤ)*((m':ℕ):ℤ)) ≠ 0 := by
    intro h; apply hne; rw [h]; simp
  have p1 := pat_pos (2*M) _ h1
  have p2 := tri_pos M _ h2
  push_cast at p1
  have hM0 : (0:ℤ) ≤ 4*M := by positivity
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hmm) with hlt | hlt
  · have : ((m:ℕ):ℤ) + 1 ≤ ((m':ℕ):ℤ) := by omega
    have := mul_le_mul_of_nonneg_left this hM0
    nlinarith
  · have : ((m':ℕ):ℤ) + 1 ≤ ((m:ℕ):ℤ) := by omega
    have := mul_le_mul_of_nonneg_left this hM0
    nlinarith

lemma cross (N M d : ℕ) (hN : 8*M*d + 1 ≤ N) (t σ : Fin d → ℝ) :
    ∑ i ∈ Icc 1 N, (Bq N M d σ i - Bq N M d σ ((i:ℤ)-1)) * V M d t ((N:ℤ) - i) =
      (M:ℝ)^2 * ∑ m : Fin d, σ m * t m := by
  simp only [dB, V, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single m]
  · have := diag N M d hN m
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro m' _ hm'
    refine Finset.sum_eq_zero fun i _ => ?_
    have := offdiag N M d m m' (Ne.symm hm') i
    calc σ m * (pat (2*M) ((N:ℤ) - i - 1 - 4*(M:ℤ)*((m:ℕ):ℤ)) : ℝ) *
        (t m' * (tri M ((N:ℤ) - i - 4*(M:ℤ)*((m':ℕ):ℤ)) : ℝ)) =
        σ m * t m' * ((pat (2*M) ((N:ℤ) - i - 1 - 4*(M:ℤ)*((m:ℕ):ℤ)) : ℝ) *
          (tri M ((N:ℤ) - i - 4*(M:ℤ)*((m':ℕ):ℤ)) : ℝ)) := by ring
      _ = 0 := by rw [this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ m) h

lemma S_arr (N M d : ℕ) (hN : 8*M*d + 1 ≤ N) (t σ : Fin d → ℝ) :
    (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N-i), arr N M d t σ 1 i * arr N M d t σ 1 j) -
    (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N-i), arr N M d t σ (-1) i * arr N M d t σ (-1) j) =
      4 * (M:ℝ)^2 * ∑ m : Fin d, σ m * t m := by
  set u : ℕ → ℝ := fun i => V M d t i - V M d t ((i:ℤ)-1) with hu
  set w : ℕ → ℝ := fun i => Bq N M d σ i - Bq N M d σ ((i:ℤ)-1) with hw
  have e1 : ∀ i, arr N M d t σ 1 i = u i + w i := fun i => by rw [arr_eq]; simp [u, w]
  have e2 : ∀ i, arr N M d t σ (-1) i = -u i + w i := fun i => by rw [arr_eq]; simp [u, w]
  simp only [e1, e2]
  rw [S_diff N u w]
  have e3 : ∀ i ∈ Icc 1 N, w i * ∑ j ∈ Icc 1 (N-i), u j = w i * V M d t ((N:ℤ) - i) := by
    intro i hi
    have hi' := (Finset.mem_Icc.mp hi).2
    simp only [u]
    rw [tele (V M d t) (N-i), V_zero_le M d t 0 le_rfl, sub_zero]
    congr 2
    omega
  rw [Finset.sum_congr rfl e3, cross N M d hN t σ]
  ring

noncomputable def Dm (M d : ℕ) (m : Fin d) (j : ℕ) : ℝ :=
  (tri M ((j:ℤ) - 4*(M:ℤ)*((m:ℕ):ℤ)) : ℝ) - (tri M ((j:ℤ) - 1 - 4*(M:ℤ)*((m:ℕ):ℤ)) : ℝ)

noncomputable def Gm (N M d : ℕ) (m : Fin d) (k : ℕ) : ℂ :=
  ∑ j ∈ Icc 1 N, ((Dm M d m j : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi*k*j/N:ℝ):ℂ))

lemma F_diff (N M d : ℕ) (t σ : Fin d → ℝ) (k : ℕ) :
    (∑ j ∈ Icc 1 N, (arr N M d t σ 1 j : ℂ) * Complex.exp (Complex.I * ((Real.pi*k*j/N:ℝ):ℂ))) -
    (∑ j ∈ Icc 1 N, (arr N M d t σ (-1) j : ℂ) * Complex.exp (Complex.I * ((Real.pi*k*j/N:ℝ):ℂ))) =
      2 * ∑ m : Fin d, (t m : ℂ) * Gm N M d m k := by
  have e : ∀ j, arr N M d t σ 1 j - arr N M d t σ (-1) j = 2 * ∑ m : Fin d, t m * Dm M d m j := by
    intro j
    have hv : V M d t j - V M d t ((j:ℤ)-1) = ∑ m : Fin d, t m * Dm M d m j := by
      unfold V Dm
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [arr_eq, arr_eq, hv]
    ring
  rw [← Finset.sum_sub_distrib]
  unfold Gm
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_mul]
  have := congrArg (fun x : ℝ => (x : ℂ)) (e j)
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum] at this
  rw [this]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  ring

end EEX9L

namespace EEX9L

open Finset

lemma E_of_bound (N h : ℕ) (hh1 : 1 ≤ h) (hhN : h ≤ N) (R : ℝ) (hR0 : 0 < R)
    (hkey : R ≤ 50 * (Real.log (48*N/R^2))^2) (hlog0 : 0 ≤ Real.log (48*N/R^2))
    (W : ℕ → ℝ) (hW1 : ∀ x, |W x| ≤ h) (hW2 : ∀ x, |W x| ≤ R) :
    ∑ x ∈ Icc 1 (N+h), (W x)^2 ≤ (100:ℝ)*h*N*(Real.log (2*(N:ℝ)/h))^2 := by
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh1
  have hhN' : (h:ℝ) ≤ N := by exact_mod_cast hhN
  have hN0 : (0:ℝ) < N := lt_of_lt_of_le hh0 hhN'
  set Lh := Real.log (2*(N:ℝ)/h) with hLhdef
  have hLh : Real.log 2 ≤ Lh := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hh0]; linarith)
  have hlog2 := Real.log_two_gt_d9
  have hLh0 : 0 ≤ Lh := by linarith
  have hpt : ∀ x, (W x)^2 ≤ 50 * h * Lh^2 := by
    intro x
    by_cases hc : R^2 ≤ 24 * h
    · have hsq : (0.48:ℝ) ≤ Lh^2 := by nlinarith
      calc (W x)^2 = |W x|^2 := (sq_abs _).symm
        _ ≤ R^2 := pow_le_pow_left₀ (abs_nonneg _) (hW2 x) 2
        _ ≤ 24 * h := hc
        _ = 50 * h * 0.48 := by ring
        _ ≤ 50 * h * Lh^2 := by gcongr
    · push Not at hc
      have hpos : 0 < 48*N/R^2 := by positivity
      have hlt : 48*N/R^2 ≤ 2*N/h := by
        rw [div_le_div_iff₀ (by positivity) hh0]
        nlinarith
      have hL : Real.log (48*N/R^2) ≤ Lh := Real.log_le_log hpos hlt
      calc (W x)^2 = |W x| * |W x| := by rw [← sq_abs, sq]
        _ ≤ h * R := mul_le_mul (hW1 x) (hW2 x) (abs_nonneg _) (by positivity)
        _ ≤ h * (50 * (Real.log (48*N/R^2))^2) := by gcongr
        _ ≤ h * (50 * Lh^2) := by
            have := pow_le_pow_left₀ hlog0 hL 2
            gcongr
        _ = 50*h*Lh^2 := by ring
  calc ∑ x ∈ Icc 1 (N+h), (W x)^2 ≤ ∑ x ∈ Icc 1 (N+h), 50*h*Lh^2 :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = ((N:ℝ)+h) * (50*h*Lh^2) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (2*N) * (50*h*Lh^2) := by
        gcongr
        linarith
    _ = 100*h*N*Lh^2 := by ring

lemma log_bound (L : ℝ) (hL : 1600 ≤ L) : Real.log 12 + 4 * Real.log L ≤ 0.3 * L := by
  have h12 : Real.log 12 ≤ 11 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 12 by norm_num)
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hs := Real.log_sqrt hL0
  have hsq : Real.log (Real.sqrt L) ≤ Real.sqrt L - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
  have hu : (40:ℝ) ≤ Real.sqrt L := by
    rw [show (40:ℝ) = Real.sqrt 1600 by
      rw [show (1600:ℝ) = 40^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hL
  have hLu : L = Real.sqrt L ^ 2 := (Real.sq_sqrt hL0).symm
  have hlogL : Real.log L ≤ 2 * Real.sqrt L - 2 := by linarith
  nlinarith

lemma key_E (N M : ℕ) (hL : 1600 ≤ Real.log N) (hM0 : 0 < M)
    (hM : (M:ℝ) ≤ 4 * (Real.log N)^2) :
    (6*M:ℝ) ≤ 50 * (Real.log (48*N/(6*M:ℝ)^2))^2 ∧ 0 ≤ Real.log (48*N/(6*M:ℝ)^2) := by
  set L := Real.log N with hLdef
  have hN0 : (0:ℝ) < N := by
    by_contra h
    push Not at h
    have : (N:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
    rw [hLdef, this, Real.log_zero] at hL
    linarith
  have hM0' : (0:ℝ) < M := by exact_mod_cast hM0
  have hL0 : 0 < L := by linarith
  have hR2 : (6*M:ℝ)^2 ≤ 576 * L^4 := by nlinarith
  have hA : 0 < N / (12 * L^4) := by positivity
  have hle : N / (12 * L^4) ≤ 48*N/(6*M:ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlogA : Real.log (N / (12 * L^4)) = L - Real.log 12 - 4 * Real.log L := by
    rw [Real.log_div hN0.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    push_cast
    ring
  have hb := log_bound L hL
  have h07 : 0.7 * L ≤ Real.log (48*N/(6*M:ℝ)^2) := by
    have := Real.log_le_log hA hle
    linarith
  refine ⟨?_, by linarith⟩
  have h1 : (0.7 * L)^2 ≤ (Real.log (48*N/(6*M:ℝ)^2))^2 :=
    pow_le_pow_left₀ (by linarith) h07 2
  nlinarith

lemma key_count (Nr L Mr dr kr κr : ℝ) (hL : 1600 ≤ L) (hN : 256 * L^2 ≤ Nr)
    (hM1 : 4*L^2 - 1 ≤ Mr) (hM2 : Mr ≤ 4*L^2) (hd : Nr - 1 < 8*Mr*dr + 8*Mr)
    (hk : dr ≤ kr + 2*κr) (hκ : κr * L^2 < Nr/512) (hκ0 : 0 ≤ κr) :
    Nr * L^2 < 4*Mr^2*kr := by
  have hL2 : 1 ≤ L^2 := by nlinarith
  have hMpos : 0 < Mr := by nlinarith
  have s1 : 4*Mr^2*(dr - 2*κr) ≤ 4*Mr^2*kr :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have s2 : (Mr/2)*(Nr - 1 - 8*Mr) < 4*Mr^2*dr := by nlinarith
  have hMsq : Mr^2 ≤ 16*L^4 := by nlinarith
  have s3 : 8*Mr^2*κr < Nr*L^2/4 := by
    have a1 : 8*Mr^2*κr ≤ 128*L^2*(κr*L^2) := by nlinarith
    have a2 : 128*L^2*(κr*L^2) < 128*L^2*(Nr/512) :=
      mul_lt_mul_of_pos_left hκ (by positivity)
    nlinarith
  have hNM : 0 ≤ Nr - 1 - 32*L^2 := by nlinarith
  have s4 : ((4*L^2-1)/2)*(Nr - 1 - 32*L^2) ≤ (Mr/2)*(Nr - 1 - 8*Mr) := by
    apply mul_le_mul (by linarith) (by linarith) hNM (by linarith)
  have p1 : 256*L^2*L^2 ≤ L^2*Nr := by nlinarith
  have p2 : Nr ≤ L^2*Nr := by nlinarith
  have s5 : Nr*L^2 + Nr*L^2/4 ≤ ((4*L^2-1)/2)*(Nr - 1 - 32*L^2) := by nlinarith
  nlinarith

end EEX9L

namespace EEX9U

open Finset

noncomputable def ew (N : ℕ) (z : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi * z / N : ℝ) : ℂ))

lemma ew_add (N : ℕ) (z w : ℤ) : ew N (z + w) = ew N z * ew N w := by
  unfold ew
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ew_norm (N : ℕ) (z : ℤ) : ‖ew N z‖ = 1 := Complex.norm_exp_I_mul_ofReal _

lemma ew_conj (N : ℕ) (z : ℤ) : (starRingEnd ℂ) (ew N z) = ew N (-z) := by
  unfold ew
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

lemma ew_natmul (N : ℕ) (k : ℕ) (z : ℤ) : ew N ((k:ℤ) * z) = ew N z ^ k := by
  unfold ew
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma ew_zero (N : ℕ) : ew N 0 = 1 := by
  unfold ew
  simp

lemma ew_pow (N : ℕ) (hN : 0 < N) (z : ℤ) : ew N z ^ (2*N) = 1 := by
  rw [← ew_natmul]
  unfold ew
  rw [← Complex.exp_int_mul_two_pi_mul_I z]
  congr 1
  have : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp

lemma ew_ne_one (N : ℕ) (hN : 0 < N) (z : ℤ) (h0 : z ≠ 0) (h1 : -(2*N:ℤ) < z)
    (h2 : z < 2*N) : ew N z ≠ 1 := by
  intro h
  unfold ew at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have him := congrArg Complex.im hn
  have e1 : (Complex.I * ((Real.pi * z / N : ℝ) : ℂ)).im = Real.pi * z / N := by simp
  have e2 : ((n:ℂ) * (2 * Real.pi * Complex.I)).im = n * (2 * Real.pi) := by simp
  rw [e1, e2] at him
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  rw [div_eq_iff hNr.ne'] at him
  have h3 : Real.pi * ((z:ℝ) - 2 * N * n) = 0 := by linear_combination him
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact Real.pi_ne_zero h4
  · have h5 : (z:ℝ) = 2 * N * n := by linarith
    have h6 : z = 2 * N * n := by exact_mod_cast h5
    rcases lt_trichotomy n 0 with hn | hn | hn
    · have : n ≤ -1 := by omega
      nlinarith
    · subst hn
      simp at h6
      exact h0 h6
    · have : 1 ≤ n := by omega
      nlinarith

lemma orth (N : ℕ) (hN : 0 < N) (z : ℤ) (h1 : -(2*N:ℤ) < z) (h2 : z < 2*N) :
    ∑ k ∈ range (2*N), ew N ((k:ℤ) * z) = if z = 0 then (2*N:ℂ) else 0 := by
  simp_rw [ew_natmul]
  split_ifs with h
  · subst h
    simp [ew_zero]
  · rw [geom_sum_eq (ew_ne_one N hN z h h1 h2), ew_pow N hN, sub_self, zero_div]

noncomputable def ah (N : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℂ :=
  ∑ j ∈ Icc 1 N, (a j : ℂ) * ew N ((k:ℤ) * j)

noncomputable def gam (N : ℕ) (k : ℕ) : ℂ :=
  ∑ m ∈ Icc 1 N, ew N (-((k:ℤ) * m))

lemma inner_sum (N i j : ℕ) (hi : 1 ≤ i) (X : ℂ) :
    ∑ m ∈ Icc 1 N, (if (i:ℤ) + j - m = 0 then X else 0) = if i + j ≤ N then X else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (i+j)]
    · rw [if_pos]
      push_cast
      ring
    · intro m _ hm
      rw [if_neg]
      omega
    · intro hm
      exfalso
      apply hm
      simp only [Finset.mem_Icc]
      omega
  · apply Finset.sum_eq_zero
    intro m hm
    rw [if_neg]
    simp only [Finset.mem_Icc] at hm
    omega

lemma key (N : ℕ) (hN : 0 < N) (a : ℕ → ℝ) :
    (2*N : ℂ) * ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, (if i + j ≤ N then (a i : ℂ) * a j else 0) =
    ∑ k ∈ range (2*N), gam N k * ah N a k ^ 2 := by
  have step1 : ∀ k, gam N k * ah N a k ^ 2 =
      ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, ∑ m ∈ Icc 1 N,
        ((a i : ℂ) * a j) * ew N ((k:ℤ) * ((i:ℤ) + j - m)) := by
    intro k
    calc gam N k * ah N a k ^ 2 = (ah N a k * ah N a k) * gam N k := by ring
      _ = _ := by
        rw [ah, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [gam, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        have e : ew N ((k:ℤ) * ((i:ℤ) + j - m)) =
            ew N ((k:ℤ) * i) * ew N ((k:ℤ) * j) * ew N (-((k:ℤ) * m)) := by
          rw [← ew_add, ← ew_add]
          congr 1
          ring
        rw [e]
        ring
  simp_rw [step1]
  symm
  calc ∑ k ∈ range (2*N), ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, ∑ m ∈ Icc 1 N,
        ((a i : ℂ) * a j) * ew N ((k:ℤ) * ((i:ℤ) + j - m))
      = ∑ i ∈ Icc 1 N, ∑ k ∈ range (2*N), ∑ j ∈ Icc 1 N, ∑ m ∈ Icc 1 N,
        ((a i : ℂ) * a j) * ew N ((k:ℤ) * ((i:ℤ) + j - m)) := Finset.sum_comm
    _ = ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, ∑ k ∈ range (2*N), ∑ m ∈ Icc 1 N,
        ((a i : ℂ) * a j) * ew N ((k:ℤ) * ((i:ℤ) + j - m)) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, ∑ m ∈ Icc 1 N, ∑ k ∈ range (2*N),
        ((a i : ℂ) * a j) * ew N ((k:ℤ) * ((i:ℤ) + j - m)) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_comm))
    _ = ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, ∑ m ∈ Icc 1 N,
        ((a i : ℂ) * a j) * (if (i:ℤ) + j - m = 0 then (2*N:ℂ) else 0) := by
          refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj =>
            Finset.sum_congr rfl (fun m hm => ?_)))
          simp only [Finset.mem_Icc] at hi hj hm
          rw [← Finset.mul_sum, orth N hN _ (by omega) (by omega)]
    _ = ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N,
        ((a i : ℂ) * a j) * (if i + j ≤ N then (2*N:ℂ) else 0) := by
          refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
          simp only [Finset.mem_Icc] at hi hj
          rw [← Finset.mul_sum, inner_sum N i j hi.1]
    _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          split_ifs <;> ring

lemma pars (N : ℕ) (hN : 0 < N) (a : ℕ → ℝ) :
    ((∑ k ∈ range (2*N), ‖ah N a k‖^2 : ℝ) : ℂ) = (2*N:ℂ) * ∑ j ∈ Icc 1 N, ((a j : ℂ))^2 := by
  have step : ∀ k, ((‖ah N a k‖^2 : ℝ) : ℂ) =
      ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, ((a i:ℂ) * a j) * ew N ((k:ℤ) * ((i:ℤ) - j)) := by
    intro k
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ah, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal, ew_conj]
    have e : ew N ((k:ℤ) * ((i:ℤ) - j)) = ew N ((k:ℤ) * i) * ew N (-((k:ℤ) * j)) := by
      rw [← ew_add]
      congr 1
      ring
    rw [e]
    ring
  rw [Complex.ofReal_sum]
  simp_rw [step]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mem_Icc] at hi
  calc ∑ j ∈ Icc 1 N, ∑ k ∈ range (2*N), ((a i:ℂ) * a j) * ew N ((k:ℤ) * ((i:ℤ) - j))
      = ∑ j ∈ Icc 1 N, ((a i:ℂ) * a j) * (if (i:ℤ) - j = 0 then (2*N:ℂ) else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_Icc] at hj
        rw [← Finset.mul_sum, orth N hN _ (by omega) (by omega)]
    _ = ((a i:ℂ) * a i) * (2*N:ℂ) := by
        rw [Finset.sum_eq_single i]
        · rw [if_pos (by ring)]
        · intro j _ hj
          rw [if_neg (by omega), mul_zero]
        · intro h
          exfalso
          apply h
          simp only [Finset.mem_Icc]
          omega
    _ = _ := by ring

lemma geomIcc (x : ℂ) (N : ℕ) : (∑ m ∈ Icc 1 N, x^m) * (x - 1) = x^(N+1) - x := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]
    ring

lemma gam_bound (N : ℕ) (hN : 0 < N) (K0 k : ℕ) (hK0 : 0 < K0) (h1 : K0 ≤ k)
    (h2 : k + K0 ≤ 2*N) : ‖gam N k‖ ≤ N / K0 := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hK0r : (0:ℝ) < K0 := by exact_mod_cast hK0
  have hg : gam N k = ∑ m ∈ Icc 1 N, (ew N (-(k:ℤ)))^m := by
    unfold gam
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← ew_natmul]
    congr 1
    ring
  have hxn : ‖ew N (-(k:ℤ))‖ = 1 := ew_norm _ _
  have hprod : ‖gam N k‖ * ‖ew N (-(k:ℤ)) - 1‖ ≤ 2 := by
    rw [← norm_mul, hg, geomIcc]
    calc ‖ew N (-(k:ℤ)) ^ (N+1) - ew N (-(k:ℤ))‖
        ≤ ‖ew N (-(k:ℤ)) ^ (N+1)‖ + ‖ew N (-(k:ℤ))‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hxn]; norm_num
  set y : ℝ := Real.pi * k / (2 * N) with hy
  have hy0 : 0 ≤ y := by positivity
  have hkr1 : (K0:ℝ) ≤ k := by exact_mod_cast h1
  have hkr2 : (k:ℝ) + K0 ≤ 2 * N := by exact_mod_cast h2
  have hsiny : (K0:ℝ) / N ≤ Real.sin y := by
    by_cases hk : k ≤ N
    · have hkN : (k:ℝ) ≤ N := by exact_mod_cast hk
      have hyle : y ≤ Real.pi / 2 := by
        rw [hy, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos]
      have := Real.mul_le_sin hy0 hyle
      calc (K0:ℝ) / N ≤ k / N := div_le_div_of_nonneg_right hkr1 hNr.le
        _ = 2 / Real.pi * y := by
          rw [hy]
          field_simp
        _ ≤ Real.sin y := this
    · have hkN : (N:ℝ) ≤ k := by
        have : N ≤ k := by omega
        exact_mod_cast this
      rw [← Real.sin_pi_sub]
      have hle1 : 0 ≤ Real.pi - y := by
        rw [hy, sub_nonneg, div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      have hle2 : Real.pi - y ≤ Real.pi / 2 := by
        rw [hy]
        have : Real.pi / 2 ≤ Real.pi * k / (2 * N) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [Real.pi_pos]
        linarith
      have := Real.mul_le_sin hle1 hle2
      calc (K0:ℝ) / N ≤ (2 * N - k) / N := div_le_div_of_nonneg_right (by linarith) hNr.le
        _ = 2 / Real.pi * (Real.pi - y) := by
          rw [hy]
          field_simp
        _ ≤ Real.sin (Real.pi - y) := this
  have hsin : 2 * (K0:ℝ) / N ≤ ‖ew N (-(k:ℤ)) - 1‖ := by
    unfold ew
    rw [Complex.norm_exp_I_mul_ofReal_sub_one]
    have e : Real.pi * (((-(k:ℤ)):ℤ):ℝ) / N / 2 = -y := by
      rw [hy]
      push_cast
      ring
    rw [e, Real.sin_neg, Real.norm_eq_abs, abs_mul, abs_neg]
    have : (0:ℝ) ≤ Real.sin y := le_trans (by positivity) hsiny
    rw [abs_of_nonneg this]
    norm_num
    calc 2 * (K0:ℝ) / N = 2 * (K0 / N) := by ring
      _ ≤ 2 * Real.sin y := by linarith
  have h3 : ‖gam N k‖ * (2 * K0 / N) ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hsin (norm_nonneg _)) hprod
  rw [mul_div_assoc', div_le_iff₀ hNr] at h3
  rw [le_div_iff₀ hK0r]
  linarith

lemma sform (N : ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N-i), a i * a j =
    ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, (if i + j ≤ N then a i * a j else 0) := by
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_Icc, Finset.mem_filter]
  simp only [Finset.mem_Icc] at hi
  omega

lemma cform (N : ℕ) (a : ℕ → ℝ) :
    ((∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, (if i + j ≤ N then a i * a j else 0) : ℝ) : ℂ) =
    ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, (if i + j ≤ N then (a i : ℂ) * a j else 0) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp

lemma ah_eq (N : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, (a j:ℂ)*Complex.exp (Complex.I * ((Real.pi*k*j/N:ℝ):ℂ))) =
    ah N a k := by
  unfold ah
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  unfold ew
  congr 1
  push_cast
  ring

lemma par_bound (N : ℕ) (hN : 0 < N) (c : ℕ → ℝ) (hc : ∀ i ∈ Finset.Icc 1 N, |c i| ≤ 1) :
    ∑ k ∈ range (2*N), ‖ah N c k‖^2 ≤ 2*N*N := by
  have h := pars N hN c
  have h2 : ∑ k ∈ range (2*N), ‖ah N c k‖^2 = 2*N * ∑ j ∈ Icc 1 N, (c j)^2 := by
    exact_mod_cast h
  rw [h2]
  have : ∑ j ∈ Icc 1 N, (c j)^2 ≤ N := by
    calc ∑ j ∈ Icc 1 N, (c j)^2 ≤ ∑ j ∈ Icc 1 N, (1:ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have := hc j hj
          rw [← sq_abs]
          nlinarith [abs_nonneg (c j)]
      _ = N := by simp
  have hN0 : (0:ℝ) ≤ N := by positivity
  nlinarith

theorem upper (N : ℕ) (hN : 16 ≤ N) :
    ∃ K : Finset ℕ, K ⊆ Finset.range (2*N) ∧ (K.card:ℝ) ≤ 6*N/(Real.log N)^2 ∧
    ∀ a b : ℕ → ℝ, (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) → (∀ i ∈ Finset.Icc 1 N, |b i| ≤ 1) →
    (∀ k ∈ K, (∑ j ∈ Finset.Icc 1 N, (a j:ℂ)*Complex.exp (Complex.I * ((Real.pi*k*j/N:ℝ):ℂ))) =
              (∑ j ∈ Finset.Icc 1 N, (b j:ℂ)*Complex.exp (Complex.I * ((Real.pi*k*j/N:ℝ):ℂ)))) →
    |(∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N-i), a i * a j) - (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N-i), b i * b j)| ≤ N*(Real.log N)^2 := by
  have hN0 : 0 < N := by omega
  have hNr : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hLpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hL2 : (Real.log N)^2 ≤ N := by
    have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    have hss : (Real.sqrt N)^2 = N := Real.sq_sqrt hNpos.le
    have he : (1 + Real.sqrt N/4)^4 ≤ Real.exp (Real.sqrt N) := by
      have h1 := Real.add_one_le_exp (Real.sqrt N/4)
      have h2 : (Real.sqrt N/4 + 1)^4 ≤ Real.exp (Real.sqrt N/4) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h1 4
      rw [← Real.exp_nat_mul] at h2
      have e : ((4:ℕ):ℝ) * (Real.sqrt N/4) = Real.sqrt N := by push_cast; ring
      rw [e] at h2
      linarith [h2]
    have h3 : (Real.sqrt N)^2 ≤ (1 + Real.sqrt N/4)^4 := by
      nlinarith [mul_nonneg (sq_nonneg (Real.sqrt N/4-1))
        (add_nonneg (sq_nonneg (1+Real.sqrt N/4)) hs0)]
    have h4 : Real.log N ≤ Real.sqrt N := by
      rw [Real.log_le_iff_le_exp hNpos]
      linarith
    calc (Real.log N)^2 ≤ (Real.sqrt N)^2 := pow_le_pow_left₀ hLpos.le h4 2
      _ = N := hss
  have hL2pos : 0 < (Real.log N)^2 := by positivity
  have hK0ge : 2*(N:ℝ)/(Real.log N)^2 ≤ (⌈2*(N:ℝ)/(Real.log N)^2⌉₊ : ℝ) := Nat.le_ceil _
  have hK0lt : (⌈2*(N:ℝ)/(Real.log N)^2⌉₊ : ℝ) < 2*N/(Real.log N)^2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  set K0 := ⌈2*(N:ℝ)/(Real.log N)^2⌉₊ with hK0
  have hK0r : (0:ℝ) < K0 := lt_of_lt_of_le (by positivity) hK0ge
  have hK0pos : 0 < K0 := by exact_mod_cast hK0r
  refine ⟨(range (2*N)).filter (fun k => k < K0 ∨ 2*N < k + K0), filter_subset _ _, ?_, ?_⟩
  · have hc : ((range (2*N)).filter (fun k => k < K0 ∨ 2*N < k + K0)).card ≤ 2*K0 := by
      calc _ ≤ (range K0 ∪ Ico (2*N+1-K0) (2*N)).card := by
            apply card_le_card
            intro k hk
            simp only [mem_filter, mem_range, mem_union, mem_Ico] at hk ⊢
            omega
        _ ≤ (range K0).card + (Ico (2*N+1-K0) (2*N)).card := card_union_le _ _
        _ ≤ 2*K0 := by
            simp only [card_range, Nat.card_Ico]
            omega
    have hcr : (((range (2*N)).filter (fun k => k < K0 ∨ 2*N < k + K0)).card : ℝ) ≤ 2*K0 := by
      exact_mod_cast hc
    have h1 : 1 ≤ (N:ℝ)/(Real.log N)^2 := by
      rw [le_div_iff₀ hL2pos]
      linarith
    have e1 : 2*(N:ℝ)/(Real.log N)^2 = 2*((N:ℝ)/(Real.log N)^2) := by ring
    have e2 : 6*(N:ℝ)/(Real.log N)^2 = 6*((N:ℝ)/(Real.log N)^2) := by ring
    rw [e2]
    rw [e1] at hK0lt
    linarith
  · intro a b ha hb hab
    have hF : ∀ k ∈ (range (2*N)).filter (fun k => k < K0 ∨ 2*N < k + K0),
        ah N a k = ah N b k := by
      intro k hk
      have := hab k hk
      rw [ah_eq, ah_eq] at this
      exact this
    have hdiff : (2*N:ℂ) * (((∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N-i), a i * a j) -
        (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N-i), b i * b j) : ℝ) : ℂ) =
        ∑ k ∈ range (2*N), gam N k * (ah N a k ^ 2 - ah N b k ^ 2) := by
      rw [sform N a, sform N b, Complex.ofReal_sub, mul_sub, cform, cform, key N hN0 a,
        key N hN0 b, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hpt : ∀ k ∈ range (2*N), ‖gam N k * (ah N a k ^ 2 - ah N b k ^ 2)‖ ≤
        ((N:ℝ)/K0) * (‖ah N a k‖^2 + ‖ah N b k‖^2) := by
      intro k hk
      by_cases hkK : k < K0 ∨ 2*N < k + K0
      · rw [hF k (mem_filter.mpr ⟨hk, hkK⟩), sub_self, mul_zero, norm_zero]
        positivity
      · push_neg at hkK
        rw [norm_mul]
        apply mul_le_mul (gam_bound N hN0 K0 k hK0pos hkK.1 hkK.2) _ (norm_nonneg _)
          (by positivity)
        calc ‖ah N a k ^ 2 - ah N b k ^ 2‖ ≤ ‖ah N a k ^ 2‖ + ‖ah N b k ^ 2‖ :=
              norm_sub_le _ _
          _ = _ := by rw [norm_pow, norm_pow]
    have hpa := par_bound N hN0 a ha
    have hpb := par_bound N hN0 b hb
    set d := (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N-i), a i * a j) -
        (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N-i), b i * b j) with hd
    have hn1 : ‖(2*N:ℂ) * ((d:ℝ):ℂ)‖ = 2*N*|d| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      congr 1
      have : (2*N:ℂ) = ((2*N:ℝ):ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnorm : 2*N*|d| ≤ ((N:ℝ)/K0) * (2*N*N + 2*N*N) := by
      rw [← hn1, hdiff]
      calc ‖∑ k ∈ range (2*N), gam N k * (ah N a k ^ 2 - ah N b k ^ 2)‖
          ≤ ∑ k ∈ range (2*N), ‖gam N k * (ah N a k ^ 2 - ah N b k ^ 2)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ range (2*N), ((N:ℝ)/K0) * (‖ah N a k‖^2 + ‖ah N b k‖^2) :=
            Finset.sum_le_sum hpt
        _ = ((N:ℝ)/K0) * (∑ k ∈ range (2*N), ‖ah N a k‖^2 +
              ∑ k ∈ range (2*N), ‖ah N b k‖^2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ ((N:ℝ)/K0) * (2*N*N + 2*N*N) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have hNK : (N:ℝ)/K0 ≤ (Real.log N)^2/2 := by
      rw [div_le_iff₀ hK0r]
      have := (div_le_iff₀ hL2pos).mp hK0ge
      linarith
    have h5 : 2*N*|d| ≤ 2*N*(N*(Real.log N)^2) := by
      have h6 : ((N:ℝ)/K0) * (2*N*N + 2*N*N) ≤ ((Real.log N)^2/2) * (2*N*N + 2*N*N) :=
        mul_le_mul_of_nonneg_right hNK (by positivity)
      nlinarith
    exact le_of_mul_le_mul_left h5 (by positivity)

end EEX9U

namespace EEX9L

open Finset

lemma ok_arr (N M d : ℕ) (hM : 0 < M) (hN : 8*M*d+1 ≤ N) (t σ : Fin d → ℝ)
    (ht : ∀ m, |t m| ≤ 1) (hσ : ∀ m, |σ m| ≤ 1) (ε : ℝ) (hε : |ε| ≤ 1)
    (hkey : (6*M:ℝ) ≤ 50 * (Real.log (48*N/(6*M:ℝ)^2))^2)
    (hlog0 : 0 ≤ Real.log (48*N/(6*M:ℝ)^2)) :
    (∀ i ∈ Finset.Icc 1 N, |arr N M d t σ ε i| ≤ 1) ∧
    (∑ i ∈ Finset.Icc 1 N, arr N M d t σ ε i) = 0 ∧
    ∀ h ∈ Finset.Icc 1 N,
    (∑ x ∈ Finset.Icc 1 (N+h), (∑ j ∈ Finset.range h,
      if x-j ∈ Finset.Icc 1 N then arr N M d t σ ε (x-j) else 0)^2) ≤
    (100:ℝ)*h*N*(Real.log (2*(N:ℝ)/h))^2 := by
  refine ⟨fun i _ => arr_abs N M d hM hN t σ ht hσ ε hε i, arr_sum N M d hN t σ ε, ?_⟩
  intro h hh
  obtain ⟨hh1, hhN⟩ := Finset.mem_Icc.mp hh
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hM' : (0:ℝ) < 6*M := by linarith
  refine E_of_bound N h hh1 hhN (6*M) hM' hkey hlog0
    (fun x => ∑ j ∈ Finset.range h,
      if x-j ∈ Finset.Icc 1 N then arr N M d t σ ε (x-j) else 0) ?_ ?_
  · intro x
    calc |∑ j ∈ Finset.range h, (if x-j ∈ Finset.Icc 1 N then arr N M d t σ ε (x-j) else 0)|
        ≤ ∑ j ∈ Finset.range h, |if x-j ∈ Finset.Icc 1 N then arr N M d t σ ε (x-j) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range h, (1:ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · exact arr_abs N M d hM hN t σ ht hσ ε hε _
          · simp
      _ = h := by simp
  · intro x
    rw [window N M d hN t σ ε x h]
    have h1 := Q_abs N M d hM t σ ht hσ ε hε x
    have h2 := Q_abs N M d hM t σ ht hσ ε hε ((x-h:ℕ):ℤ)
    have h3 := abs_sub (Q N M d t σ ε x) (Q N M d t σ ε ((x-h:ℕ):ℤ))
    linarith

lemma lower (N : ℕ) (hL : 1600 ≤ Real.log N) (K : Finset ℕ)
    (hK : (K.card:ℝ) < 1/512*N/(Real.log N)^2) :
    ∃ a b : ℕ → ℝ,
      ((∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0 ∧
        ∀ h ∈ Finset.Icc 1 N,
        (∑ x ∈ Finset.Icc 1 (N+h), (∑ j ∈ Finset.range h,
          if x-j ∈ Finset.Icc 1 N then a (x-j) else 0)^2) ≤
        (100:ℝ)*h*N*(Real.log (2*(N:ℝ)/h))^2) ∧
      ((∀ i ∈ Finset.Icc 1 N, |b i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, b i) = 0 ∧
        ∀ h ∈ Finset.Icc 1 N,
        (∑ x ∈ Finset.Icc 1 (N+h), (∑ j ∈ Finset.range h,
          if x-j ∈ Finset.Icc 1 N then b (x-j) else 0)^2) ≤
        (100:ℝ)*h*N*(Real.log (2*(N:ℝ)/h))^2) ∧
      (∀ k ∈ K, (∑ j ∈ Finset.Icc 1 N, (a j:ℂ)*Complex.exp (Complex.I * ((Real.pi*k*j/N:ℝ):ℂ))) =
                (∑ j ∈ Finset.Icc 1 N, (b j:ℂ)*Complex.exp (Complex.I * ((Real.pi*k*j/N:ℝ):ℂ)))) ∧
      (N:ℝ)*(Real.log N)^2 < |(∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N-i), a i * a j) -
        (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N-i), b i * b j)| := by
  set L := Real.log N with hLdef
  have hN0 : (0:ℝ) < N := by
    by_contra h
    push Not at h
    have : (N:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
    rw [hLdef, this, Real.log_zero] at hL
    linarith
  have hN1 : 1 ≤ N := by
    have : (N:ℝ) ≠ 0 := hN0.ne'
    have : N ≠ 0 := by exact_mod_cast this
    omega
  have hL0 : 0 < L := by linarith
  set M := ⌊4*L^2⌋₊ with hMdef
  have hM1 : 4*L^2 - 1 < (M:ℝ) := by
    have := Nat.lt_floor_add_one (4*L^2)
    linarith
  have hM2 : (M:ℝ) ≤ 4*L^2 := Nat.floor_le (by positivity)
  have hM0 : 0 < M := by
    have : (0:ℝ) < M := by nlinarith
    exact_mod_cast this
  set d := (N-1)/(8*M) with hddef
  have hNd : 8*M*d + 1 ≤ N := by
    have h1 := Nat.div_mul_le_self (N-1) (8*M)
    have e : 8*M*d = (N-1)/(8*M)*(8*M) := by rw [hddef]; ring
    calc 8*M*d + 1 = (N-1)/(8*M)*(8*M) + 1 := by rw [e]
      _ ≤ (N-1) + 1 := Nat.add_le_add_right h1 1
      _ = N := Nat.sub_add_cancel hN1
  have hd : (N:ℝ) - 1 < 8*M*d + 8*M := by
    have h1 := Nat.div_add_mod (N-1) (8*M)
    have h2 := Nat.mod_lt (N-1) (show 0 < 8*M by omega)
    have h1' : ((8*M*((N-1)/(8*M)) + (N-1) % (8*M) : ℕ) : ℝ) = ((N-1 : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h2' : (((N-1) % (8*M) : ℕ) : ℝ) < ((8*M : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast [Nat.cast_sub hN1] at h1' h2'
    rw [← hddef] at h1'
    linarith
  have hN256 : 256 * L^2 ≤ N := by
    have h3 := Real.pow_div_factorial_le_exp L hL0.le 3
    rw [hLdef, Real.exp_log hN0] at h3
    norm_num [Nat.factorial] at h3
    nlinarith
  obtain ⟨hkey, hlog0⟩ := key_E N M hL hM0 hM2
  let Φ : (Fin d → ℝ) →ₗ[ℝ] (K → ℂ) :=
    { toFun := fun t k => ∑ m : Fin d, (t m : ℂ) * Gm N M d m k
      map_add' := by
        intro x y
        funext k
        simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
          Complex.real_smul, Finset.mul_sum, mul_assoc] }
  obtain ⟨t, hΦ, ht, hcount⟩ := vertex' Φ
  have hfr : Module.finrank ℝ (K → ℂ) = 2 * K.card := by
    rw [Module.finrank_pi_fintype]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, smul_eq_mul]
    ring
  rw [hfr] at hcount
  let σ : Fin d → ℝ := fun m => if 0 ≤ t m then 1 else -1
  have hσ : ∀ m, |σ m| ≤ 1 := by
    intro m
    simp only [σ]
    split_ifs <;> norm_num
  have hσt : ∀ m, σ m * t m = |t m| := by
    intro m
    simp only [σ]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  refine ⟨arr N M d t σ 1, arr N M d t σ (-1),
    ok_arr N M d hM0 hNd t σ ht hσ 1 (by norm_num) hkey hlog0,
    ok_arr N M d hM0 hNd t σ ht hσ (-1) (by norm_num) hkey hlog0, ?_, ?_⟩
  · intro k hk
    have h1 := F_diff N M d t σ k
    have hz : ∑ m : Fin d, (t m : ℂ) * Gm N M d m k = 0 := congrFun hΦ ⟨k, hk⟩
    rw [hz, mul_zero] at h1
    exact sub_eq_zero.mp h1
  · rw [S_arr N M d hNd t σ, Finset.sum_congr rfl (fun m _ => hσt m)]
    set cnt := (univ.filter (fun m => |t m| = 1)).card with hcnt
    have hsum : (cnt:ℝ) ≤ ∑ m : Fin d, |t m| := by
      calc (cnt:ℝ) = ∑ m ∈ univ.filter (fun m => |t m| = 1), |t m| := by
            rw [Finset.sum_congr rfl (fun m hm => (Finset.mem_filter.mp hm).2)]
            simp [hcnt]
        _ ≤ ∑ m : Fin d, |t m| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun m _ _ => abs_nonneg _)
    have hk : (d:ℝ) ≤ cnt + 2*(K.card:ℝ) := by exact_mod_cast hcount
    have hκ : (K.card:ℝ) * L^2 < N/512 := by
      have := (lt_div_iff₀ (by positivity : (0:ℝ) < L^2)).mp hK
      linarith
    have hmain := key_count N L M d cnt K.card hL hN256 hM1.le hM2 hd hk hκ (by positivity)
    have hM2pos : (0:ℝ) ≤ 4*(M:ℝ)^2 := by positivity
    have : 4*(M:ℝ)^2*cnt ≤ 4*(M:ℝ)^2 * ∑ m : Fin d, |t m| :=
      mul_le_mul_of_nonneg_left hsum hM2pos
    rw [abs_of_nonneg (by positivity)]
    linarith

end EEX9L

theorem Conjectures.TriangleLogSaving.X09 : (
open scoped Classical in
let ok := fun (B : ℝ) (N : ℕ) (a : ℕ → ℝ) =>
 (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0 ∧
 ∀ h ∈ Finset.Icc 1 N,
 (∑ x ∈ Finset.Icc 1 (N+h), (∑ j ∈ Finset.range h,
   if x-j ∈ Finset.Icc 1 N then a (x-j) else 0)^2) ≤
 B*h*N*(Real.log (2*(N:ℝ)/h))^2
let S := fun (N : ℕ) (a : ℕ → ℝ) =>
 ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N-i), a i * a j
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T : ℕ, 16 ≤ T ∧ ∀ N : ℕ, T ≤ N →
 let L := Real.log N
 let F := fun (a : ℕ → ℝ) (k : ℕ) => ∑ j ∈ Finset.Icc 1 N,
  (a j:ℂ)*Complex.exp (Complex.I * ((Real.pi*k*j/N:ℝ):ℂ))
 let good := fun K : Finset ℕ => K ⊆ Finset.range (2*N) ∧
  ∀ a b, ok 100 N a → ok 100 N b → (∀ k ∈ K, F a k = F b k) → |S N a-S N b| ≤ N*L^2
 (∀ K, good K → c*N/L^2 ≤ K.card) ∧ ∃ K, good K ∧ (K.card:ℝ) ≤ C*N/L^2) := by
  intro ok S
  refine ⟨1/512, 6, by norm_num, by norm_num, ⌈Real.exp 1600⌉₊ + 16, by omega, ?_⟩
  intro N hN L F good
  have hNexp : Real.exp 1600 ≤ N :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈Real.exp 1600⌉₊ ≤ N))
  have hL : 1600 ≤ Real.log N := by
    have := Real.log_le_log (Real.exp_pos 1600) hNexp
    rwa [Real.log_exp] at this
  have h16 : 16 ≤ N := by omega
  refine ⟨?_, ?_⟩
  · intro K hK
    obtain ⟨_, hg⟩ := hK
    by_contra hlt
    push Not at hlt
    obtain ⟨a, b, ha, hb, hF, hS⟩ := EEX9L.lower N hL K hlt
    exact absurd (hg a b ha hb hF) (not_le.mpr hS)
  · obtain ⟨K, hKsub, hKcard, hKgood⟩ := EEX9U.upper N h16
    refine ⟨K, ⟨hKsub, ?_⟩, hKcard⟩
    intro a b ha hb hF
    exact hKgood a b ha.1 hb.1 hF

