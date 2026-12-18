import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Selection

/- When U < u ≤ U + w, changing a window test at u to one at U can only
   affect multiples of d in a strip of length w at one of two endpoints.
   The following estimates charge the two strips once over the entire sum. -/
open scoped BigOperators Classical
open Finset
noncomputable section
namespace ShiftedPrimeWindow

variable {k H K u w U : ℕ} {ε x Δ : ℝ} {J J' J₀ : Finset ℕ}

lemma sum_choices_inv (B : Fin k → Finset ℕ) :
    ∑ m ∈ choices B, (1 : ℝ) / (valT m : ℝ) =
      ∏ i, ∑ n ∈ B i, (1 : ℝ) / (n : ℝ) := by
  rw [prod_univ_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [prod_div_distrib, prod_const_one, valT, Nat.cast_prod]

lemma harmonic_tau (k H : ℕ) (hH : 1 ≤ H) :
    ∑ d ∈ Icc 1 H, (tauK k d : ℝ) / (d : ℝ) ≤ (Real.log (H : ℝ) + 1) ^ k := by
  let B : Fin k → Finset ℕ := fun _ => Icc 1 H
  have hcount (d) (hd : d ∈ Icc 1 H) : tauK k d ≤ (fibre B d).card := by
    rw [tauK_eq_card_factorizationSet]
    refine card_le_card_of_injOn (fun m i => (m i : ℕ)) ?_ ?_
    · intro m hm
      obtain ⟨_,hp,he⟩ := mem_filter.mp hm
      refine mem_fibre.mpr ⟨mem_choices.mpr fun i => ?_,he⟩
      exact mem_Icc.mpr ⟨hp i,le_trans (Nat.le_of_lt_succ (m i).isLt) (mem_Icc.mp hd).2⟩
    · intro m _ n _ he
      exact funext fun i => Fin.ext (congrFun he i)
  calc
    _ ≤ ∑ d ∈ Icc 1 H, ∑ m ∈ fibre B d, (1 : ℝ) / (valT m : ℝ) := by
      refine sum_le_sum fun d hd => ?_
      rw [sum_congr rfl fun m hm => by rw [(mem_fibre.mp hm).2], sum_const, nsmul_eq_mul, mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcount d hd) (Nat.cast_nonneg _)
    _ = ∑ m ∈ (choices B).filter (fun m => valT m ∈ Icc 1 H), (1 : ℝ) / (valT m : ℝ) :=
      sum_fiberwise_eq_sum_filter _ _ valT _
    _ ≤ ∑ m ∈ choices B, (1 : ℝ) / (valT m : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [sum_choices_inv]
      have hh := harmonic_le_log_add_one H
      rw [max_eq_left (by exact_mod_cast hH : (1 : ℝ) ≤ H)] at hh
      simp only [B, prod_const, card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (by positivity) hh k

def narrow (w : ℕ) (x : ℝ) (u d : ℕ) : Prop :=
  d ≤ w ∧ x * (d : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ x * (d : ℝ) + (w : ℝ)

def edge (k w : ℕ) (x : ℝ) (u : ℕ) : ℝ :=
  ∑ d ∈ u.divisors, if narrow w x u d then (tauK k d : ℝ) else 0

lemma edge_nonneg (k w : ℕ) (x : ℝ) (u : ℕ) : 0 ≤ edge k w x u :=
  sum_nonneg fun _ _ => by split <;> positivity

lemma edge_le (k w : ℕ) (x : ℝ) (u : ℕ) : edge k w x u ≤ (tauK (k+1) u : ℝ) := by
  rw [← sum_tauK_divisors]
  exact sum_le_sum fun _ _ => by split <;> simp

lemma narrow_count (H w d : ℕ) (hd : 1 ≤ d) (x : ℝ) :
    (((Ioo 0 H).filter (fun u => d ∈ u.divisors ∧ narrow w x u d)).card : ℝ) ≤
      2 * (w : ℝ) / (d : ℝ) := by
  let S := (Ioo 0 H).filter (fun u => d ∈ u.divisors ∧ narrow w x u d)
  by_cases h : S.Nonempty
  · let a := S.min' h
    have ha : a ∈ S := min'_mem _ _
    obtain ⟨_,had,hdw,hlo,_⟩ := mem_filter.mp ha
    have hadv := Nat.dvd_of_mem_divisors had
    have hcard : S.card ≤ (Icc (a/d) (a/d+w/d)).card := by
      refine card_le_card_of_injOn (fun u => u / d) ?_ ?_
      · intro u hu
        have hau : a ≤ u := min'_le S u hu
        obtain ⟨_,hud,_,_,hhi⟩ := mem_filter.mp hu
        have hle : u ≤ a + w := by exact_mod_cast (show (u : ℝ) ≤ (a : ℝ) + w by linarith)
        have h1 : u / d - a / d ≤ w / d := by
          rw [Nat.le_div_iff_mul_le hd, Nat.sub_mul, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hud),
            Nat.div_mul_cancel hadv]
          omega
        exact mem_Icc.mpr ⟨Nat.div_le_div_right hau, by simpa only [add_comm (a/d)] using (Nat.sub_le_iff_le_add.mp h1)⟩
      · intro u hu v hv he
        have hdu := Nat.dvd_of_mem_divisors (mem_filter.mp hu).2.1
        have hdv := Nat.dvd_of_mem_divisors (mem_filter.mp hv).2.1
        exact (Nat.div_mul_cancel hdu).symm.trans ((congrArg (· * d) he).trans (Nat.div_mul_cancel hdv))
    rw [Nat.card_Icc, add_assoc, Nat.add_sub_cancel_left] at hcard
    have hc : S.card * d ≤ 2 * w := by
      have h1 : S.card ≤ w / d + 1 := hcard
      have h2 := Nat.mul_le_mul_right d h1
      rw [Nat.add_mul, one_mul] at h2
      have := Nat.div_mul_le_self w d
      omega
    exact (le_div_iff₀ (by exact_mod_cast hd : 0 < (d : ℝ))).mpr (by exact_mod_cast hc)
  · change (S.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
    positivity

lemma sum_edge (k w H : ℕ) (hH : 1 ≤ H) (x : ℝ) :
    ∑ u ∈ Ioo 0 H, edge k w x u ≤ 2 * (w : ℝ) * (Real.log (H : ℝ) + 1) ^ k := by
  have hexp (u) (hu : u ∈ Ioo 0 H) : edge k w x u =
      ∑ d ∈ Icc 1 H, if d ∈ u.divisors ∧ narrow w x u d then (tauK k d : ℝ) else 0 := by
    have hsub : u.divisors ⊆ Icc 1 H := by
      intro d hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        (Nat.le_of_dvd (mem_Ioo.mp hu).1 (Nat.dvd_of_mem_divisors hd)).trans (mem_Ioo.mp hu).2.le⟩
    exact sum_subset_zero_on_sdiff hsub (fun d hd => ite_eq_right fun hc => (mem_sdiff.mp hd).2 hc.1)
      fun d hd => by simp [hd]
  rw [sum_congr rfl hexp, sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_tau k H hH) (by positivity : 0 ≤ 2 * (w : ℝ)))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (narrow_count H w d (mem_Icc.mp hd).1 x)
    (Nat.cast_nonneg _)).trans_eq ?_
  ring

lemma frozen_change {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ (tauK k d : ℝ))
    (ε : ℝ) (H K : ℕ) (J' J₀ : Finset ℕ)
    (hu : u ≤ H) (hU : U ≤ u) (hw : u ≤ U + w) (hx : (H : ℝ) ≤ x * (w : ℝ)) (hx0 : 0 < x) :
    |frozen ε H K J' J₀ (gated x Δ u c) u - frozen ε H K J' J₀ (gated x Δ U c) u| ≤
      edge k w x u + edge k w (x * Δ) u := by
  rw [frozen, frozen, edge, edge, ← sum_sub_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have hU' : (U : ℝ) ≤ u := by exact_mod_cast hU
  have hw' : (u : ℝ) ≤ (U : ℝ) + w := by exact_mod_cast hw
  have hu' : (u : ℝ) ≤ H := by exact_mod_cast hu
  have hsmall (h : x * (d : ℝ) ≤ u) : d ≤ w := by
    have := (mul_le_mul_iff_right₀ hx0).mp (h.trans (hu'.trans hx))
    exact_mod_cast this
  have hmul : |(ArithmeticFunction.moebius (u/d) : ℝ) * c d| ≤ (tauK k d : ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul (abs_moebius_real_le_one _) (hc d) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hnn (y : ℝ) : 0 ≤ if narrow w y u d then (tauK k d : ℝ) else 0 := by
    split <;> positivity
  by_cases hp : picked ε H K J' J₀ (u / d)
  · simp only [hp, ↓reduceIte, gated]
    by_cases h1 : cutAt x Δ u d <;> by_cases h2 : cutAt x Δ U d
    · simp only [h1,h2,↓reduceIte,sub_self,abs_zero]
      exact add_nonneg (hnn x) (hnn _)
    · have hn : narrow w x u d := by
        refine ⟨hsmall h1.1,h1.1,?_⟩
        have hlt : (U : ℝ) < x * d := lt_of_not_ge fun hh => h2 ⟨hh,hU'.trans h1.2⟩
        linarith
      simp only [h1,h2,hn,↓reduceIte,mul_zero,sub_zero]
      exact hmul.trans (le_add_of_nonneg_right (hnn _))
    · have hn : narrow w (x*Δ) u d := by
        have hle := h2.1.trans hU'
        have hlt : x * Δ * (d : ℝ) < u := lt_of_not_ge fun hh => h1 ⟨hle,hh⟩
        exact ⟨hsmall hle,hlt.le,by linarith [h2.2]⟩
      simp only [h1,h2,hn,↓reduceIte,mul_zero,zero_sub,abs_neg]
      exact hmul.trans (le_add_of_nonneg_left (hnn _))
    · simp only [h1,h2,↓reduceIte,sub_self,abs_zero]
      exact add_nonneg (hnn x) (hnn _)
  · simp only [hp,↓reduceIte,sub_self,abs_zero]
    exact add_nonneg (hnn x) (hnn _)

def momentPower (k : ℕ) : ℕ := 16 + (k+1)^2

lemma reflected_moment (k H : ℕ) (hH : 4 ≤ H) :
    ∑ u ∈ Ioo 0 H, (tauK 2 (H - u) : ℝ) ^ 2 * (tauK (k+1) u : ℝ) ≤
      2 * (H : ℝ) * (Real.log (H : ℝ) + 1) ^ momentPower k := by
  let L := Real.log (H : ℝ)
  have hL := one_lt_log_of_four_le hH
  have h1 : (1 : ℝ) ≤ L + 1 := by unfold L; linarith
  have hmax : max (H : ℝ) 1 = (H : ℝ) := max_eq_left (by exact_mod_cast (show 1 ≤ H by omega))
  have hbase (j : ℕ) (hj : 1 ≤ j) (he : j - 1 ≤ momentPower k) :
      ∑ u ∈ Icc 1 H, (tauK j u : ℝ) ≤ (H : ℝ) * (L+1) ^ momentPower k := by
    have h := sum_tauK_le j H hj
    rw [hmax] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 he) (Nat.cast_nonneg _))
  have hrev : ∑ u ∈ Ioo 0 H, (tauK (2^4) (H-u) : ℝ) ≤ (H : ℝ) * (L+1) ^ momentPower k := by
    have hinj : Set.InjOn (fun u => H - u) (Ioo 0 H : Finset ℕ) := by
      intro a ha b hb he
      have := (mem_Ioo.mp ha).2
      have := (mem_Ioo.mp hb).2
      dsimp at he
      omega
    rw [← sum_image (f := fun v => (tauK (2^4) v : ℝ)) (g := fun u => H - u) hinj]
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)).trans
      (hbase (2^4) (by decide) (by unfold momentPower; omega))
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    have := (mem_Ioo.mp hu).2
    exact mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩
  have hdir : ∑ u ∈ Ioo 0 H, (tauK ((k+1)^2) u : ℝ) ≤ (H : ℝ) * (L+1) ^ momentPower k := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)).trans
      (hbase ((k+1)^2) (one_le_pow₀ (Nat.succ_pos _)) (by unfold momentPower; omega))
    intro u hu
    exact mem_Icc.mpr ⟨(mem_Ioo.mp hu).1, (mem_Ioo.mp hu).2.le⟩
  calc
    _ ≤ ∑ u ∈ Ioo 0 H, ((tauK (2^4) (H-u) : ℝ) + (tauK ((k+1)^2) u : ℝ)) := by
      refine sum_le_sum fun u hu => ?_
      have ha : (tauK 2 (H-u) : ℝ) ^ 4 ≤ (tauK (2^4) (H-u) : ℝ) := by
        exact_mod_cast tauK_pow_le 2 4 (H-u) (by have := (mem_Ioo.mp hu).2; omega)
      have hb : (tauK (k+1) u : ℝ) ^ 2 ≤ (tauK ((k+1)^2) u : ℝ) := by
        exact_mod_cast tauK_pow_le (k+1) 2 u (mem_Ioo.mp hu).1
      refine le_trans ?_ (add_le_add ha hb)
      nlinarith [sq_nonneg ((tauK 2 (H-u) : ℝ)^2 - (tauK (k+1) u : ℝ)),
        sq_nonneg ((tauK 2 (H-u) : ℝ)^2)]
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact (add_le_add hrev hdir).trans_eq (by unfold L; ring)

lemma weighted_edge_sq (k H w : ℕ) (hH : 4 ≤ H) (x : ℝ) :
    (∑ u ∈ Ioo 0 H, (tauK 2 (H-u) : ℝ) * edge k w x u) ^ 2 ≤
      4 * (H : ℝ) * (w : ℝ) * (Real.log (H : ℝ) + 1) ^ (momentPower k + k) := by
  have hL := one_lt_log_of_four_le hH
  have hL0 : 0 < Real.log (H : ℝ) := by linarith
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (Ioo 0 H)
    (f := fun u => (tauK 2 (H-u) : ℝ)^2 * (tauK (k+1) u : ℝ))
    (g := edge k w x) (fun _ _ => by positivity) (fun _ _ => edge_nonneg _ _ _ _) ?_).trans ?_
  · intro u _
    calc
      _ = (tauK 2 (H-u) : ℝ)^2 * edge k w x u * edge k w x u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (edge_le _ _ _ _) (sq_nonneg _)) (edge_nonneg _ _ _ _)
  · refine (mul_le_mul (reflected_moment k H hH) (sum_edge k w H (by omega) x)
      (sum_nonneg fun _ _ => edge_nonneg _ _ _ _) (by positivity)).trans_eq ?_
    rw [pow_add]
    ring

def lossPower (k : ℕ) (A Cβ : ℝ) : ℝ := 2 * (A + Cβ + (momentPower k + k : ℕ))

lemma weighted_edge (k H w : ℕ) (hH : 4 ≤ H) (x A Cβ : ℝ)
    (hw : (w : ℝ) ≤ 2 * (H : ℝ) / (Real.log (H : ℝ)) ^ (lossPower k A Cβ)) :
    (Real.log (H : ℝ)) ^ Cβ * (∑ u ∈ Ioo 0 H, (tauK 2 (H-u) : ℝ) * edge k w x u) ≤
      (4 * (2 : ℝ) ^ (momentPower k + k)) * (H : ℝ) / (Real.log (H : ℝ)) ^ A := by
  let L := Real.log (H : ℝ)
  let n := momentPower k + k
  have hL : 1 < L := one_lt_log_of_four_le hH
  have hL0 : 0 < L := by linarith
  have hH0 : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hp : L ^ lossPower k A Cβ = (L ^ A * L ^ Cβ * (L ^ n)) ^ 2 := by
    change L ^ (2 * (A + Cβ + (n : ℝ))) = _
    rw [mul_comm (2 : ℝ), Real.rpow_mul hL0.le, Real.rpow_two, Real.rpow_add hL0,
      Real.rpow_add hL0 A, Real.rpow_natCast]
  have hpow : (L+1)^n ≤ ((2 : ℝ)^n * L^n)^2 := by
    have h1 := pow_le_pow_left₀ (show 0 ≤ L+1 by linarith) (show L+1 ≤ 2*L by linarith) n
    rw [mul_pow] at h1
    exact h1.trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ hL.le)) (by decide))
  change (w : ℝ) ≤ 2 * (H : ℝ) / L ^ _ at hw
  rw [hp] at hw
  change L ^ Cβ * _ ≤ 4 * (2 : ℝ) ^ n * (H : ℝ) / L ^ A
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (weighted_edge_sq k H w hH x) (sq_nonneg (L ^ Cβ))).trans ?_
  calc
    _ ≤ (L ^ Cβ)^2 * (4 * (H : ℝ) * (2 * (H : ℝ) / (L ^ A * L ^ Cβ * L^n)^2) *
        (((2 : ℝ)^n * L^n)^2)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity))
        hpow (by show 0 ≤ (L+1)^n; positivity) (by positivity)) (sq_nonneg _)
    _ ≤ _ := by
      field_simp
      nlinarith

end ShiftedPrimeWindow
