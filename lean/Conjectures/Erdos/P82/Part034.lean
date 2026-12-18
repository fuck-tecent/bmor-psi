import Conjectures.Erdos.P82.Part033

section SourceRScaleLimit
namespace Bounty.Regular82.Residue
open Finset Real Filter DirectScale
open scoped Classical
noncomputable section
variable {A C M σ : ℝ} {τ : ℕ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tau_extension (hσ : 0 < σ)
    (hτ : (∃ t : ℝ, 0 < t ∧ t ≤ σ ∧ ∀ n, τ n = t) ∨
      (∃ b : ℝ, 0 < b ∧ ∀ n, τ n = (log (log n)) ^ (-b))) :
    ∃ f : ℝ → ℝ, (∀ n, τ n = f (log n)) ∧ Tiny (fun L => (f L)⁻¹) ∧
      ∀ᶠ L in atTop, 0 < f L ∧ f L ≤ σ := by
  rcases hτ with ⟨t,ht,ht',he⟩ | ⟨b,hb,he⟩
  · exact ⟨fun _ => t,he,Tiny.const (inv_pos.mpr ht).le,Eventually.of_forall fun _ => ⟨ht,ht'⟩⟩
  · refine ⟨fun L => log L ^ (-b), he, ?_, ?_⟩
    · apply (Tiny.log.rpow hb).mono
      filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
      have h := log_pos hL
      rw [rpow_neg h.le, inv_inv]
      exact ⟨(rpow_pos_of_pos h _).le,le_rfl⟩
    · have hlim := (tendsto_rpow_atTop hb).comp tendsto_log_atTop
      filter_upwards [eventually_gt_atTop (1:ℝ),
        hlim.eventually (eventually_ge_atTop (1/σ))] with L hL hu
      have h := log_pos hL
      rw [rpow_neg h.le]
      have hp := rpow_pos_of_pos h b
      refine ⟨inv_pos.mpr hp,?_⟩
      rw [← one_div, div_le_iff₀ hp]
      exact (div_le_iff₀ hσ).mp hu |>.trans_eq (mul_comm _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sample_growth {f : ℝ → ℝ} (hf : Tiny (fun L => (f L)⁻¹))
    (ht : ∀ᶠ L in atTop, 0 < f L ∧ f L ≤ σ) :
    ∀ᶠ n : ℕ in atTop, 0 < f (log n) ∧ f (log n) ≤ σ ∧
      8 ≤ f (log n) * log n / 32 := by
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbig := ((Tiny.const (by norm_num : (0:ℝ) ≤ 256)).mul hf) 1 one_pos
  filter_upwards [hlog.eventually ht, hlog.eventually hbig] with n h h'
  have hh : 256 * (f (log n))⁻¹ ≤ (log n)^((1:ℝ)) := h'.2
  rw [← div_eq_mul_inv,rpow_one,div_le_iff₀ h.1] at hh
  exact ⟨h.1,h.2,by linarith only [hh]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventual_binary_test (hg : Ent.GGMT 2 C) (hC : 1 ≤ C)
    (hA : 0 < A) (hσ : 0 < σ) (hσ' : σ ≤ 1) (M : ℝ)
    (hτ : (∃ t : ℝ, 0 < t ∧ t ≤ σ ∧ ∀ n, τ n = t) ∨
      (∃ b : ℝ, 0 < b ∧ ∀ n, τ n = (log (log n)) ^ (-b))) :
    ∀ᶠ D : ℝ in atTop, ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      let d := lengthScale D (τ n) (Ent.alpha C)
      let B := packetB A d
      let η := exp (-(log (log n) ^ M))
      let θ := cut 2 (τ n) η (rankRate C B)
      0 < θ ∧
      ∀ {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
        (G : SimpleGraph V) (W : Set V) (i : X ↪ V) (k : Y ↪ V),
        W.ncard = n → (∀ x, i x ∈ W) → (∀ y, k y ∈ W) →
        (n:ℝ)^(1-τ n/128) ≤ (Fintype.card X : ℝ) →
        ¬Pool.RefSplit G W ((n:ℝ)^(1-τ n/64)) ((n:ℝ)^(1-τ n/16))
          (K * (1 + log (1 / τ n)) * log n) η →
        ∀ {h : ℕ} (F : Finset (Fin h → X)), d ≤ h →
        (n:ℝ)^(-B) * (Fintype.card X : ℝ)^h ≤ F.card →
        ((univ.filter fun y => ¬TwoPopular (fun y x => incidence G 2 (k y) (i x)) F θ y).card : ℝ)
          < (n:ℝ)^(1-τ n/32) := by
  obtain ⟨f,he,hf,ht⟩ := tau_extension hσ hτ
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [packet_parameters hC hA] with D hD
  obtain ⟨K,hK,hparams⟩ := hD
  refine ⟨K,hK,?_⟩
  filter_upwards [sample_growth hf ht, eventually_gt_atTop (1:ℕ),
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with n h hn hL
  rw [← he] at h
  obtain ⟨hτ₀,hτ',hbig⟩ := h
  have hu := hτ'.trans hσ'
  obtain ⟨_,_,hr,hprefix⟩ := hparams _ hτ₀ hu
  have hB := packetB_nonneg hA (lengthScale D (τ n) (Ent.alpha C))
  have hη := exp_pos (-(log (log n) ^ M))
  have hη' := exp_le_one_iff.mpr (neg_nonpos.mpr (rpow_nonneg (log_nonneg hL) M))
  have hR : 0 ≤ rankRate C (packetB A (lengthScale D (τ n) (Ent.alpha C))) :=
    (by norm_num : (0:ℝ) ≤ 3).trans (rankRate_ge hC hB)
  refine ⟨cut_pos (by decide : 1 ≤ 2) hτ₀ hη hR,?_⟩
  intro V X Y _ _ _ G W i k hW hi hk hX hno h F hh hF
  exact binary_test G W i k F hg hC hB hτ₀ hu hη hη' hn hbig hW hi hk
    (hprefix h hh) hF hX hr hno
end
end Bounty.Regular82.Residue
end SourceRScaleLimit
section SourceRScaleFixed
namespace Bounty.Regular82.Residue
open Finset Real Filter DirectScale
open scoped Classical
noncomputable section
variable {m n h : ℕ} [NeZero m] {A B C ρ σ τ θ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventual_fixed_test (hm : 3 ≤ m) (hg : Ent.GGMT m C) (hC : 1 ≤ C)
    (hA : 0 < A) (hρ : 0 < ρ) (hσ : 0 < σ) (hσ' : σ ≤ 1/4) :
    ∀ᶠ d : ℕ in atTop,
      let B := packetB A d
      let θ := cut m σ (tolerance m ρ) (rankRate C B)
      0 < θ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
        (G : SimpleGraph V) (W : Set V) (i : X ↪ V) (k : Y ↪ V),
        W.ncard = n → Pool.Rich5 G W ρ σ → (∀ x, i x ∈ W) → (∀ y, k y ∈ W) →
        (n:ℝ)^(1-σ/128) ≤ (Fintype.card X : ℝ) →
        ∀ {h : ℕ} (F : Finset (Fin h → X)), d ≤ h →
        (n:ℝ)^(-B) * (Fintype.card X : ℝ)^h ≤ F.card →
        ((univ.filter fun y => ¬TwoPopular (fun y x => incidence G m (k y) (i x)) F θ y).card : ℝ)
          < (n:ℝ)^(1-σ/32) := by
  have hα := Ent.alpha_pos hC
  have hlim := (tendsto_rpow_neg_atTop (half_pos hα)).comp tendsto_natCast_atTop_atTop
  filter_upwards [prefix_packet hC hA, hlim.eventually (ge_mem_nhds hσ)] with d hd hs
  have hB := packetB_nonneg hA d
  have hR : 0 ≤ rankRate C (packetB A d) := by linarith only [rankRate_ge hC hB]
  refine ⟨cut_pos (by omega) hσ (tolerance_bounds hm hρ).1 hR,?_⟩
  filter_upwards [nonbinary_test hm hg hC hρ hσ hσ' hB] with n hn
  intro V X Y _ _ _ G W i k hW hr hi hk hX h F hh hF
  exact hn G W i k hW hr hi hk hX F (hd h hh σ hs) hF
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem density_step (hn : 1 < n) (B : ℝ) :
    (n:ℝ)^(-B) ≤ (n:ℝ)^(-(1/16:ℝ)) / (n:ℝ)^(B-1) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  rw [← rpow_sub (by linarith : 0 < (n:ℝ))]
  exact rpow_le_rpow_of_exponent_le hn'.le (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relax_pool (hn : 1 < n) (ht : 0 < τ) (hu : τ ≤ σ) :
    (n:ℝ)^(1-σ/128) ≤ (n:ℝ)^(1-τ/256) ∧
    (n:ℝ)^(1-σ/32) ≤ (n:ℝ)^(1-τ/32) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn.le
  exact ⟨rpow_le_rpow_of_exponent_le hn' (by linarith only [ht,hu]),
    rpow_le_rpow_of_exponent_le hn' (by linarith only [hu])⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TwoPopular.lower {X Y : Type} {J : Y → X → ZMod m} {F : Finset (Fin h → X)}
    {y : Y} {θ' : ℝ} (hpop : TwoPopular J F θ y) (hle : θ' ≤ θ) :
    TwoPopular J F θ' y := by
  obtain ⟨a,b,hab,ha,hb⟩ := hpop
  have ht := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg F.card)
  exact ⟨a,b,hab,ht.trans ha,ht.trans hb⟩
end
end Bounty.Regular82.Residue
end SourceRScaleFixed
section SourceRScaleTiny
namespace Bounty.Regular82.Residue
open Real Filter DirectScale
noncomputable section
variable {A C D M : ℝ} {τ : ℝ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cut_cost {x t P : ℝ} (hx : 0 < x) (ht : 0 < t) (ht' : t ≤ 1)
    (hP : 0 ≤ P) :
    0 ≤ -log (cut 2 t (exp (-x)) P) ∧
    -log (cut 2 t (exp (-x)) P) ≤ t⁻¹ + x + 16384 * (P+1) := by
  have hpos := cut_pos (by decide : 1 ≤ 2) ht (exp_pos (-x)) hP
  have he : cut 2 t (exp (-x)) P = t * exp (-x) / (16384 * (P+1)) := by
    norm_num [cut]
  have hu : cut 2 t (exp (-x)) P ≤ 1 := by
    rw [he, div_le_iff₀ (by positivity)]
    linarith only [hP, ht', mul_le_of_le_one_right ht.le
      (exp_le_one_iff.mpr (neg_nonpos.mpr hx.le))]
  refine ⟨neg_nonneg.mpr (log_nonpos hpos.le hu), ?_⟩
  rw [he, log_div (by positivity) (by positivity), log_mul ht.ne' (exp_pos _).ne', log_exp]
  have hb := log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [log_inv] at hb
  linarith only [hb, log_le_sub_one_of_pos (show 0 < 16384 * (P+1) by positivity)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rankRate_tiny (hA : 0 < A) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hτ : Tiny (fun L => (τ L)⁻¹)) (ht : ∀ᶠ L in atTop, 0 < τ L ∧ τ L ≤ 1) :
    Tiny (fun L => rankRate C (packetB A (lengthScale D (τ L) (Ent.alpha C)))) := by
  obtain ⟨K,hK,hbound⟩ := packet_rank_bound hC hA hD
  apply ((Tiny.const hK.le).mul hτ).mono
  filter_upwards [ht] with L hL
  have h := log_le_sub_one_of_pos (inv_pos.mpr hL.1)
  refine ⟨(by norm_num : (0:ℝ) ≤ 3).trans (rankRate_ge hC (packetB_nonneg hA _)),
    (hbound (τ L) hL.1 hL.2).trans ?_⟩
  rw [one_div]
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) hK.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cut_tiny (hA : 0 < A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hM : 0 < M)
    (hτ : Tiny (fun L => (τ L)⁻¹)) (ht : ∀ᶠ L in atTop, 0 < τ L ∧ τ L ≤ 1) :
    Tiny (fun L => -log (cut 2 (τ L) (exp (-(log L ^ M)))
      (rankRate C (packetB A (lengthScale D (τ L) (Ent.alpha C)))))) := by
  have hr := rankRate_tiny hA hC hD hτ ht
  have hb := (Tiny.const (by norm_num : (0:ℝ) ≤ 16384)).mul
    (hr.add (Tiny.const (by norm_num : (0:ℝ) ≤ 1)))
  apply ((hτ.add (Tiny.log.rpow hM)).add hb).mono
  filter_upwards [ht, eventually_gt_atTop (1:ℝ)] with L hL hl
  exact cut_cost (rpow_pos_of_pos (log_pos hl) M) hL.1 hL.2
    ((by norm_num : (0:ℝ) ≤ 3).trans (rankRate_ge hC (packetB_nonneg hA _)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lengthScale_tiny {α : ℝ} (hD : 1 ≤ D) (hα : 0 < α)
    (hτ : Tiny (fun L => (τ L)⁻¹)) (ht : ∀ᶠ L in atTop, 0 < τ L ∧ τ L ≤ 1) :
    Tiny (fun L => (lengthScale D (τ L) α : ℝ)) := by
  have h := (Tiny.const (show 0 ≤ D+1 by linarith)).mul
    (hτ.rpow (show 0 < 2/α by positivity))
  apply h.mono
  filter_upwards [ht] with L hL
  have hu := (lengthScale_bounds hD hL.1 hL.2 hα).2.1
  rw [neg_div, Real.rpow_neg hL.1.le, ← Real.inv_rpow hL.1.le] at hu
  exact ⟨Nat.cast_nonneg _,hu⟩
end
end Bounty.Regular82.Residue
end SourceRScaleTiny
section SourceRScaleActual
namespace Bounty.Regular82.Residue
open Finset Real Filter DirectScale
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def entropyConstant (m : ℕ) : ℝ := 64 * (m:ℝ)^3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entropyConstant_ge {m : ℕ} (hm : 2 ≤ m) : 1 ≤ entropyConstant m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    (1:ℝ) ≤ 64 * 2^3 := by norm_num
    _ ≤ 64 * (m:ℝ)^3 := by gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonbinary_obstruction {m : ℕ} [NeZero m] {ρ σ D : ℝ} (hm : 3 ≤ m)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hσ' : σ ≤ 1/4) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
      (G : SimpleGraph V) (W : Set V) (i : X ↪ V) (k : Y ↪ V),
      W.ncard = n → Pool.Rich5 G W ρ σ → (∀ x, i x ∈ W) → (∀ y, k y ∈ W) →
      ∀ d : ℕ, (d : ℝ) ≤ D * log n →
      RectangleFree (fun y x => incidence G m (k y) (i x)) d
        ((n:ℝ)^(1-σ/64)) (tolerance m ρ) ((n:ℝ)^(1-σ/16)) :=
  eventual_nonbinary_free hm (Marton.ggmt (show 2 ≤ m by omega))
    (entropyConstant_ge (by omega)) hρ hσ hσ' hD
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_test {m n h : ℕ} [NeZero m] {X Y : Type} [Fintype X] [Fintype Y]
    (A : Y → X → ZMod m) (F : Finset (Fin h → X)) {B σ η : ℝ}
    (hm : 2 ≤ m) (hB : 0 ≤ B) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1) (hn : 1 < n) (hmn : m ≤ n)
    (hA : 8 ≤ σ * log n / 32)
    (hd : PrefixOK (entropyConstant m) B σ h)
    (hF : (n:ℝ)^(-B) * (Fintype.card X : ℝ)^h ≤ F.card)
    (hX : (n:ℝ)^(1-σ/128) ≤ (Fintype.card X : ℝ))
    (hN : (Fintype.card X : ℝ) ≤ n)
    (hno : RectangleFree A ⌊rankRate (entropyConstant m) B * log n⌋₊
      ((n:ℝ)^(1-σ/64)) η ((n:ℝ)^(1-σ/16))) :
    ((univ.filter fun y => ¬TwoPopular A F
      (cut m σ η (rankRate (entropyConstant m) B)) y).card : ℝ) < (n:ℝ)^(1-σ/32) := by
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  exact scaled_test A F (Marton.ggmt hm) (entropyConstant_ge hm) hB hσ hσ' hη hη'
    hn (log_le_log hm₀ (by exact_mod_cast hmn)) hA hd hF hX hN hno
end
end Bounty.Regular82.Residue
end SourceRScaleActual
section SourceRScaleBound
namespace Bounty.Regular82.Residue
open Finset Real Filter DirectScale
open scoped Classical
noncomputable section
variable {m n h : ℕ} [NeZero m] {A B ρ σ θ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem test_packet {X Y : Type} [Fintype X] [Fintype Y]
    (F : Y → X → Prop) {θ' U γ : ℝ} {M : ℕ}
    (hn : 1 < n) (hγ : 2^h * γ ≤ θ') (hθ : θ' ≤ θ)
    (hU : (n:ℝ)^(1-σ/32) ≤ U)
    (htest : ∀ S : Finset (Fin h → X),
      (n:ℝ)^(-B) * (Fintype.card X : ℝ)^h ≤ S.card →
      ((univ.filter fun y => ¬TwoPopular (m := m)
        (fun y x => if F y x then 1 else 0) S θ y).card : ℝ) < (n:ℝ)^(1-σ/32)) :
    Packet.ResidueBound F h m M γ ((n:ℝ)^(-(1/16:ℝ))) ((n:ℝ)^(B-1)) θ' U := by
  intro _ _
  refine ⟨hγ,?_⟩
  intro S _ hs
  have hd := (mul_le_mul_of_nonneg_right (density_step hn B)
    (show 0 ≤ (Fintype.card X : ℝ)^h by positivity)).trans hs
  refine le_trans ?_ ((htest S hd).le.trans hU)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro hh
  exact (mem_filter.mp hy).2 (TwoPopular.lower hh hθ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventual_fixed_bound (hm : 3 ≤ m) (hA : 0 < A)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hσ' : σ ≤ 1/4) :
    ∀ᶠ d : ℕ in atTop,
      let B := packetB A d
      let θ := cut m σ (tolerance m ρ) (rankRate (entropyConstant m) B)
      0 < θ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
        (G : SimpleGraph V) (W : Set V) (i : X ↪ V) (k : Y ↪ V),
        W.ncard = n → Pool.Rich5 G W ρ σ → (∀ x, i x ∈ W) → (∀ y, k y ∈ W) →
        ∀ τ : ℝ, 0 < τ → τ ≤ σ → (n:ℝ)^(1-τ/256) ≤ (Fintype.card X : ℝ) →
        ∀ (h M : ℕ) (γ θ' : ℝ), d ≤ h → 2^h * γ ≤ θ' → θ' ≤ θ →
          Packet.ResidueBound (fun y x => G.Adj (i x) (k y)) h m M γ
            ((n:ℝ)^(-(1/16:ℝ))) ((n:ℝ)^(B-1)) θ' ((n:ℝ)^(1-τ/32)) := by
  have hm' : 2 ≤ m := by omega
  have ha := eventual_fixed_test hm (Marton.ggmt hm') (entropyConstant_ge hm') hA hρ hσ hσ'
  filter_upwards [ha] with d hd
  refine ⟨hd.1,?_⟩
  filter_upwards [hd.2, eventually_gt_atTop (1:ℕ)] with n hh hn
  intro V X Y _ _ _ G W i k hW hr hi hk τ ht hu hX h M γ θ' hlen hγ hθ
  obtain ⟨hp,hU⟩ := relax_pool hn ht hu
  exact test_packet _ hn hγ hθ hU (fun S hs =>
    hh G W i k hW hr hi hk (hp.trans hX) S hlen hs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventual_binary_bound {τ : ℕ → ℝ}
    (hA : 0 < A) (hσ : 0 < σ) (hσ' : σ ≤ 1) (M : ℝ)
    (hτ : (∃ t : ℝ, 0 < t ∧ t ≤ σ ∧ ∀ n, τ n = t) ∨
      (∃ b : ℝ, 0 < b ∧ ∀ n, τ n = (log (log n)) ^ (-b))) :
    ∀ᶠ D : ℝ in atTop, ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      let d := lengthScale D (τ n) (Ent.alpha (entropyConstant 2))
      let B := packetB A d
      let η := exp (-(log (log n) ^ M))
      let θ := cut 2 (τ n) η (rankRate (entropyConstant 2) B)
      0 < θ ∧
      ∀ {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
        (G : SimpleGraph V) (W : Set V) (i : X ↪ V) (k : Y ↪ V),
        W.ncard = n → (∀ x, i x ∈ W) → (∀ y, k y ∈ W) →
        (n:ℝ)^(1-τ n/256) ≤ (Fintype.card X : ℝ) →
        ¬Pool.RefSplit G W ((n:ℝ)^(1-τ n/64)) ((n:ℝ)^(1-τ n/16))
          (K * (1 + log (1 / τ n)) * log n) η →
        ∀ (h Q : ℕ) (γ θ' : ℝ), d ≤ h → 2^h * γ ≤ θ' → θ' ≤ θ →
          Packet.ResidueBound (fun y x => G.Adj (i x) (k y)) h 2 Q γ
            ((n:ℝ)^(-(1/16:ℝ))) ((n:ℝ)^(B-1)) θ' ((n:ℝ)^(1-τ n/32)) := by
  have ha := eventual_binary_test (Marton.ggmt (by decide : 2 ≤ 2))
    (entropyConstant_ge le_rfl) hA hσ hσ' M hτ
  obtain ⟨f,he,hf,ht⟩ := tau_extension hσ hτ
  filter_upwards [ha] with D hD
  obtain ⟨K,hK,hk⟩ := hD
  refine ⟨K,hK,?_⟩
  filter_upwards [hk, sample_growth hf ht, eventually_gt_atTop (1:ℕ)] with n hh ht' hn
  rw [← he] at ht'
  refine ⟨hh.1,?_⟩
  intro V X Y _ _ _ G W i k hW hi hk hX hno h Q γ θ' hlen hγ hθ
  have hp := (relax_pool hn ht'.1 le_rfl).1
  exact test_packet _ hn hγ hθ le_rfl (fun S hs =>
    hh.2 G W i k hW hi hk (hp.trans hX) hno S hlen hs)
end
end Bounty.Regular82.Residue
end SourceRScaleBound
section SourcePacketSized
namespace Bounty.Regular82.Packet
open DirectScale Finset
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] {I : P → Type} [∀ i, Fintype (I i)]
variable {d D M K s : ℕ} {β : ℝ} {r tag p : P → ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def volume (I : P → Type) [∀ i, Fintype (I i)] (tag : P → ℕ) (q : ℕ) :=
  ∑ i ∈ univ.filter (fun i => tag i = q), Fintype.card (I i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem volume_le (tag : P → ℕ) (q : ℕ) (h : ∀ i, Fintype.card (I i) ≤ 2*d) :
    volume I tag q ≤ (univ.filter (fun i => tag i = q)).card * (2*d) := by
  unfold volume
  simpa using sum_le_sum (s := univ.filter fun i => tag i = q) (fun i _ => h i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supply_of_volume (hd : 1 ≤ d) (hN : 2 * need M K ≤ d) (hD : 1 ≤ D)
    (h : ∀ i, Fintype.card (I i) ≤ 2*d)
    (hfirst : ∀ i, tag i = 0 → 2*r i < Fintype.card (I i) ∧ 2*r i+1 ≤ M)
    (hv : copies D d ≤ volume I tag 0)
    (hq : ∀ q, Nat.Prime q → q ≤ M → copies D d ≤ volume I tag q) :
    Supply I r tag M (2*d) K := by
  constructor
  · have h0 := (many_copies hd hN hD (hv.trans (volume_le tag 0 h)) le_rfl).1
    refine h0.trans (card_le_card ?_)
    intro i hi
    obtain ⟨hi, hm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, hm, hfirst i hm⟩
  · intro q hp hm
    exact (many_copies hd hN hD ((hq q hp hm).trans (volume_le tag q h)) le_rfl).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sized_of_volume (hβ : 0 < β) (hu : β ≤ 1)
    (hd : 1 ≤ d) (hN : 2 * need M (reserve β) ≤ d) (hD : 1 ≤ D)
    (hl : 2*(reserve β:ℝ)*(6*M+6)/β ≤ d)
    (h : ∀ i, Fintype.card (I i) ≤ 2*d)
    (hp : ∀ i, 0 < p i ∧ p i ≤ Fintype.card (I i))
    (hsmall : ∀ i, (r i:ℝ) ≤ β/100*p i)
    (hr : ∀ i, (r i:ℝ) ≤ β/100*β/100*Fintype.card (I i))
    (hfirst : ∀ i, tag i = 0 → 2*r i+1 ≤ M)
    (hv : copies D d ≤ volume I tag 0)
    (hq : ∀ q, Nat.Prime q → q ≤ M → copies D d ≤ volume I tag q) :
    Sized I β p r tag M (2*d) (reserve β) := by
  have hcard : volume I tag 0 ≤ Fintype.card (Σ i, I i) := by
    rw [Fintype.card_sigma]
    exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hh : d^3 ≤ Fintype.card (Σ i, I i) := by
    refine le_trans ?_ (hv.trans hcard)
    exact (Nat.pow_le_pow_right hd (show 3 ≤ 5 by decide)).trans
      (by simpa [copies] using Nat.mul_le_mul_right (d^5) hD)
  obtain ⟨hpos, hmult, _⟩ := reserve_bounds hβ hu
  refine ⟨hβ, by omega, h, hpos, hmult, hp, ?_,
    reserve_margin r (fun i => Fintype.card (I i)) hβ hu hd hh hl
      (Fintype.card_sigma.symm) hr, supply_of_volume hd hN hD h ?_ hv hq⟩
  · intro i
    exact (hsmall i).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  · intro i hi
    refine ⟨?_, hfirst i hi⟩
    have h1 : 0 < (p i : ℝ) := by exact_mod_cast (hp i).1
    have h2 : (p i : ℝ) ≤ Fintype.card (I i) := by exact_mod_cast (hp i).2
    exact_mod_cast (show 2*(r i:ℝ) < Fintype.card (I i) by
      linarith only [h1,h2,hsmall i,mul_le_mul_of_nonneg_right hu h1.le])
end
end Bounty.Regular82.Packet
end SourcePacketSized
section SourcePacketCopies
namespace Bounty.Regular82.Packet
open scoped Classical
open DirectScale Finset
noncomputable section
variable {J : Type} [Fintype J] {I : J → Type} [∀ i, Fintype (I i)]
variable {d D M K : ℕ} {β : ℝ} {r tag p c : J → ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem copies_volume {q : ℕ} {j : J} (hj : tag j = q) :
    c j * Fintype.card (I j) ≤
      volume (fun a : Σ i, Fin (c i) => I a.1) (fun a => tag a.1) q := by
  rw [volume, sum_filter, Fintype.sum_sigma]
  refine le_trans ?_ (single_le_sum (f := fun i => ∑ _ : Fin (c i),
    if tag i = q then Fintype.card (I i) else 0) (fun _ _ => Nat.zero_le _) (mem_univ j))
  simp [hj]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_repeated (I : J → Type) [∀ i, Fintype (I i)] (c : J → ℕ) :
    Fintype.card (Σ a : Σ i, Fin (c i), I a.1) = ∑ i, c i * Fintype.card (I i) := by
  rw [Fintype.card_sigma, Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  change (∑ _ : Fin (c i), Fintype.card (I i)) = _
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sized_copies (hβ : 0 < β) (hu : β ≤ 1)
    (hd : 1 ≤ d) (hN : 2 * need M (reserve β) ≤ d) (hD : 1 ≤ D)
    (hl : 2*(reserve β:ℝ)*(6*M+6)/β ≤ d)
    (h : ∀ i, Fintype.card (I i) ≤ 2*d)
    (hp : ∀ i, 0 < p i ∧ p i ≤ Fintype.card (I i))
    (hsmall : ∀ i, (r i:ℝ) ≤ β/100*p i)
    (hr : ∀ i, (r i:ℝ) ≤ β/100*β/100*Fintype.card (I i))
    (hfirst : ∀ i, tag i = 0 → 2*r i+1 ≤ M)
    (hv : ∃ i, tag i = 0 ∧ copies D d ≤ c i * Fintype.card (I i))
    (hq : ∀ q, Nat.Prime q → q ≤ M → ∃ i,
      tag i = q ∧ copies D d ≤ c i * Fintype.card (I i)) :
    Sized (fun a : Σ i, Fin (c i) => I a.1) β (fun a => p a.1) (fun a => r a.1)
      (fun a => tag a.1) M (2*d) (reserve β) := by
  refine sized_of_volume (I := fun a : Σ i, Fin (c i) => I a.1)
    (p := fun a => p a.1) (r := fun a => r a.1) (tag := fun a => tag a.1)
    hβ hu hd hN hD hl (fun i => h i.1) (fun i => hp i.1)
    (fun i => hsmall i.1) (fun i => hr i.1) (fun i => hfirst i.1) ?_ ?_
  · obtain ⟨i, hi, hv⟩ := hv
    exact hv.trans (copies_volume (I := I) (c := c) hi)
  · intro q hq' hm
    obtain ⟨i, hi, hv⟩ := hq q hq' hm
    exact hv.trans (copies_volume (I := I) (c := c) hi)
end
end Bounty.Regular82.Packet
end SourcePacketCopies
section SourcePacketLayout
namespace Bounty.Regular82.Packet
open scoped Classical
open DirectScale Finset Selection.Spec
noncomputable section
variable {T : Type} [Fintype T] {L : Option T → Type} [∀ i, Fintype (L i)]
variable (J : ∀ i, L i → Type) [∀ i l, Fintype (J i l)]
variable (d : Option T → ℕ) (i₀ : T) (D : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fixedUnit (d : Option T → ℕ) := ∏ i : T, (2*d (some i)).factorial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixedUnit_pos : 1 ≤ fixedUnit d :=
  Nat.succ_le_of_lt (prod_pos (fun i _ => Nat.factorial_pos _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fixedVolume (i : T) (b : L none) : ℕ :=
  copies D (d none) +
    if i = i₀ then
      (4*d none + Fintype.card T - Fintype.card (J none b)) * copies D (d none)
    else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fixedCopies (i : T) (b : L none) (l : L (some i)) : ℕ :=
  fixedVolume J d i₀ D i b / Fintype.card (J (some i) l)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixedVolume_ge (i : T) (b : L none) :
    copies D (d none) ≤ fixedVolume J d i₀ D i b := Nat.le_add_right _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem layout_fits (hdiv : fixedUnit d ∣ D) (hpos : ∀ i, 0 < d i)
    (hlen : ∀ i l, d i ≤ Fintype.card (J i l) ∧ Fintype.card (J i l) ≤ 2*d i) :
    Fits J (copies D (d none)) (fixedCopies J d i₀ D) (fixedVolume J d i₀ D)
      (DirectScale.length D (Fintype.card T) (d none)) := by
  constructor
  · intro b
    have he : Fintype.card (J none b) + Fintype.card T +
        (4*d none + Fintype.card T - Fintype.card (J none b)) = 4*d none + 2*Fintype.card T := by
      have := (hlen none b).2
      omega
    unfold fixedVolume DirectScale.length
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_ite_eq', ite_eq_left (mem_univ _)]
    rw [← he]
    ring
  · intro i b l
    let a := Fintype.card (J (some i) l)
    have ha : a ∣ (2*d (some i)).factorial :=
      Nat.dvd_factorial ((hpos _).trans_le (hlen _ l).1) (hlen _ l).2
    have hdvd : (2*d (some i)).factorial ∣ fixedUnit d :=
      dvd_prod_of_mem (fun j => (2 * d (some j)).factorial) (mem_univ i)
    have hc : a ∣ copies D (d none) := dvd_mul_of_dvd_left (ha.trans (hdvd.trans hdiv)) _
    unfold fixedCopies
    apply Nat.div_mul_cancel
    unfold fixedVolume
    apply dvd_add hc
    split
    · exact dvd_mul_of_dvd_right hc _
    · exact dvd_zero _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem layout_repeated (hdiv : fixedUnit d ∣ D) (hpos : ∀ i, 0 < d i)
    (hlen : ∀ i l, d i ≤ Fintype.card (J i l) ∧ Fintype.card (J i l) ≤ 2*d i)
    (a : Lengths L) (i : Option T) :
    copies D (d none) ≤ mult (copies D (d none)) (fixedCopies J d i₀ D) a i *
      Fintype.card (J i (chosen a i)) := by
  cases i with
  | none =>
    exact Nat.le_mul_of_pos_right _ ((hpos none).trans_le (hlen none a.1).1)
  | some i =>
    exact (fixedVolume_ge J d i₀ D i a.1).trans_eq
      ((layout_fits J d i₀ D hdiv hpos hlen).exactCopies i a.1 (a.2 i)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem layout_sized {p r tag : Option T → ℕ} {M : ℕ} {β : ℝ}
    (hdiv : fixedUnit d ∣ D) (hpos : ∀ i, 0 < d i)
    (hlen : ∀ i l, d i ≤ Fintype.card (J i l) ∧ Fintype.card (J i l) ≤ 2*d i)
    (hmax : ∀ i, d i ≤ d none)
    (hβ : 0 < β) (hu : β ≤ 1)
    (hN : 2 * need M (reserve β) ≤ d none) (hD : 1 ≤ D)
    (hl : 2*(reserve β:ℝ)*(6*M+6)/β ≤ d none)
    (hp : ∀ i, 0 < p i ∧ p i ≤ d i)
    (hsmall : ∀ i, (r i:ℝ) ≤ β/100*p i)
    (hr : ∀ i, (r i:ℝ) ≤ β/100*β/100*d i)
    (hfirst : ∀ i, tag i = 0 → 2*r i+1 ≤ M)
    (htag : tag (some i₀) = 0)
    (hmods : ∀ q, Nat.Prime q → q ≤ M → ∃ i, tag i = q)
    (a : Lengths L) :
    Sized (Slot J (copies D (d none)) (fixedCopies J d i₀ D) a) β
      (fun k => p k.1) (fun k => r k.1) (fun k => tag k.1)
      M (2*d none) (reserve β) := by
  let I := fun i => J i (chosen a i)
  let c := mult (copies D (d none)) (fixedCopies J d i₀ D) a
  have hv := layout_repeated J d i₀ D hdiv hpos hlen a
  refine sized_copies (I := I) (c := c) (tag := tag) (r := r) (p := p)
    hβ hu (hpos none) hN hD hl ?_ ?_ hsmall ?_ hfirst ⟨some i₀, htag, hv _⟩ ?_
  · exact fun i => (hlen i _).2.trans (Nat.mul_le_mul_left 2 (hmax i))
  · exact fun i => ⟨(hp i).1, (hp i).2.trans (hlen i _).1⟩
  · intro i
    exact (hr i).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hlen i _).1)
      (by positivity))
  · intro q hq hm
    obtain ⟨i, hi⟩ := hmods q hq hm
    exact ⟨i,hi,hv i⟩
end
end Bounty.Regular82.Packet
end SourcePacketLayout
section SourcePacketParameters
namespace Bounty.Regular82.Packet
open DirectScale Selection.Spec Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Parameters {T : Type} [Fintype T] (d : Option T → ℕ) (i₀ : T) (D : ℕ)
    (p r tag : Option T → ℕ) (M : ℕ) (β : ℝ) : Prop where
  hdiv : fixedUnit d ∣ D
  hpos : ∀ i, 0 < d i
  hmax : ∀ i, d i ≤ d none
  hβ : 0 < β
  hu : β ≤ 1
  hN : 2 * need M (reserve β) ≤ d none
  hD : 1 ≤ D
  hl : 2*(reserve β:ℝ)*(6*M+6)/β ≤ d none
  hp : ∀ i, 0 < p i ∧ p i ≤ d i
  hsmall : ∀ i, (r i:ℝ) ≤ β/100*p i
  hr : ∀ i, (r i:ℝ) ≤ β/100*β/100*d i
  hfirst : ∀ i, tag i = 0 → 2*r i+1 ≤ M
  htag : tag (some i₀) = 0
  hmods : ∀ q, Nat.Prime q → q ≤ M → ∃ i, tag i = q
namespace Parameters
variable {T : Type} [Fintype T] {d p r tag : Option T → ℕ} {i₀ : T} {D M : ℕ} {β : ℝ}
  (h : Parameters d i₀ D p r tag M β) {L : Option T → Type} [∀ i, Fintype (L i)]
  (J : ∀ i, L i → Type) [∀ i l, Fintype (J i l)]
  (hlen : ∀ i l, d i ≤ Fintype.card (J i l) ∧ Fintype.card (J i l) ≤ 2*d i)
include h hlen in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem layout :
    Fits J (copies D (d none)) (fixedCopies J d i₀ D) (fixedVolume J d i₀ D)
      (DirectScale.length D (Fintype.card T) (d none)) ∧
    ∀ a : Lengths L,
      Sized (Slot J (copies D (d none)) (fixedCopies J d i₀ D) a) β
        (fun k => p k.1) (fun k => r k.1) (fun k => tag k.1)
        M (2*d none) (reserve β) :=
  ⟨layout_fits J d i₀ D h.hdiv h.hpos hlen,
    layout_sized J d i₀ D h.hdiv h.hpos hlen h.hmax h.hβ h.hu h.hN h.hD h.hl
      h.hp h.hsmall h.hr h.hfirst h.htag h.hmods⟩
include h hlen in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem widths (a : Lengths L) :
    let R := copies D (d none)
    let c := fixedCopies J d i₀ D
    let H := DirectScale.length D (Fintype.card T) (d none)
    Fintype.card (Index R c a) ≤ H ∧
      ∀ k, 0 < Fintype.card (Slot J R c a k) ∧ Fintype.card (Slot J R c a k) ≤ H := by
  let R := copies D (d none)
  let c := fixedCopies J d i₀ D
  let f := fun k : Index R c a => Fintype.card (Slot J R c a k)
  let H := DirectScale.length D (Fintype.card T) (d none)
  have hf : ∀ k, 0 < f k := fun k =>
    (h.hpos k.1).trans_le (hlen k.1 (chosen a k.1)).1
  have he : ∑ k, f k = H := by
    have hsum := Selection.Spec.total_positions (h.layout J hlen).1 a
    rw [Fintype.card_sigma] at hsum
    exact hsum
  change Fintype.card (Index R c a) ≤ H ∧ ∀ k, 0 < f k ∧ f k ≤ H
  rw [← he]
  constructor
  · simpa using sum_le_sum (s := univ) (fun k _ => (show 1 ≤ f k from hf k))
  · exact fun k => ⟨hf k, single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ k)⟩
end Parameters
end
end Bounty.Regular82.Packet
end SourcePacketParameters
section SourceRScaleTypes
namespace Bounty.Regular82.Residue
open Real Filter DirectScale
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FixedKind (Q : ℕ) := Option {q : Fin (Q+1) // 3 ≤ q.val ∧ q.val.Prime}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def kindTag {Q : ℕ} : Option (FixedKind Q) → ℕ
  | none => 2
  | some none => 0
  | some (some q) => q.val.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kind_primes {Q : ℕ} (q : ℕ) (hq : q.Prime) (hQ : q ≤ Q) :
    ∃ i : Option (FixedKind Q), kindTag i = q := by
  by_cases h : q = 2
  · exact ⟨none,h.symm⟩
  have hu := hq.two_le
  exact ⟨some (some ⟨⟨q,by omega⟩,by change 3 ≤ q; omega,hq⟩),rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kind_zero {Q : ℕ} (i : Option (FixedKind Q)) (h : kindTag i = 0) :
    i = some none := by
  rcases i with _ | (_ | q)
  · contradiction
  · rfl
  · have hl := q.property.1
    change q.val.val = 0 at h
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure TypeChoice where
  Q : ℕ
  D : ℕ
  d : ℝ → Option (FixedKind Q) → ℕ
  W : ℝ → ℝ
  K : ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def TypeChoice.H (s : TypeChoice) (L : ℝ) :=
  DirectScale.length s.D (Fintype.card (FixedKind s.Q)) (s.d L none)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def TypeChoice.γ (s : TypeChoice) (L : ℝ) := exp (-(s.W L))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure ScaleOK (A β : ℝ) (d₀ d : ℕ) : Prop where
  lower : d₀ ≤ d
  priority_bounds : 0 < priority d ∧ priority d ≤ d
  small : (radius A d:ℝ) ≤ β/100 * priority d
  errors : (radius A d:ℝ) ≤ β/100 * β/100 * d
  count : A * log (2*(d:ℝ)+1) + 2 < d / (32 * (priority d : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_ok_eventually {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) (d₀ : ℕ) :
    ∀ᶠ d : ℕ in atTop, ScaleOK A β d₀ d := by
  filter_upwards [packet_scale hA hβ (show 0 < β/100*β/100 by positivity),
    eventually_ge_atTop d₀] with d h hd
  exact ⟨hd,⟨h.1,h.2.1⟩,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def TestAt (A ρ σ M τ K : ℝ) (n d q Q : ℕ) (θ : ℝ) : Prop :=
  ∀ {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
    (G : SimpleGraph V) (W : Set V) (i : X ↪ V) (k : Y ↪ V),
    W.ncard = n → Pool.Rich5 G W ρ σ → (∀ x, i x ∈ W) → (∀ y, k y ∈ W) →
    (n:ℝ)^(1-τ/256) ≤ (Fintype.card X : ℝ) →
    ¬Pool.RefSplit G W ((n:ℝ)^(1-τ/64)) ((n:ℝ)^(1-τ/16))
      (K * (1 + log (1 / τ)) * log n) (exp (-(log (log n) ^ M))) →
    ∀ (h : ℕ) (γ θ' : ℝ), d ≤ h → 2^h * γ ≤ θ' → θ' ≤ θ →
      Packet.ResidueBound (fun y x => G.Adj (i x) (k y)) h q Q γ
        ((n:ℝ)^(-(1/16:ℝ))) ((n:ℝ)^(packetB A d - 1)) θ' ((n:ℝ)^(1-τ/32))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure TypeChoice.Eligible (s : TypeChoice) (A ρ σ M : ℝ) (τ : ℕ → ℝ) (d₀ n : ℕ) : Prop where
  params : Packet.Parameters (s.d (log n)) none s.D (priority ∘ s.d (log n))
    (radius A ∘ s.d (log n)) kindTag s.Q (ρ/10)
  scale : ∀ i, ScaleOK A (ρ/10) d₀ (s.d (log n) i)
  cost : 0 < s.W (log n)
  available : ∀ h : ℕ, h ≤ 2*s.d (log n) none →
    2^h * s.γ (log n) < ρ^h / 2 ∧
    ((h:ℝ)+2) * log 2 ≤ 3 * log n / 8 ∧ 2*(h:ℝ)*log 2 ≤ σ * log n/24 ∧
    (h:ℝ)*(-log ρ) ≤ 5*σ*log n/6
  modular : ∀ i, ∃ θ : ℝ,
    (∀ h : ℕ, h ≤ 2*s.d (log n) none → 2^h * s.γ (log n) ≤ θ) ∧
    TestAt A ρ σ M (τ n) s.K n (s.d (log n) i) (kindTag i) s.Q θ
end
end Bounty.Regular82.Residue
end SourceRScaleTypes
section SourceRScaleTypesReady
namespace Bounty.Regular82.Residue
open Real Filter DirectScale
open scoped Classical
noncomputable section
variable {s : TypeChoice} {A ρ σ M : ℝ} {τ : ℕ → ℝ} {d₀ n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TypeChoice.Eligible.bound (h : s.Eligible A ρ σ M τ d₀ n)
    {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
    (G : SimpleGraph V) (W : Set V) (i : X ↪ V) (k : Y ↪ V)
    (hW : W.ncard = n) (hr : Pool.Rich5 G W ρ σ) (hi : ∀ x, i x ∈ W) (hk : ∀ y, k y ∈ W)
    (hX : (n:ℝ)^(1-τ n/256) ≤ (Fintype.card X : ℝ))
    (hno : ¬Pool.RefSplit G W ((n:ℝ)^(1-τ n/64)) ((n:ℝ)^(1-τ n/16))
      (s.K * (1 + log (1 / τ n)) * log n) (exp (-(log (log n) ^ M))))
    (j : Option (FixedKind s.Q)) (a : ℕ)
    (hl : s.d (log n) j ≤ a) (hu : a ≤ 2 * s.d (log n) j) :
    Packet.ResidueBound (fun y x => G.Adj (i x) (k y)) a (kindTag j) s.Q (s.γ (log n))
      ((n:ℝ)^(-(1/16:ℝ))) ((n:ℝ)^(packetB A (s.d (log n) j) - 1))
      (2^a * s.γ (log n)) ((n:ℝ)^(1-τ n/32)) := by
  obtain ⟨θ,hθ,htest⟩ := h.modular j
  have hh := hu.trans (Nat.mul_le_mul_left 2 (h.params.hmax j))
  exact htest G W i k hW hr hi hk hX hno a _ _ hl le_rfl (hθ a hh)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TypeChoice.Eligible.width (h : s.Eligible A ρ σ M τ d₀ n)
    (j : Option (FixedKind s.Q)) (a : ℕ) (hu : a ≤ 2 * s.d (log n) j) :
    2 * ((packetB A (s.d (log n) j) - 1) + 1) + 8 ≤ (radius A (s.d (log n) j) : ℝ) ∧
    2^a * s.γ (log n) < ρ^a / 2 := by
  rw [sub_add_cancel]
  exact ⟨Nat.le_ceil _,(h.available a (hu.trans (Nat.mul_le_mul_left 2 (h.params.hmax j)))).1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem type_priority_cost (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hσ : 0 < σ)
    (hh : Small s.H) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, a ≤ s.H (log n) →
      ((a:ℝ)+2) * log 2 ≤ 3 * log n / 8 ∧ 2*(a:ℝ)*log 2 ≤ σ * log n/24 ∧
      (a:ℝ)*(-log ρ) ≤ 5*σ*log n/6 := by
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := Packet.uniform_priority_cost (σ := fun _ => σ) hρ hρ' hh.tiny
    (Tiny.const (inv_pos.mpr hσ).le) (Eventually.of_forall fun _ => hσ)
  filter_upwards [hlog.eventually hp] with n hn
  exact fun a ha => hn a (Nat.cast_le.mpr ha)
end
end Bounty.Regular82.Residue
end SourceRScaleTypesReady
section SourceParityPhysical
namespace Bounty.Regular82
open Selection RoundReplay Real DirectScale Residue Update
open scoped Classical
noncomputable section
variable {V P : Type} [Fintype V] [Fintype P] {G : SimpleGraph V} {W : Set V}
  {n k H J Q R T E f m d₀ : ℕ} {ρ σ A M C D : ℝ} {τ : ℕ → ℝ}
  {s : TypeChoice}
namespace RoundReplay.Bundle
variable (h : Bundle (Fin H) V) [Nonempty h.P]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Typed (W : Set V) (n : ℕ) (τ : ℕ → ℝ) (A : ℝ)
    (s : TypeChoice) (kind : h.J → Option (FixedKind s.Q)) : Prop :=
  letI := h.pool
  letI := h.index
  letI := h.slots
  Fintype.card h.J ≤ H ∧ (∀ y, h.φ y ∈ W) ∧
    exp ((1-τ n/256)*log n) ≤ Fintype.card h.P ∧
    h.order = s.Q ∧ h.γ = s.γ (log n) ∧
    ∀ j, let d := s.d (log n) (kind j)
         d ≤ Fintype.card (h.I j) ∧ Fintype.card (h.I j) ≤ 2*d ∧
         h.priority j = DirectScale.priority d ∧ h.reserve j = radius A d ∧
         h.tag j = kindTag (kind j) ∧
         (∃ B, Packet.UniformOn (h.μ j) B) ∧
         Packet.Controlled (h.μ j) (DirectScale.priority d)
           (exp (log n/16)) (exp ((packetB A d - 1)*log n))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem checked_of_typed {Y : Type} [Fintype Y] (g : Y ↪ V) (hg : ∀ y, g y ∈ W)
    (hW : W.ncard = n) (hn : 0 < n) (hρ' : ρ ≤ 1) (hρ : 0 < ρ)
    (hσ : 0 < σ) (hτσ : τ n ≤ σ) (hr : Pool.Rich5 G W ρ σ)
    (hno : ¬Pool.RefSplit G W ((n:ℝ)^(1-τ n/64)) ((n:ℝ)^(1-τ n/16))
      (s.K * (1 + log (1 / τ n)) * log n) (exp (-(log (log n) ^ M))))
    (he : s.Eligible A ρ σ M τ d₀ n)
    (hw : Packet.Window m H (log n) (τ n) (s.γ (log n)))
    {kind : h.J → Option (FixedKind s.Q)} (ht : h.Typed W n τ A s kind) :
    h.Checked G g m H (log n) (τ n) := by
  let _ := h.pool
  let _ := h.index
  let _ := h.slots
  obtain ⟨hj,hφ,hpool,ho,hγ,ht⟩ := ht
  have hlen (j : h.J) : Fintype.card (h.I j) ≤ H := by
    have hi : Function.Injective (fun i : h.I j => h.e.symm ⟨j,i⟩) := by
      intro i i' heq
      simpa using h.e.symm.injective heq
    simpa using Fintype.card_le_of_injective _ hi
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : (n:ℝ)^(1-τ n/256) ≤ (Fintype.card h.P : ℝ) := by
    rwa [Real.rpow_def_of_pos hn', mul_comm]
  unfold Checked
  rw [hγ,ho]
  refine ⟨fun j => packetB A (s.d (log n) (kind j))-1, hw,hj,hlen,?_⟩
  intro j
  obtain ⟨hl,hu,hp',hr',ht',hf,hc⟩ := ht j
  have hm := he.bound G W h.φ g hW hr hφ hg hp hno (kind j) _ hl hu
  obtain ⟨hrd,hsmall⟩ := he.width (kind j) _ hu
  obtain ⟨_,hs,he',hw'⟩ := he.available _ (hu.trans (Nat.mul_le_mul_left 2 (he.params.hmax _)))
  rw [hp',hr',ht']
  have hF : (fun y x => G.Adj (g y) (h.φ x)) = (fun y x => G.Adj (h.φ x) (g y)) := by
    funext y x
    exact propext (G.adj_comm _ _)
  rw [hF]
  refine ⟨hf,hc,Packet.ModularBound.of_residue hn rfl hw.pos hm,?_⟩
  exact Packet.PriorityBound.of_graph hr h.φ g hφ hg (hW.symm ▸ hn)
    (by rw [hW]) hρ hρ' hw.tau hτσ hσ.le hpool hrd hw.pos.le hsmall hs he' hw'
end RoundReplay.Bundle
namespace Control.Physical
variable (a : Physical G W n k H J Q R T E f ρ (τ n) P)
  (h : Bundle (Fin H) V) [Nonempty h.P]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def markPool (W : Set V) : ↥W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pool_risks (hn : 0 < n) (hc : h.Checked G (markPool W) m H (log n) (τ n)) :
    (∀ i : Fin k, h.Risk G m (a.orig i) (1/exp (τ n/4096*log n)^50)) ∧
    (∀ i : Fin (T*J), h.Risk G m (a.send i) (1/exp (τ n/4096*log n)^50)) := by
  have he : (n:ℝ)^(1-τ n/256) = exp ((1-τ n/256)*log n) := by
    rw [Real.rpow_def_of_pos (by exact_mod_cast hn : (0:ℝ) < n), mul_comm]
  have hi (v : V) (hv : v ∈ W.toFinset) : v ∈ Set.range (markPool W) :=
    ⟨⟨v,by simpa using hv⟩,rfl⟩
  constructor
  · intro i
    apply h.risk_of_support hc
    · exact fun v hv => hi v (a.sampler.inside _ (a.original_mem i v hv))
    · intro v
      rw [exp_neg, ← he]
      exact TagBound.draw_bound (a.originalPool i) (a.original_ne i)
        a.sampler.pos (a.original_large i) v
  · intro i
    apply h.risk_of_support hc
    · intro v hv
      obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp (a.sender_support i v hv)
      exact hi v (a.sampler.inside z hz)
    · intro v
      rw [exp_neg, ← he]
      exact TagBound.draw_bound (a.senderPool i) (a.sender_ne i)
        a.sampler.pos (a.sender_large i) v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_risks (j : 0 < J) (u : Fin (T*J))
    (hpre : Pretrial G W n k H J Q R T E f ρ (τ n) C (s.W (log n)) D)
    (hσ : 0 < σ) (hτσ : τ n ≤ σ) (hr : Pool.Rich5 G W ρ σ)
    (hno : ¬Pool.RefSplit G W ((n:ℝ)^(1-τ n/64)) ((n:ℝ)^(1-τ n/16))
      (s.K * (1 + log (1 / τ n)) * log n) (exp (-(log (log n) ^ M))))
    (he : s.Eligible A ρ σ M τ d₀ n)
    {kind : h.J → Option (FixedKind s.Q)} (ht : h.Typed W n τ A s kind) :
    let O := TagBound.blocks (Schedule.cyclic (k:=k) j) (Schedule.cyclic j u)
    let m := Fintype.card (Marks ((T-R)*J) (Fin H) O u)
    let L := exp (τ n/4096*log n)
    (∀ i : Fin k, h.Risk G m (a.orig i) (1/L^50)) ∧
    ∀ i : Fin (T*J), i.val < (T-R)*J → i < u → h.Risk G m (a.send i) (1/L^50) := by
  intro O m L
  have hn := lt_trans Nat.zero_lt_one hpre.large
  have hL : 0 ≤ log n := log_nonneg (by exact_mod_cast hpre.large.le)
  have hroom : 2 * (H:ℝ) ≤ exp (61*(τ n/4096)*log n) := by
    have h16 : 16 ≤ L := hpre.replay.sixteen
    have hH : (H:ℝ) ≤ L :=
      (Nat.cast_le.mpr hpre.choices.cardinalities.2).trans hpre.replay.originals
    have hl : 1 ≤ L := by linarith only [h16]
    calc
      _ ≤ L * L := mul_le_mul (by linarith only [h16]) hH (by positivity) (by linarith)
      _ = L^2 := (sq L).symm
      _ ≤ L^61 := pow_le_pow_right₀ hl (by decide)
      _ = _ := by
        unfold L
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
  have hw : Packet.Window m H (log n) (τ n) (s.γ (log n)) :=
    hpre.choices.window (Fintype.card_fin H) hpre.tau hpre.tau_le hL he.cost.le hroom u ((T-R)*J)
  have hc := h.checked_of_typed (markPool W) (fun x => x.property) hpre.size hn
    (by linarith [hpre.rho_le]) hpre.rho hσ hτσ hr hno he hw ht
  have hb := a.pool_risks h hn hc
  exact ⟨hb.1,fun i _ _ => hb.2 i⟩
end Control.Physical
end
end Bounty.Regular82
end SourceParityPhysical
section SourceParityCollision
namespace Bounty.Regular82
namespace Packet
open Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Window.collision {L τ γ : ℝ} {n H k J Q R T E f : ℕ} {ρ C w : ℝ}
    (hw : Window n H L τ γ) (h : DirectScale.Choices L ρ τ C w k H J Q R T E f) :
    (H:ℝ) * ((H + ((k:ℝ) + ((T*J:ℕ):ℝ)*H)) * (exp (L/16) / exp ((1-τ/256)*L))) ≤
      exp (-(τ/4096*L))/2 := by
  have hs := h.schedule.ready
  have hk : (1:ℝ) ≤ k := by exact_mod_cast hs.original_pos
  have hn : 1 ≤ T*J := le_trans (by decide : 1 ≤ 3) hs.count
  have ht : 1 ≤ T*J*J := Nat.mul_pos hn hs.owners
  have ha : (↑(T*J):ℝ)*H ≤ k := by exact_mod_cast hs.sender_bound
  have hb : (H:ℝ) ≤ k := by
    exact_mod_cast (show H ≤ T*J*H by simpa using Nat.mul_le_mul_right H hn).trans hs.sender_bound
  have hc : (H:ℝ) * k ≤ exp (τ/4096*L) := by
    have hp := pow_le_pow_right₀ (show 1 ≤ 1 + H*(k:ℝ) by
      exact le_add_of_nonneg_right (by positivity)) ht
    rw [pow_one] at hp
    exact (le_add_of_nonneg_left zero_le_one).trans (hp.trans h.messages)
  have hd : 6 ≤ exp (τ/4096*L) := by
    have h₁ := mul_le_mul_of_nonneg_right hs.theta_le (Nat.cast_nonneg H : (0:ℝ) ≤ H)
    have h₂ := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg H : (0:ℝ) ≤ H)
    linarith only [hs.margin,h₁,h₂,hc]
  have he : (H:ℝ) * (H + ((k:ℝ) + ((T*J:ℕ):ℝ)*H)) ≤ 3 * exp (τ/4096*L) := by
    have hsum : (H:ℝ) + (k + ((T*J:ℕ):ℝ)*H) ≤ 3*k := by linarith only [ha,hb]
    linarith only [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg H),hc]
  rw [← mul_assoc, ← mul_div_assoc, div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 3 * exp (τ/4096*L) * exp (L/16) * 2 := by gcongr
    _ = 6 * exp (τ/4096*L) * exp (L/16) := by ring
    _ ≤ exp (τ/4096*L) * exp (τ/4096*L) * exp (L/16) := by gcongr
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      linarith only [hw.nonneg, mul_le_mul_of_nonneg_right hw.tau hw.nonneg]
end Packet
end Bounty.Regular82
end SourceParityCollision
section SourcePacketSound
namespace Bounty.Regular82.RoundReplay.Bundle
open Packet Selection Update Real
open scoped Classical
noncomputable section
variable {V Tags Z : Type} [Fintype Z] {ρ p L τ C w : ℝ} {n H k B D K J Q R T E f : ℕ}
    {pools : LabelPools (T*J) B Tags V} {s : Fin (T*J)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sound_of_data (h : Bundle Z V) [Nonempty h.P]
    (hz : Fintype.card Z = H)
    (hw : Packet.Window n H L τ h.γ)
    (hs : DirectScale.Choices L ρ τ C w k H J Q R T E f)
    (hp : ρ/2 ≤ p) (hp' : p ≤ 1-ρ/2)
    (ht : letI := h.index
          letI := h.slots
          Packet.Sized h.I (ρ/10) h.priority h.reserve h.tag h.order D K)
    (hj : letI := h.index
          Fintype.card h.J ≤ H)
    (hpool : letI := h.pool
             exp ((1-τ/256)*L) ≤ Fintype.card h.P)
    (hctrl : letI := h.pool
             letI := h.slots
             ∀ j, 2 ≤ h.priority j ∧ ∃ b, Packet.Controlled (h.μ j) (h.priority j) (exp (L/16)) b)
    (hin : letI := h.pool
           letI := h.index
           letI := h.slots
           ∀ t, 0 < (MatrixPass.base h.e h.μ).wt t → InPool pools s (h.φ ∘ t)) :
    h.Sound p (ρ/100) (Packet.budget Z (ρ/10)) (2 * exp (τ/4096*L)) n k pools s := by
  let _ := h.pool
  let _ := h.index
  let _ := h.slots
  have hρ := ht.beta
  have hbound : exp (L/16) / Fintype.card h.P ≤ exp (L/16) / exp ((1-τ/256)*L) :=
    div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) hpool
  refine ⟨ρ/10, exp (-(τ/4096*L)), exp (L/16) / exp ((1-τ/256)*L), D, K,
    ht, hw.pos, le_rfl, by linarith only [hp,hρ], by linarith only [hp',hρ],
    exp_pos _, ?_, ?_, by positivity, ?_, ?_, ?_, hin⟩
  · exact (scaled_terminal hw.pos hw.cost).trans (pow_le_pow_of_le_one hw.pos.le hw.one
      (Nat.mul_le_mul_left n hj))
  · intro _
    rw [exp_neg, div_inv_eq_mul]
  · intro j i y
    obtain ⟨hpri,b,hb⟩ := hctrl j
    exact (controlled_single hb (le_trans (by decide : 1 ≤ 2) hpri) i y).trans hbound
  · intro j i l hil
    obtain ⟨hpri,b,hb⟩ := hctrl j
    exact (controlled_pair hb hpri i l hil).trans hbound
  · rw [hz]
    exact hw.collision hs
end
end Bounty.Regular82.RoundReplay.Bundle
end SourcePacketSound
section SourceUpdateOffers
namespace Bounty.Regular82.RoundReplay
open Update
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Bundle.Inside {N B : ℕ} {Z V Tags : Type} [Fintype Z] (h : Bundle Z V)
    (pools : LabelPools N B Tags V) (u : Fin N) : Prop :=
  letI := h.pool
  letI := h.index
  letI := h.slots
  ∀ t, 0 < (MatrixPass.base h.e h.μ).wt t → InPool pools u (h.φ ∘ t)
end Bounty.Regular82.RoundReplay
namespace Bounty.Regular82.Control.Physical
open Selection RoundReplay Real DirectScale Residue Update
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem priority_pair {d : ℕ} (hd : 2 ≤ d) : 2 ≤ priority d := by
  unfold priority
  apply Nat.le_floor
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by norm_num; linarith)
variable {V P : Type} [Fintype V] [Fintype P] {G : SimpleGraph V} {W : Set V}
  {n k H J Q R T E f d₀ D₁ K₁ : ℕ} {ρ σ A M C D : ℝ} {τ : ℕ → ℝ}
  {s : TypeChoice}
  (a : Physical G W n k H J Q R T E f ρ (τ n) P)
  (h : Bundle (Fin H) V) [Nonempty h.P]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_offers (j : 0 < J) (u : Fin (T*J))
    (hpre : Pretrial G W n k H J Q R T E f ρ (τ n) C (s.W (log n)) D)
    (hσ : 0 < σ) (hτσ : τ n ≤ σ) (hr : Pool.Rich5 G W ρ σ)
    (hno : ¬Pool.RefSplit G W ((n:ℝ)^(1-τ n/64)) ((n:ℝ)^(1-τ n/16))
      (s.K * (1 + log (1 / τ n)) * log n) (exp (-(log (log n) ^ M))))
    (he : s.Eligible A ρ σ M τ d₀ n)
    {kind : h.J → Option (FixedKind s.Q)} (ht : h.Typed W n τ A s kind)
    (hd : 2 ≤ d₀)
    (hsized : letI := h.index
              letI := h.slots
              Packet.Sized h.I (ρ/10) h.priority h.reserve h.tag h.order D₁ K₁)
    (hin : h.Inside a.pools u) :
    a.Offers j u h := by
  refine ⟨?_,a.packet_risks h j u hpre hσ hτσ hr hno he ht⟩
  let _ := h.pool
  let _ := h.index
  let _ := h.slots
  have hL : 0 ≤ log n := log_nonneg (by exact_mod_cast hpre.large.le)
  have hw := hpre.choices.window (Fintype.card_fin H) hpre.tau hpre.tau_le hL
    he.cost.le hpre.room u ((T-R)*J)
  obtain ⟨hj,_,hp,_,hγ,hh⟩ := ht
  have hx : Packet.budget (Fin H) (ρ/10) = DirectScale.budget H (ρ/10) := by
    rw [Packet.budget, Fintype.card_fin, DirectScale.budget]
  rw [← hx]
  refine h.sound_of_data (Fintype.card_fin H) ?_ hpre.choices a.sampler.lo
    a.sampler.hi hsized hj hp ?_ hin
  · rw [hγ]
    exact hw
  · intro i
    obtain ⟨_,_,hi,_,_,_,hc⟩ := hh i
    rw [hi]
    exact ⟨priority_pair (hd.trans (he.scale _).lower),_,hc⟩
end
end Bounty.Regular82.Control.Physical
end SourceUpdateOffers
section SourceSelectPacket
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Record
variable {I P R : Type} [Fintype I] [Fintype P]
    (r : Record I P R) (ν : I → Law P) (W : Set P) (p d : ℕ)
    {δ D : ℝ} (hd : 0 < δ) (hD : 0 < D)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def part (S : Finset I) (x : I → P) := r.kept ν W p hd hD S (r.read S x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem part_disjoint (S : Finset I) (x y : I → P) (h : r.part ν W p hd hD S x y) :
    r.part ν W p hd hD S x = r.part ν W p hd hD S y := by
  unfold part
  rw [((r.families (Law.product ν) W p hd hD S (r.read S x)).subset y h).1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pick (x : I → P) : Finset I :=
  if h : r.success ν W p d hd hD x then Classical.choose h else ∅
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pick_spec {x : I → P} (h : r.success ν W p d hd hD x) :
    let S := r.pick ν W p d hd hD x
    d ≤ S.card ∧ δ ≤ (Law.product ν).prob (r.part ν W p hd hD S x) ∧
      r.part ν W p hd hD S x x := by
  simp only [pick,h,↓reduceDIte]
  obtain ⟨h₁,h₂,h₃,_⟩ := Classical.choose_spec h
  exact ⟨h₁,h₂,h₃⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def redraw (x : I → P) : Law (I → P) :=
  if h : r.success ν W p d hd hD x then
    (Law.product ν).given (r.part ν W p hd hD (r.pick ν W p d hd hD x) x)
      (hd.trans_le (r.pick_spec ν W p d hd hD h).2.1)
  else Law.product ν
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem redraw_support {x y : I → P} (h : r.success ν W p d hd hD x)
    (hy : 0 < (r.redraw ν W p d hd hD x).wt y) :
    r.cell W (r.pick ν W p d hd hD x) (r.read (r.pick ν W p d hd hD x) x) y := by
  let S := r.pick ν W p d hd hD x
  apply (r.families (Law.product ν) W p hd hD S (r.read S x)).subset
  change r.part ν W p hd hD S x y
  by_contra hh
  simp only [redraw,h,↓reduceDIte,Law.given] at hy
  change 0 < (if r.part ν W p hd hD S x y then _ else _) / _ at hy
  simp [hh] at hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem redraw_marginal {x : I → P} (h : r.success ν W p d hd hD x)
    (c : Cut I P (r.pick ν W p d hd hD x) p) :
    (r.redraw ν W p d hd hD x).prob c.event ≤ D * (Law.product ν).prob c.event := by
  let S := r.pick ν W p d hd hD x
  let F := r.families (Law.product ν) W p hd hD S (r.read S x)
  have hc := (r.pick_spec ν W p d hd hD h).2.1
  rw [redraw,dite_eq_left h,Law.prob_given,div_le_iff₀ (hd.trans_le hc)]
  exact F.controlled hc c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem redraw_density (h : 0 < (Law.product ν).prob (r.success ν W p d hd hD))
    (y : I → P) :
    (((Law.product ν).given _ h).bind (r.redraw ν W p d hd hD)).wt y ≤
      Fintype.card (Finset I) *
        ((Law.product ν).wt y / (Law.product ν).prob (r.success ν W p d hd hD)) := by
  apply Law.resampling_bound _ _ h (r.part ν W p hd hD) (r.pick ν W p d hd hD)
  · exact r.part_disjoint ν W p hd hD
  · exact fun x hx => (r.pick_spec ν W p d hd hD hx).2.2
  · intro x hx
    exact ⟨hd.trans_le (r.pick_spec ν W p d hd hD hx).2.1,by rw [redraw,dite_eq_left hx]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem redraw_length_density (l : ℕ)
    (h : 0 < (Law.product ν).prob (fun x =>
      r.success ν W p d hd hD x ∧ (r.pick ν W p d hd hD x).card = l))
    (y : I → P) :
    (((Law.product ν).given _ h).bind (r.redraw ν W p d hd hD)).wt y ≤
      Nat.choose (Fintype.card I) l * ((Law.product ν).wt y /
        (Law.product ν).prob (fun x =>
          r.success ν W p d hd hD x ∧ (r.pick ν W p d hd hD x).card = l)) := by
  rw [← card_univ (α := I),← card_powersetCard]
  apply Law.resampling_restricted _ _ h (r.part ν W p hd hD) (r.pick ν W p d hd hD)
  · exact r.part_disjoint ν W p hd hD
  · exact fun x hx => (r.pick_spec ν W p d hd hD hx.1).2.2
  · intro x hx
    exact ⟨hd.trans_le (r.pick_spec ν W p d hd hD hx.1).2.1,by rw [redraw,dite_eq_left hx.1]⟩
  · intro x hx
    exact mem_powersetCard.mpr ⟨subset_univ _,hx.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tag_transfer {Q : Type} (tag : P → Q)
    (hread : ∀ S x y, r.read S x = r.read S y → ∀ i ∈ S, tag (x i) = tag (y i))
    (E : Finset I → (I → Q) → Prop)
    (up : ∀ S x y, (∀ i ∈ S, x i = y i) → E S x → E univ y)
    (h : 0 < (Law.product ν).prob (r.success ν W p d hd hD)) :
    ((Law.product ν).given _ h).prob (fun x =>
      ∃ y, 0 < (r.redraw ν W p d hd hD x).wt y ∧
        E (r.pick ν W p d hd hD x) (fun i => tag (y i))) ≤
      (Law.product ν).prob (fun x => E univ (fun i => tag (x i))) /
        (Law.product ν).prob (r.success ν W p d hd hD) := by
  rw [Law.prob_given]
  apply div_le_div_of_nonneg_right _ h.le
  apply Law.prob_mono
  rintro x ⟨hx,y,hy,he⟩
  exact up _ _ _ (hread _ y x (r.redraw_support ν W p d hd hD hx hy).1) he
end Record
end
end Selection
end Bounty.Regular82
end SourceSelectPacket
section SourceSelectMixture
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Record
variable {I P R : Type} [Fintype I] [Fintype P]
    (r : Record I P R) (μ : Law P) (p d : ℕ)
    {δ D κ γ : ℝ} (hd : 0 < δ) (hD : 0 < D)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Large (μ : Law P) (κ : ℝ) := {W : Set P // κ ≤ μ.prob (· ∈ W)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def source (W : Set P) : Law (I → P) :=
  let ν := fun _ : I => μ
  let G := r.success ν W p d hd hD
  if h : 0 < (Law.product ν).prob G then (Law.product ν).given G h else Law.product ν
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def field (W : Set P) (x : I → P) : Law P :=
  let ν := fun _ : I => μ
  Law.coordinate μ (r.pick ν W p d hd hD x) (r.redraw ν W p d hd hD x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coordinateLaw (W : Set P) : Law P :=
  (r.source μ p d hd hD W).bind (r.field μ p d hd hD W)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem source_support (W : Set P)
    (h : 0 < (Law.product (fun _ : I => μ)).prob
      (r.success (fun _ => μ) W p d hd hD)) (x : I → P)
    (hx : 0 < (r.source μ p d hd hD W).wt x) :
    r.success (fun _ => μ) W p d hd hD x := by
  by_contra hg
  simp only [source, h, ↓reduceDIte,Law.given,hg,↓reduceIte,zero_div] at hx
  exact lt_irrefl _ hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem source_density (W : Set P) (hg : 0 < γ)
    (h : γ ≤ (Law.product (fun _ : I => μ)).prob
      (r.success (fun _ => μ) W p d hd hD)) (y : I → P) :
    ((r.source μ p d hd hD W).bind (r.redraw (fun _ => μ) W p d hd hD)).wt y ≤
      Fintype.card (Finset I) / γ * (Law.product (fun _ : I => μ)).wt y := by
  have hh := hg.trans_le h
  simp only [source,hh,↓reduceDIte]
  apply (r.redraw_density _ W p d hd hD hh y).trans
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left ((Law.product (fun _ : I => μ)).nonneg y) hg h) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem source_coordinate_cap (hdlen : 0 < d) (W : Set P) (hg : 0 < γ)
    (h : γ ≤ (Law.product (fun _ : I => μ)).prob
      (r.success (fun _ => μ) W p d hd hD)) (a : P) :
    (r.coordinateLaw μ p d hd hD W).wt a ≤
      if a ∈ W then (Fintype.card (Finset I) / γ) * Fintype.card I * μ.wt a else 0 := by
  apply Law.coordinate_cap μ _ (r.pick (fun _ => μ) W p d hd hD)
    (r.redraw (fun _ => μ) W p d hd hD) W (by positivity) _ _
    (r.source_density μ p d hd hD W hg h)
  · intro x hx
    have hs := r.source_support μ p d hd hD W (hg.trans_le h) x hx
    exact card_pos.mp (hdlen.trans_le (r.pick_spec _ W p d hd hD hs).1)
  · intro x hx y hy
    have hs := r.source_support μ p d hd hD W (hg.trans_le h) x hx
    exact (r.redraw_support _ W p d hd hD hs hy).2.1
variable [Fintype R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem success_floor (n : ℕ)
    (hlen : n ≠ 0 → d + n * p ≤ Fintype.card I + p)
    {b : ℝ} (hb : 0 ≤ b) (hcap : ∀ x, μ.wt x ≤ b) (hk : 0 ≤ κ)
    (hmargin : γ + Fintype.card R * budget δ D 1 ^ n +
      Fintype.card (Finset I) * (Fintype.card R * δ) +
      Fintype.card I * (Fintype.card I * b) ≤ κ ^ Fintype.card I)
    (W : Large μ κ) :
    γ ≤ (Law.product (fun _ : I => μ)).prob
      (r.success (fun _ => μ) W.val p d hd hD) := by
  have h := r.survivor_bound (fun _ => μ) W.val p d hd hD n hlen hb (fun _ => hcap)
  rw [prod_const,card_univ] at h
  have hw := pow_le_pow_left₀ hk W.property (Fintype.card I)
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_mixture (n : ℕ) (hdlen : 0 < d)
    (hlen : n ≠ 0 → d + n * p ≤ Fintype.card I + p)
    {b : ℝ} (hb : 0 ≤ b) (hcap : ∀ x, μ.wt x ≤ b) (hk : 0 < κ)
    (hsmall : 2 * κ < 1) (hg : 0 < γ)
    (hmargin : γ + Fintype.card R * budget δ D 1 ^ n +
      Fintype.card (Finset I) * (Fintype.card R * δ) +
      Fintype.card I * (Fintype.card I * b) ≤ κ ^ Fintype.card I) :
    ∃ π : Law (Large μ κ),
      (∀ f : P → ℝ, (∀ a, f a ∈ Set.Icc 0 1) →
        |(π.bind (fun W => r.coordinateLaw μ p d hd hD W.val)).mean f - μ.mean f| ≤ 2 * κ) ∧
      (∀ y : I → P, π.mean (fun W => ((r.source μ p d hd hD W.val).bind
        (r.redraw (fun _ => μ) W.val p d hd hD)).wt y) ≤
        Fintype.card (Finset I) / γ * (Law.product (fun _ : I => μ)).wt y) := by
  let C := Fintype.card (Finset I) / γ * Fintype.card I
  let ν := fun W : Large μ κ => r.coordinateLaw μ p d hd hD W.val
  have hs := r.success_floor μ p d hd hD n hlen hb hcap hk.le hmargin
  have hav (W : P → Prop) (hw : κ ≤ μ.prob W) :
      ∃ s, ∀ x, (ν s).wt x ≤ if W x then max 1 C * μ.wt x else 0 := by
    let s : Large μ κ := ⟨{x | W x},hw⟩
    refine ⟨s,fun x => ?_⟩
    apply (r.source_coordinate_cap μ p d hd hD hdlen s.val hg (hs s) x).trans
    change (if W x then C * μ.wt x else 0) ≤ _
    split
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (μ.nonneg x)
    · exact le_rfl
  obtain ⟨π,hπ⟩ := μ.deplete ν hk hsmall (le_max_left _ _) hav
  exact ⟨π,hπ,fun y => π.mean_le fun W => r.source_density μ p d hd hD W.val hg (hs W) y⟩
end Record
end
end Selection
end Bounty.Regular82
end SourceSelectMixture
section SourceSelectTags
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Record
variable {I P R Q : Type} [Fintype I] [Fintype P]
    (r : Record I P R) (μ : Law P) (p d : ℕ) {δ D κ : ℝ} (hd : 0 < δ) (hD : 0 < D)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem source_compare (W : Set P) (hw : 0 < μ.prob (· ∈ W))
    (hs : μ.prob (· ∈ W) ^ Fintype.card I / 2 ≤ (Law.product (fun _ : I => μ)).prob
      (r.success (fun _ => μ) W p d hd hD)) (x : I → P) :
    (r.source μ p d hd hD W).wt x ≤
      2 * (Law.product (fun _ : I => μ.given (· ∈ W) hw)).wt x := by
  let ν := fun _ : I => μ
  let G := r.success ν W p d hd hD
  have hg : 0 < (Law.product ν).prob G := lt_of_lt_of_le (by positivity) hs
  by_cases h : G x
  · have hin := r.success_in ν W p d hd hD h
    have hx : (Law.product (fun _ : I => μ.given (· ∈ W) hw)).wt x =
        (Law.product ν).wt x / (μ.prob (· ∈ W)) ^ Fintype.card I := by
      change (∏ i, (if x i ∈ W then μ.wt (x i) else 0) / μ.prob (· ∈ W)) =
        (∏ i, μ.wt (x i)) / _
      simp [hin,prod_div_distrib]
    rw [hx]
    unfold source
    rw [dite_eq_left hg]
    apply (Law.given_density _ _ _ _).trans
    rw [←mul_div_assoc,div_le_div_iff₀ hg (pow_pos hw _)]
    nlinarith [mul_le_mul_of_nonneg_left hs ((Law.product ν).nonneg x)]
  · have hz : (r.source μ p d hd hD W).wt x = 0 := by
      unfold source
      rw [dite_eq_left hg]
      change (if G x then _ else 0) / _ = 0
      simp [h]
    rw [hz]
    exact mul_nonneg (by norm_num) (Law.nonneg _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem source_tags (W : Large μ κ) (hk : 0 < κ)
    (hs : μ.prob (· ∈ W.val) ^ Fintype.card I / 2 ≤ (Law.product (fun _ : I => μ)).prob
      (r.success (fun _ => μ) W.val p d hd hD)) (tag : P → Q) {a : ℝ}
    (ha : 0 ≤ a) (hcap : ∀ q, μ.prob (fun z => tag z = q) ≤ a) :
    (∀ q, (r.source μ p d hd hD W.val).prob (fun x => ∃ i, tag (x i) = q) ≤
      2 * (Fintype.card I * (a / κ))) ∧
    (r.source μ p d hd hD W.val).prob (fun x => ¬Function.Injective (fun i => tag (x i))) ≤
      2 * (Fintype.card I * (Fintype.card I * (a / κ))) := by
  let ν := μ.given (· ∈ W.val) (hk.trans_le W.property)
  have hb (q : Q) : ν.prob (fun z => tag z = q) ≤ a / κ :=
    (μ.given_bound _ _ _).trans ((div_le_div_of_nonneg_right (hcap q) (hk.trans_le W.property).le).trans
      (div_le_div_of_nonneg_left ha hk W.property))
  have h := r.source_compare μ p d hd hD W.val (hk.trans_le W.property) hs
  constructor
  · intro q
    exact (Law.prob_density _ _ h _).trans (mul_le_mul_of_nonneg_left
      (Law.tag_hit (fun _ : I => ν) tag q (fun _ => hb q)) (by norm_num))
  · exact (Law.prob_density _ _ h _).trans (mul_le_mul_of_nonneg_left
      (Law.tag_collision (fun _ : I => ν) tag (div_nonneg ha hk.le) (fun _ => hb)) (by norm_num))
variable [Fintype R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_success (n : ℕ) (hlen : n ≠ 0 → d + n * p ≤ Fintype.card I + p)
    {b : ℝ} (hb : 0 ≤ b) (hcap : ∀ x, μ.wt x ≤ b) (hk : 0 ≤ κ)
    (hmargin : κ ^ Fintype.card I / 2 + Fintype.card R * budget δ D 1 ^ n +
      Fintype.card (Finset I) * (Fintype.card R * δ) +
      Fintype.card I * (Fintype.card I * b) ≤ κ ^ Fintype.card I)
    (W : Large μ κ) :
    μ.prob (· ∈ W.val) ^ Fintype.card I / 2 ≤ (Law.product (fun _ : I => μ)).prob
      (r.success (fun _ => μ) W.val p d hd hD) := by
  have h := r.survivor_bound (fun _ => μ) W.val p d hd hD n hlen hb (fun _ => hcap)
  rw [prod_const,card_univ] at h
  have hw := pow_le_pow_left₀ hk W.property (Fintype.card I)
  linarith
end Record
end
end Selection
end Bounty.Regular82
end SourceSelectTags
section SourceSelectRaw
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Raw {I P R S : Type} [Fintype I] [Fintype P] [Fintype S]
    (r : Record I P R) (μ : Law P) (p d : ℕ) {δ D : ℝ} (hd : 0 < δ) (hD : 0 < D)
    (κ C : ℝ) (π : Law S) (orig : S → I → P) (pick : S → Finset I)
    (base : S → Law (I → P)) : Prop where
  valid : ∀ s, 0 < π.wt s → ∃ W : Set P,
    r.success (fun _ => μ) W p d hd hD (orig s) ∧
    pick s = r.pick (fun _ => μ) W p d hd hD (orig s) ∧
    base s = r.redraw (fun _ => μ) W p d hd hD (orig s)
  mean : ∀ f : P → ℝ, (∀ x, f x ∈ Set.Icc 0 1) →
    |π.mean (fun s => (Law.coordinate μ (pick s) (base s)).mean f) - μ.mean f| ≤ 2 * κ
  density : ∀ t, (π.bind base).wt t ≤ C * (Law.product (fun _ : I => μ)).wt t
  tags : ∀ {Q : Type} (tag : P → Q) {a : ℝ}, 0 ≤ a →
    (∀ q, μ.prob (fun z => tag z = q) ≤ a) →
    (∀ q, π.prob (fun s => ∃ i, tag (orig s i) = q) ≤
      2 * (Fintype.card I * (a / κ))) ∧
      π.prob (fun s => ¬Function.Injective (fun i => tag (orig s i))) ≤
      2 * (Fintype.card I * (Fintype.card I * (a / κ)))
variable {I P R : Type} [Fintype I] [Fintype P] [Fintype R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem raw_exists (r : Record I P R) (μ : Law P) (p d : ℕ)
    {δ D κ : ℝ} (hd : 0 < δ) (hD : 0 < D)
    (n : ℕ) (hdlen : 0 < d)
    (hlen : n ≠ 0 → d + n * p ≤ Fintype.card I + p)
    {b : ℝ} (hb : 0 ≤ b) (hcap : ∀ x, μ.wt x ≤ b) (hk : 0 < κ)
    (hsmall : 2 * κ < 1)
    (hmargin : κ ^ Fintype.card I / 2 + Fintype.card R * budget δ D 1 ^ n +
      Fintype.card (Finset I) * (Fintype.card R * δ) +
      Fintype.card I * (Fintype.card I * b) ≤ κ ^ Fintype.card I) :
    ∃ (π : Law (Record.Large μ κ × (I → P))) (pick : Record.Large μ κ × (I → P) → Finset I)
        (base : Record.Large μ κ × (I → P) → Law (I → P)),
      Raw r μ p d hd hD κ (Fintype.card (Finset I) / (κ ^ Fintype.card I / 2))
        π Prod.snd pick base := by
  obtain ⟨π,hm,hden⟩ := r.packet_mixture μ p d hd hD n hdlen hlen hb hcap hk hsmall
    (show 0 < κ ^ Fintype.card I / 2 by positivity) hmargin
  let src := fun W : Record.Large μ κ => r.source μ p d hd hD W.val
  let ν := fun _ : I => μ
  refine ⟨π.joint src,fun s => r.pick ν s.1.val p d hd hD s.2,
    fun s => r.redraw ν s.1.val p d hd hD s.2,?_,?_,?_,?_⟩
  · rintro ⟨W,x⟩ hx
    have hpos : 0 < (src W).wt x := pos_of_mul_pos_right hx (π.nonneg W)
    have hg := r.success_floor μ p d hd hD n hlen hb hcap hk.le hmargin W
    exact ⟨W.val,r.source_support μ p d hd hD W.val
      (lt_of_lt_of_le (by positivity) hg) x hpos,rfl,rfl⟩
  · intro f hf
    rw [Law.mean_joint]
    have hh := hm f hf
    simp only [Law.mean_bind,Record.coordinateLaw, Record.field] at hh
    exact hh
  · intro t
    rw [Law.joint_bind]
    exact hden t
  · intro Q tag a ha hc
    have ht (W : Record.Large μ κ) := r.source_tags μ p d hd hD W hk
      (r.half_success μ p d hd hD n hlen hb hcap hk.le hmargin W) tag ha hc
    constructor
    · intro q
      rw [Law.prob,Law.mean_joint]
      exact π.mean_le (fun W => (ht W).1 q)
    · rw [Law.prob,Law.mean_joint]
      exact π.mean_le (fun W => (ht W).2)
end
end Selection
end Bounty.Regular82
end SourceSelectRaw
section SourceSelectSlice
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Law
variable {X H : Type} [Fintype X] [Fintype H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Retained (π : Law X) (len : X → H) (t : ℝ) :=
  {l : H // t ≤ π.prob (fun x => len x = l)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def slice (π : Law X) (len : X → H) {t : ℝ} (ht : 0 < t)
    (l : Retained π len t) : Law X :=
  π.given (fun x => len x = l.val) (ht.trans_le l.property)
omit [Fintype H] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slice_support (π : Law X) (len : X → H) {t : ℝ} (ht : 0 < t)
    {l : Retained π len t} {x : X} (hx : 0 < (π.slice len ht l).wt x) :
    0 < π.wt x ∧ len x = l.val := by
  by_cases h : len x = l.val
  · simp only [slice,given,h,↓reduceIte] at hx
    rw [lt_div_iff₀ (ht.trans_le l.property),zero_mul] at hx
    exact ⟨hx,h⟩
  · simp [slice,given,h] at hx
omit [Fintype H] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slice_bound (π : Law X) (len : X → H) {t : ℝ} (ht : 0 < t)
    (l : Retained π len t) (E : X → Prop) :
    (π.slice len ht l).prob E ≤ π.prob E / t :=
  (π.given_bound _ (ht.trans_le l.property) E).trans
    (div_le_div_of_nonneg_left (π.prob_nonneg _) ht l.property)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem support_point (π : Law X) : ∃ x, 0 < π.wt x := by
  by_contra! h
  have h' := sum_nonpos (s := univ) (fun x _ => h x)
  rw [π.total] at h'
  norm_num at h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_distribution (π : Law X) (len : X → H) {t κ : ℝ} (ht : 0 < t)
    (hκ : κ < 1) (hc : Fintype.card H * t ≤ κ) :
    ∃ ρ : Law (Retained π len t), ∀ f : X → ℝ, (∀ x, f x ∈ Set.Icc 0 1) →
      |ρ.mean (fun l => (π.slice len ht l).mean f) - π.mean f| ≤ κ := by
  let ν := π.map len
  let G := fun l => t ≤ π.prob (fun x => len x = l)
  have hmass : 1 - ν.prob G ≤ κ := by
    unfold ν
    rw [prob_map]
    exact (π.frequent_mass len ht.le).trans hc
  have hpos : 0 < ν.prob G := by linarith
  obtain ⟨a,_,ha⟩ := ν.prob_pos hpos
  let lift := fun l => if h : G l then (⟨l,h⟩ : Retained π len t) else ⟨a,ha⟩
  let ψ := ν.given G hpos
  refine ⟨ψ.map lift,?_⟩
  intro f hf
  let g := fun l => (π.fiber len l).mean f
  have hg (l : H) : g l ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mean_nonneg _ fun x => (hf x).1, mean_le _ fun x => (hf x).2⟩
  have hgood : (ψ.map lift).mean (fun l => (π.slice len ht l).mean f) = ψ.mean g := by
    rw [mean_map,mean,mean]
    apply sum_congr rfl
    intro l _
    by_cases he : G l
    · have hp : 0 < π.prob (fun x => len x = l) := ht.trans_le he
      simp only [lift,he,↓reduceDIte,slice,g,fiber,hp]
    · simp [ψ,given,he]
  rw [hgood,←disintegrate π len f]
  exact (ν.mean_given_error _ hpos g hg).trans hmass
end Law
end
end Selection
end Bounty.Regular82
end SourceSelectSlice
section SourceSelectProject
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Law
variable {I P J : Type} [Fintype I] [Fintype P] [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem projection_event (μ : Law P) (e : J ↪ I) (T : Finset J) (z : J → P) :
    (product (fun _ : I => μ)).prob (fun x => ∀ j ∈ T, x (e j) = z j) =
      ∏ j ∈ T, μ.wt (z j) := by
  induction T using Finset.induction_on with
  | empty => simp [prob,mean_const]
  | @insert j T hj ih =>
    have hsep (x : I → P) (a : P) :
        (∀ k ∈ insert j T, Function.update x (e j) a (e k) = z k) ↔
        a = z j ∧ ∀ k ∈ T, x (e k) = z k := by
      rw [forall_mem_insert, Function.update_self]
      apply and_congr_right
      intro _
      apply forall_congr'
      intro k
      apply forall_congr'
      intro hk
      have hne : e k ≠ e j := fun he => hj (e.injective he ▸ hk)
      rw [Function.update_of_ne hne]
    rw [prod_insert hj,←ih,prob, resample_one (fun _ => μ) (e j)]
    conv_rhs =>
      rw [prob,←mul_mean]
    apply congrArg (product (fun _ : I => μ)).mean
    funext x
    let G := fun a => ∀ k ∈ insert j T, Function.update x (e j) a (e k) = z k
    let H := ∀ k ∈ T, x (e k) = z k
    change μ.prob G = μ.wt (z j) * (@ite ℝ H (Classical.propDecidable H) 1 0)
    have he : G = fun a => a = z j ∧ H := funext fun a => propext (hsep x a)
    rw [he]
    by_cases h : H
    · simpa only [h,and_true,↓reduceIte,mul_one] using (prob_eq μ (z j))
    · simp [h,prob,mean]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem projection_wt (μ : Law P) (e : J ↪ I) (z : J → P) :
    ((product (fun _ : I => μ)).map (fun x => x ∘ e)).wt z =
      (product (fun _ : J => μ)).wt z := by
  change (product (fun _ : I => μ)).prob (fun x => x ∘ e = z) = _
  have he : (fun x : I → P => x ∘ e = z) =
      (fun x => ∀ j ∈ univ, x (e j) = z j) := by
    funext x
    simp [funext_iff]
  rw [he, projection_event]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem projection_prob (μ : Law P) (e : J ↪ I) (E : (J → P) → Prop) :
    (product (fun _ : I => μ)).prob (fun x => E (x ∘ e)) =
      (product (fun _ : J => μ)).prob E := by
  rw [←prob_map (product (fun _ : I => μ)) (fun x => x ∘ e) E]
  simp only [prob,mean,projection_wt]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_density [Nonempty P] (μ ν : Law (I → P)) (T : Finset I)
    {A : ℝ} (ha : ∀ z : I → P, μ.prob (fun x => ∀ i ∈ T, x i = z i) ≤
      A * ν.prob (fun x => ∀ i ∈ T, x i = z i))
    (E : (I → P) → Prop) (he : Local T E) :
    μ.prob E ≤ A * ν.prob E := by
  let project := fun (x : I → P) (i : T) => x i
  let restore := fun (z : T → P) (i : I) =>
    if hi : i ∈ T then z ⟨i,hi⟩ else Classical.arbitrary P
  have hproj (x : I → P) (z : T → P) :
      project x = z ↔ ∀ i ∈ T, x i = restore z i := by
    constructor
    · intro h i hi
      simpa [project,restore,hi] using congrFun h ⟨i,hi⟩
    · intro h
      funext i
      simpa [project,restore,i.property] using h i i.property
  have hd (z : T → P) : (μ.map project).wt z ≤ A * (ν.map project).wt z := by
    simp only [map, hproj]
    exact ha (restore z)
  have hlocal (x : I → P) : E (restore (project x)) ↔ E x := by
    exact he _ _ fun i hi => by simp [restore,project,hi]
  have h := prob_density _ _ hd (fun z => E (restore z))
  simpa only [prob_map,hlocal] using h
end Law
namespace Record
variable {I P R J : Type} [Fintype I] [Fintype P] [Fintype J] [Nonempty P]
    (r : Record I P R) (ν : Law P) (W : Set P) (p d : ℕ)
    {δ D : ℝ} (hd : 0 < δ) (hD : 0 < D)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem projected_control {x : I → P}
    (h : r.success (fun _ => ν) W p d hd hD x) (e : J ↪ I)
    (he : ∀ j, e j ∈ r.pick (fun _ => ν) W p d hd hD x) :
    let μ₀ := (r.redraw (fun _ => ν) W p d hd hD x).map (fun t => t ∘ e)
    let μ₁ := Law.product (fun _ : J => ν)
    (∀ (U : Finset J), U.card ≤ p → ∀ E, Local U E → μ₀.prob E ≤ D * μ₁.prob E) ∧
    (∀ E, μ₀.prob E ≤ (1 / δ) * μ₁.prob E) := by
  let μ := Law.product (fun _ : I => ν)
  let ρ := r.redraw (fun _ => ν) W p d hd hD x
  let S := r.pick (fun _ => ν) W p d hd hD x
  constructor
  · intro U hu E hE
    rw [Law.prob_map, ←Law.projection_prob ν e E]
    apply Law.local_density ρ μ (U.map e)
    · intro z
      have hsub : U.map e ⊆ S := by
        intro i hi
        obtain ⟨j,_,rfl⟩ := mem_map.mp hi
        exact he j
      exact r.redraw_marginal (fun _ => ν) W p d hd hD h
        ⟨U.map e,hsub,by simpa using hu,z⟩
    · intro y z hyz
      exact hE _ _ fun j hj => hyz (e j) (mem_map.mpr ⟨j,hj,rfl⟩)
  · intro E
    rw [Law.prob_map, ←Law.projection_prob ν e E]
    apply Law.prob_density
    intro t
    have hh := (r.pick_spec (fun _ => ν) W p d hd hD h).2.1
    rw [redraw, dite_eq_left h,one_div,inv_mul_eq_div]
    exact (Law.given_density _ _ _ t).trans
      (div_le_div_of_nonneg_left (μ.nonneg t) hd hh)
end Record
end
end Selection
end Bounty.Regular82
end SourceSelectProject
section SourceSelectTransport
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Law
variable {I J X P : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype P]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem varying_projection (π : Law X) (base : X → Law (I → P)) (ν : Law P)
    (e : X → J ↪ I) {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ y, (π.bind base).wt y ≤ C * (product (fun _ : I => ν)).wt y)
    (v : J → P) :
    (π.bind (fun x => (base x).map (fun y => y ∘ e x))).wt v ≤
      C * Fintype.card (J ↪ I) * (product (fun _ : J => ν)).wt v := by
  let E := fun (f : J ↪ I) (y : I → P) => y ∘ f = v
  let F := fun y => ∃ f, E f y
  let U := product (fun _ : I => ν)
  have hU : U.prob F ≤ Fintype.card (J ↪ I) * (product (fun _ : J => ν)).wt v :=
    U.prob_exists_le E fun f => (projection_wt ν f v).le
  have h := (prob_density _ _ hd F).trans (mul_le_mul_of_nonneg_left hU hc)
  rw [prob_bind,←mul_assoc] at h
  apply le_trans _ h
  apply π.mean_mono
  intro x
  exact (base x).prob_mono (fun _ hy => ⟨e x,hy⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_sum (μ : Law P) {S : Finset I} (hs : S.Nonempty)
    (e : J ≃ S) (base : Law (I → P)) (f : P → ℝ) :
    (base.map (fun y j => y (e j))).mean (fun z => ∑ j, f (z j)) =
      Fintype.card J * (coordinate μ S base).mean f := by
  let _ : Nonempty S := hs.to_subtype
  rw [mean_map,mean_sum base univ (fun j y => f (y (e j))),
    coordinate,dite_eq_left hs,mean_bind,Fintype.card_congr e]
  simp only [mean_map]
  have he : ∑ j, base.mean (fun y => f (y (e j))) =
      ∑ i : S, base.mean (fun y => f (y i)) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [he]
  simp only [mean,uniform, ← mul_sum, ← mul_assoc]
  rw [mul_inv_cancel₀ (by positivity),one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conditioned_projection (π : Law X) (base : X → Law (I → P)) (ν : Law P)
    (G : X → Prop) (h : 0 < π.prob G) (e : X → J ↪ I)
    {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ y, (π.bind base).wt y ≤ C * (product (fun _ : I => ν)).wt y)
    (v : J → P) :
    ((π.given G h).bind (fun x => (base x).map (fun y => y ∘ e x))).wt v ≤
      C / π.prob G * Fintype.card (J ↪ I) * (product (fun _ : J => ν)).wt v :=
  varying_projection _ base ν e (div_nonneg hc h.le) (bind_density_condition π base _ _ h hd) v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem projected_coordinate_mean (π : Law X) (base : X → Law (I → P)) (ν : Law P)
    (pick : X → Finset I) (e : X → J ↪ I)
    (support : ∀ x, 0 < π.wt x → (pick x).Nonempty ∧
      ∃ e' : J ≃ (pick x), ∀ j, (e' j).val = e x j)
    (f : P → ℝ) :
    (π.bind (fun x => (base x).map (fun y => y ∘ e x))).mean (fun z => ∑ j, f (z j)) =
      Fintype.card J * (π.bind (fun x => coordinate ν (pick x) (base x))).mean f := by
  rw [mean_bind,mean_bind,←mul_mean,mean,mean]
  apply sum_congr rfl
  intro x _
  rcases (π.nonneg x).eq_or_lt with hx | hx
  · simp [←hx]
  · obtain ⟨hs,e',he⟩ := support x hx
    have heq : (fun y : I → P => y ∘ e x) = fun y j => y (e' j) := by
      funext y j
      simp [he]
    rw [heq,selected_sum ν hs e' (base x) f]
end Law
end
end Selection
end Bounty.Regular82
end SourceSelectTransport
section SourceSelectLayout
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
variable {I S J : Type} [Fintype I] [Fintype S] [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def packetLength (pick : S → Finset I) (s : S) : Fin (Fintype.card I + 1) :=
  ⟨(pick s).card,Nat.lt_succ_of_le (card_le_univ _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Lengths (π : Law S) (pick : S → Finset I) (t : ℝ) :=
  Law.Retained π (packetLength pick) t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Onto (e : J ↪ I) (U : Finset I) : Prop :=
  ∃ f : J ≃ U, ∀ j, (f j).val = e j
omit [Fintype I] [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Onto.range {e : J ↪ I} {U : Finset I} (h : Onto e U) (i : I) :
    i ∈ U ↔ ∃ j, e j = i := by
  obtain ⟨f,hf⟩ := h
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := f.surjective ⟨i,hi⟩
    exact ⟨j,by rw [←hf,hj]⟩
  · rintro ⟨j,rfl⟩
    rw [←hf]
    exact (f j).property
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Onto.size {e : J ↪ I} {U : Finset I} (h : Onto e U) :
    Fintype.card J = U.card := by
  obtain ⟨f,_⟩ := h
  simpa using Fintype.card_congr f
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem onto_of_size (U : Finset I) (h : Fintype.card J = U.card) :
    ∃ e : J ↪ I, Onto e U := by
  let f : J ≃ U := Fintype.equivOfCardEq (by simpa using h)
  exact ⟨⟨fun j => (f j).val, fun _ _ h => f.injective (Subtype.ext h)⟩,f,fun _ => rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slice_layout (π : Law S) (pick : S → Finset I)
    {t : ℝ} (ht : 0 < t) (l : Lengths π pick t)
    (hJ : Fintype.card J = l.val.val) :
    ∃ e : S → J ↪ I, ∀ s, 0 < (π.slice (packetLength pick) ht l).wt s →
      Onto (e s) (pick s) := by
  let σ := π.slice (packetLength pick) ht l
  have h (s : S) (hs : 0 < σ.wt s) : Fintype.card J = (pick s).card := by
    have hlen := (π.slice_support (packetLength pick) ht hs).2
    exact hJ.trans (congrArg Fin.val hlen.symm)
  obtain ⟨s₀,h₀⟩ := σ.support_point
  obtain ⟨e₀,_⟩ := onto_of_size (pick s₀) (h s₀ h₀)
  let e := fun s => if hs : 0 < σ.wt s then (onto_of_size (pick s) (h s hs)).choose else e₀
  refine ⟨e,?_⟩
  intro s hs
  change Onto (e s) (pick s)
  simp only [e, show 0 < σ.wt s from hs, ↓reduceDIte]
  exact (onto_of_size (pick s) (h s hs)).choose_spec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem embeddings_le (hi : 0 < Fintype.card I) (hj : Fintype.card J ≤ Fintype.card I) :
    (Fintype.card (J ↪ I) : ℝ) ≤ (Fintype.card I : ℝ) ^ Fintype.card I := by
  have h : Fintype.card (J ↪ I) ≤ Fintype.card (J → I) :=
    Fintype.card_le_of_injective (fun e : J ↪ I => (e : J → I))
      (fun _ _ h => DFunLike.coe_injective h)
  rw [Fintype.card_fun] at h
  exact_mod_cast h.trans (Nat.pow_le_pow_right hi hj)
end
end Selection
end Bounty.Regular82
end SourceSelectLayout
section SourceSelectFlat
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Law
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P] [Nonempty P]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_power (E : (J → P) → Prop) :
    (product (fun _ : J => uniform P)).prob E =
      (univ.filter E).card / (Fintype.card (J → P) : ℝ) := by
  rw [← prob_uniform]
  have hw (x : J → P) : (product (fun _ : J => uniform P)).wt x =
      (uniform (J → P)).wt x := by
    simp [product,uniform]
  simp only [prob,mean,hw]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flat_projection (G : (I → P) → Prop)
    (h : 0 < (product (fun _ : I => uniform P)).prob G)
    (e : J ↪ I) (hloc : ∀ x y, x ∘ e = y ∘ e → (G x ↔ G y)) :
    let μ := ((product (fun _ : I => uniform P)).given G h).map (fun x => x ∘ e)
    ∃ D : Finset (J → P), D.Nonempty ∧
      ∀ E : (J → P) → Prop, μ.prob E = ((D.filter E).card : ℝ) / (D.card : ℝ) := by
  let F := fun z : J → P => ∃ x : I → P, G x ∧ x ∘ e = z
  have he (x : I → P) : G x ↔ F (x ∘ e) := by
    constructor
    · exact fun hx => ⟨x,hx,rfl⟩
    · rintro ⟨y,hy,he⟩
      exact (hloc y x he).mp hy
  let D := univ.filter F
  obtain ⟨x,_,hx⟩ := prob_pos _ h
  refine ⟨D,⟨x ∘ e,mem_filter.mpr ⟨mem_univ _, (he x).mp hx⟩⟩,?_⟩
  intro E
  rw [prob_map,prob_given]
  have hd : (product (fun _ : I => uniform P)).prob G =
      (D.card : ℝ) / (Fintype.card (J → P) : ℝ) := by
    rw [show G = (fun x => F (x ∘ e)) from funext fun x => propext (he x)]
    rw [projection_prob (uniform P) e F,uniform_power]
    apply congrArg (fun V : Finset (J → P) => (V.card : ℝ) / (Fintype.card (J → P) : ℝ))
    ext z
    simp [D]
  have hn : (product (fun _ : I => uniform P)).prob (fun x => G x ∧ E (x ∘ e)) =
      ((D.filter E).card : ℝ) / (Fintype.card (J → P) : ℝ) := by
    simp only [he]
    rw [projection_prob (uniform P) e (fun z => F z ∧ E z),uniform_power]
    apply congrArg (fun V : Finset (J → P) => (V.card : ℝ) / (Fintype.card (J → P) : ℝ))
    ext z
    simp [D]
  rw [hd,hn,div_div_div_cancel_right₀ (by positivity)]
end Law
namespace Record
variable {I J P R : Type} [Fintype I] [Fintype J] [Fintype P] [Nonempty P]
    (r : Record I P R) (W : Set P) (p d : ℕ)
    {δ D : ℝ} (hd : 0 < δ) (hD : 0 < D)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem projected_flat {x : I → P}
    (h : r.success (fun _ => Law.uniform P) W p d hd hD x)
    (e : J ↪ I) (he : ∀ i, i ∈ r.pick (fun _ => Law.uniform P) W p d hd hD x ↔
      ∃ j, e j = i) :
    let μ := (r.redraw (fun _ => Law.uniform P) W p d hd hD x).map (fun t => t ∘ e)
    ∃ B : Finset (J → P), B.Nonempty ∧
      ∀ E : (J → P) → Prop, μ.prob E = ((B.filter E).card : ℝ) / (B.card : ℝ) := by
  rw [redraw,dite_eq_left h]
  apply Law.flat_projection
  intro y z hyz
  let ν := fun _ : I => Law.uniform P
  let S := r.pick ν W p d hd hD x
  apply (r.families (Law.product ν) W p hd hD S (r.read S x)).property
  intro i hi
  obtain ⟨j,rfl⟩ := (he i).mp hi
  exact congrFun hyz j
end Record
end
end Selection
end Bounty.Regular82
end SourceSelectFlat
section SourceSelectCells
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Record
variable {P I J X M Q : Type} [Fintype P] [Fintype I] [Fintype J] [Fintype X] [Nonempty P]
omit [Fintype P] [Nonempty P] [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_image (adj : X → P → Prop) (x : X)
    (S : Finset I) (e : J ↪ I) (he : ∀ i, i ∈ S ↔ ∃ j, e j = i)
    (y : I → P) :
    (count adj univ (y ∘ e) x).val = (count adj S y x).val := by
  simp only [count]
  apply card_bij (fun j _ => e j)
  · intro j hj
    exact mem_filter.mpr ⟨(he _).mpr ⟨j,rfl⟩,(mem_filter.mp hj).2⟩
  · exact fun _ _ _ _ h => e.injective h
  · intro i hi
    obtain ⟨j,rfl⟩ := (he i).mp (mem_filter.mp hi).1
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,rfl⟩
variable (adj : X → P → Prop) (block : X → M) (tag : P → Q) (a : P)
    (W : Set P) (p d : ℕ) {δ D : ℝ} (hd : 0 < δ) (hD : 0 < D)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_projection {x : I → P}
    (h : (realData adj block tag a).success (fun _ => Law.uniform P) W p d hd hD x)
    (e : J ↪ I) (he : ∀ i, i ∈ (realData adj block tag a).pick
      (fun _ => Law.uniform P) W p d hd hD x ↔ ∃ j, e j = i)
    (y : J → P)
    (hy : 0 < (((realData adj block tag a).redraw
      (fun _ => Law.uniform P) W p d hd hD x).map (fun t => t ∘ e)).wt y) :
    count adj univ y = count adj univ (x ∘ e) ∧
    ∀ j, score adj block (y j) = score adj block (x (e j)) ∧ tag (y j) = tag (x (e j)) := by
  let r := realData (I := I) adj block tag a
  let ν := fun _ : I => Law.uniform P
  let S := r.pick ν W p d hd hD x
  let μ := r.redraw ν W p d hd hD x
  obtain ⟨z,hz,hzy⟩ := μ.prob_pos (E := fun t => t ∘ e = y) hy
  subst y
  have hr := (r.redraw_support ν W p d hd hD h hz).1
  constructor
  · funext u
    apply Fin.ext
    rw [count_image adj u S e he z,count_image adj u S e he x]
    exact congrArg Fin.val (congrFun (congrArg Prod.fst hr) u)
  · exact fun j => extras_of_read_eq adj block tag a hr ((he _).mpr ⟨j,rfl⟩)
end Record
end
end Selection
end Bounty.Regular82
end SourceSelectCells
section SourceSelectOutput
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Law
variable {S : Type} [Fintype S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_mono_on (π : Law S) {E F : S → Prop}
    (h : ∀ s, 0 < π.wt s → E s → F s) : π.prob E ≤ π.prob F := by
  apply mean_mono_on
  intro s hs
  by_cases he : E s
  · simp [he,h s hs he]
  · by_cases hf : F s <;> simp [he,hf]
end Law
namespace Raw
variable {I S J P R : Type} [Fintype I] [Fintype S] [Fintype J] [Fintype P] [Nonempty P]
    {r : Record I P R} {d p : ℕ} {κ C D δ : ℝ} {hd : 0 < δ} {hD : 0 < D}
    {π : Law S} {orig : S → I → P} {pick : S → Finset I} {base : S → Law (I → P)}
    (raw : Raw r (Law.uniform P) p d hd hD κ C π orig pick base)
include raw in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem size {s : S} (hs : 0 < π.wt s) : d ≤ (pick s).card := by
  obtain ⟨W,h,he,_⟩ := raw.valid s hs
  rw [he]
  exact (r.pick_spec _ W p d hd hD h).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def projected (base : S → Law (I → P)) (e : S → J ↪ I) (s : S) : Law (J → P) :=
  (base s).map (fun y => y ∘ e s)
include raw in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem control {e : S → J ↪ I} {s : S} (hs : 0 < π.wt s)
    (he : Onto (e s) (pick s)) :
    Packet.Controlled (projected base e s) p D (1/δ) := by
  obtain ⟨W,h,hp,hb⟩ := raw.valid s hs
  rw [hp] at he
  rw [projected,hb]
  exact r.projected_control _ W p d hd hD h (e s)
    (fun j => (he.range _).mpr ⟨j,rfl⟩)
include raw in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flat {e : S → J ↪ I} {s : S} (hs : 0 < π.wt s)
    (he : Onto (e s) (pick s)) :
    ∃ B : Finset (J → P), B.Nonempty ∧ ∀ E : (J → P) → Prop,
      (projected base e s).prob E = ((B.filter E).card : ℝ) / B.card := by
  obtain ⟨W,h,hp,hb⟩ := raw.valid s hs
  rw [hp] at he
  rw [projected,hb]
  exact r.projected_flat W p d hd hD h (e s) he.range
include raw in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coordinate_identity (hdlen : 0 < d)
    (σ : Law S) (hσ : ∀ s, 0 < σ.wt s → 0 < π.wt s)
    (e : S → J ↪ I) (he : ∀ s, 0 < σ.wt s → Onto (e s) (pick s))
    (f : P → ℝ) :
    (σ.bind (projected base e)).mean (fun y => (∑ j, f (y j)) / Fintype.card J) =
      σ.mean (fun s => (Law.coordinate (Law.uniform P) (pick s) (base s)).mean f) := by
  have hsize (s : S) (hs : 0 < σ.wt s) : 0 < (pick s).card :=
    hdlen.trans_le (raw.size (hσ s hs))
  obtain ⟨s,hs⟩ := σ.support_point
  have hj : 0 < (Fintype.card J : ℝ) := by
    rw [(he s hs).size]
    exact_mod_cast hsize s hs
  have hh := Law.projected_coordinate_mean σ base (Law.uniform P) pick e
    (fun s hs => ⟨card_pos.mp (hsize s hs),he s hs⟩) f
  simp only [div_eq_mul_inv]
  unfold projected
  rw [Law.mean_mul,hh,Law.mean_bind]
  field_simp
variable {X M Q : Type} [Fintype X]
    {adj : X → P → Prop} {block : X → M} {tag : P → Q} {a : P}
    (recorded : Raw (Record.realData adj block tag a) (Law.uniform P) p d hd hD κ C
      π orig pick base)
include recorded in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem read {e : S → J ↪ I} {s : S} (hs : 0 < π.wt s)
    (he : Onto (e s) (pick s)) {y : J → P} (hy : 0 < (projected base e s).wt y) :
    Record.count adj univ y = Record.count adj univ (orig s ∘ e s) ∧
    ∀ j, Record.score adj block (y j) = Record.score adj block (orig s (e s j)) ∧
      tag (y j) = tag (orig s (e s j)) := by
  obtain ⟨W,h,hp,hb⟩ := recorded.valid s hs
  rw [hp] at he
  rw [projected,hb] at hy
  exact Record.fixed_projection adj block tag a W p d hd hD h (e s) he.range y hy
include recorded in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed {e : S → J ↪ I} {s : S} (hs : 0 < π.wt s)
    (he : Onto (e s) (pick s)) {y z : J → P} (hy : 0 < (projected base e s).wt y)
    (hz : 0 < (projected base e s).wt z) :
    Record.count adj univ y = Record.count adj univ z ∧
    ∀ j, Record.score adj block (y j) = Record.score adj block (z j) ∧
      tag (y j) = tag (z j) := by
  have h₁ := recorded.read hs he hy
  have h₂ := recorded.read hs he hz
  exact ⟨h₁.1.trans h₂.1.symm,fun j =>
    ⟨(h₁.2 j).1.trans (h₂.2 j).1.symm,(h₁.2 j).2.trans (h₂.2 j).2.symm⟩⟩
end Raw
end
end Selection
end Bounty.Regular82
end SourceSelectOutput
section SourceSelectFinish
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Raw
variable {P X M Q I S : Type} [Fintype P] [Nonempty P] [Fintype X]
  [Fintype I] [Fintype S] {d p : ℕ} {δ D κ C t a : ℝ}
  {hd : 0 < δ} {hD : 0 < D} {adj : X → P → Prop} {block : X → M}
  {tag : P → Q} {z₀ : P} {π : Law S} {orig : S → I → P}
  {pick : S → Finset I} {base : S → Law (I → P)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finish
    (raw : Raw (Record.realData adj block tag z₀) (Law.uniform P) p d hd hD κ C
      π orig pick base)
    (hI : Fintype.card I = 2 * d) (hdlen : 0 < d) (hc : 0 ≤ C)
    (ht : 0 < t) (hm : (Fintype.card I + 1 : ℝ) * t ≤ κ) (hk : κ < 1)
    (ha : 0 ≤ a) (hcap : ∀ q, (Law.uniform P).prob (fun z => tag z = q) ≤ a)
    (J : Lengths π pick t → Type) [∀ l, Fintype (J l)]
    (hJ : ∀ l, Fintype.card (J l) = l.val.val) :
    ∃ (ρ : Law (Lengths π pick t)) (σ : Lengths π pick t → Law S)
        (output : ∀ l, S → Law (J l → P)),
      OnePacket adj block tag d p δ D κ
        (C / t * (Fintype.card I : ℝ) ^ Fintype.card I)
        (2 * (Fintype.card I * (a / κ)) / t)
        (2 * (Fintype.card I * (Fintype.card I * (a / κ))) / t) ρ σ output := by
  let L := Lengths π pick t
  let len := packetLength pick
  let σ := π.slice len ht
  have hlen : (Fintype.card (Fin (Fintype.card I + 1)) : ℝ) * t ≤ κ := by
    simpa using hm
  obtain ⟨ρ,hρ⟩ := π.retained_distribution len ht hk hlen
  choose e he using fun l : L => slice_layout π pick ht l (hJ l)
  let output := fun l : L => projected base (e l)
  have hσ (l : L) (s : S) (hs : 0 < (σ l).wt s) : 0 < π.wt s :=
    (π.slice_support len ht hs).1
  have hu (l : L) : d ≤ Fintype.card (J l) ∧ Fintype.card (J l) ≤ Fintype.card I := by
    obtain ⟨s,hs⟩ := (σ l).support_point
    rw [(he l s hs).size]
    exact ⟨raw.size (hσ l s hs),card_le_univ _⟩
  have htag := raw.tags tag ha hcap
  refine ⟨ρ,σ,output,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro l
    exact ⟨(hu l).1, (hu l).2.trans_eq hI⟩
  · intro l s hs
    exact raw.control (e := e l) (hσ l s hs) (he l s hs)
  · intro l s hs
    exact raw.flat (e := e l) (hσ l s hs) (he l s hs)
  · intro l s hs y z hy hz
    exact raw.fixed (e := e l) (hσ l s hs) (he l s hs) hy hz
  · intro l y
    have hp := ht.trans_le l.property
    have h := Law.conditioned_projection π base (Law.uniform P) _ hp (e l) hc raw.density y
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (Law.nonneg _ _)
    have hi : 0 < Fintype.card I := by omega
    exact mul_le_mul (div_le_div_of_nonneg_left hc ht l.property)
      (embeddings_le hi (hu l).2) (by positivity) (div_nonneg hc ht.le)
  · intro f hf
    let g := fun s => (Law.coordinate (Law.uniform P) (pick s) (base s)).mean f
    have hg (s : S) : g s ∈ Set.Icc (0:ℝ) 1 :=
      ⟨Law.mean_nonneg _ (fun z => (hf z).1),Law.mean_le _ (fun z => (hf z).2)⟩
    have hz : (fun l => ((σ l).bind (output l)).mean
        (fun y => (∑ j, f (y j)) / Fintype.card (J l))) =
        (fun l => (σ l).mean g) := by
      funext l
      exact raw.coordinate_identity hdlen (σ l) (hσ l) (e l) (he l) f
    rw [hz]
    exact (abs_sub_le _ _ _).trans
      ((add_le_add (hρ g hg) (raw.mean f hf)).trans (by linarith))
  · intro l q
    let E := fun s => ∃ i, tag (orig s i) = q
    apply le_trans _ ((π.slice_bound len ht l E).trans
      (div_le_div_of_nonneg_right (htag.1 q) ht.le))
    apply Law.prob_mono_on
    intro s hs hx
    obtain ⟨y,hy⟩ := (output l s).support_point
    obtain ⟨j,hj⟩ := hx y hy
    have hf := raw.read (e := e l) (hσ l s hs) (he l s hs) hy
    exact ⟨e l s j, (hf.2 j).2.symm.trans hj⟩
  · intro l
    let E := fun s => ¬Function.Injective (fun i => tag (orig s i))
    apply le_trans _ ((π.slice_bound len ht l E).trans
      (div_le_div_of_nonneg_right htag.2 ht.le))
    apply Law.prob_mono_on
    intro s hs hx hinj
    obtain ⟨y,hy⟩ := (output l s).support_point
    have hf := raw.read (e := e l) (hσ l s hs) (he l s hs) hy
    apply hx y hy
    intro j k heq
    exact (e l s).injective (hinj (((hf.2 j).2.symm.trans heq).trans (hf.2 k).2))
end Raw
end
end Selection
end Bounty.Regular82
end SourceSelectFinish
