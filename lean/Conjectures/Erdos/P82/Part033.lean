import Conjectures.Erdos.P82.Part032

section SourceEntPotential
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {F : Type} [AddCommGroup F] [Fintype F]
variable {C : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem M_ge (hC : 1 ≤ C) : 2 ≤ M C := by unfold M; linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eps_pos (hC : 1 ≤ C) : 0 < eps C := by
  unfold eps
  have hm : 0 < M C := by linarith [M_ge hC]
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eps_small (hC : 1 ≤ C) : eps C ≤ 1/2 := by
  unfold eps
  have hm := M_ge hC
  rw [div_le_iff₀ (by linarith : 0 < 100*M C)]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem contract_big {B H₀ D d I Δ : ℝ} (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hI : 0 ≤ I) (he : 2*d+I=D) (hi : Δ=B-H₀+I) (hb : eps C*B ≤ Δ) :
    H₀+M C*d ≤ (1-eps C)*(B+M C*D) := by
  have hm := M_ge hC
  have h1 := mul_le_mul_of_nonneg_right (eps_small hC)
    (mul_nonneg (show 0 ≤ M C by linarith) hD)
  have h2 := mul_le_mul_of_nonneg_right hm hI
  have h3 := congrArg (fun x => M C*x) he
  linarith only [h1,h2,h3,hi,hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem contract_small {B D d I Δ b' w' A : ℝ} (hC : 1 ≤ C)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hI : 0 ≤ I) (hΔ : 0 ≤ Δ) (he : 2*d+I=D)
    (hi : A ≤ B+I) (hb : Δ ≤ eps C*B)
    (hq : b' ≤ 2*C*(I+2*Δ)) (hw : w' ≤ A + 2*C*(I+2*Δ)) :
    b'+M C*(d+Δ)+(1/10)*w' ≤ (1-eps C)*(B+M C*D) := by
  have hm := M_ge hC
  have h1 := mul_le_mul_of_nonneg_right (eps_small hC)
    (mul_nonneg (show 0 ≤ M C by linarith) hD)
  have h2 := mul_le_mul_of_nonneg_right (eps_small hC) hB
  have h3 := congrArg (fun x => M C*x) he
  have h4 : M C*Δ ≤ B/100 := by
    have hm' : 0 < M C := by linarith
    apply le_trans (mul_le_mul_of_nonneg_left hb hm'.le)
    unfold eps
    field_simp <;> linarith
  have h5 := mul_le_mul_of_nonneg_right
    (show 2.2*C+0.1 ≤ M C/2 by unfold M; linarith) hI
  have h6 := mul_le_mul_of_nonneg_right
    (show 4.4*C ≤ M C by unfold M; linarith) hΔ
  linarith only [h1,h2,h3,h4,h5,h6,hi,hq,hw,hB]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def potential (C : ℝ) (q p : F → ℝ) := H q + M C * KL q p
omit [AddCommGroup F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem potential_nn {p q : F → ℝ} (hC : 1 ≤ C)
    (hq : Prob q) (hp : Prob p) (hd : Dom q p) : 0 ≤ potential C q p :=
  /- term -/ add_nonneg (H_nn hq) (mul_nonneg (by linarith [M_ge hC]) (kl_nn hq hp hd))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem potential_push {p q : F → ℝ} (hC : 1 ≤ C)
    (hq : Prob q) (hp : Prob p) (hd : Dom q p) (V : AddSubgroup F) :
    potential C (push q (QuotientAddGroup.mk' V)) (push p (QuotientAddGroup.mk' V)) ≤
    H (push q (QuotientAddGroup.mk' V)) + M C * KL q p :=
  /- term -/ add_le_add le_rfl (mul_le_mul_of_nonneg_left (kl_push hq hp hd _) (by linarith [M_ge hC]))
end
end Bounty.Regular82.Ent
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {F : Type} [AddCommGroup F] [Fintype F]
variable {m : ℕ} {C : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_H_le {p : X → ℝ} (hp : Prob p) (f : X → Y) : H (push p f) ≤ H p := by
  unfold H cross
  rw [← av_push]
  apply av_mono hp
  intro x hx
  apply neg_le_neg
  apply log_le_log hx
  have h := single_le_sum (f := fun t => if f t = f x then p t else 0)
    (fun y _ => ite_nonneg (hp.1 y) le_rfl) (mem_univ x)
  simp only [ite_true] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atom_halving (hg : GGMT m C) (hC : 1 ≤ C) (hm : ∀ x : F, m • x = 0)
    {p q : F → ℝ} (hp : Prob p) (hq : Prob q) (hd : Dom q (conv p p)) :
    ∃ (V : AddSubgroup F) (r : F → ℝ), Prob r ∧ Dom r p ∧
      potential C (push r (QuotientAddGroup.mk' V)) (push p (QuotientAddGroup.mk' V)) +
        (1/10)*log (Nat.card V) ≤ (1-eps C) * potential C q (conv p p) := by
  have hD := kl_nn hq (prob_conv hp hp) hd
  have hI := halves_info_nn hp hq hd
  have he := halves_chain hp hq hd
  have hi := delta_identity q (halves p)
  rcases le_total (eps C*H q) (delta q (halves p)) with hbig|hsmall
  · have hmp := halves_mix_prob hp hq hd
    have hmd : Dom (mix q (halves p)) p := mix_halves_dom hp
    refine ⟨⊥,mix q (halves p),hmp,hmd,?_⟩
    have h := contract_big hC hD hI he hi hbig
    have hlo : log (Nat.card (⊥ : AddSubgroup F)) = 0 := by simp
    rw [hlo, mul_zero,add_zero]
    apply (potential_push hC hmp hp hmd _).trans
    exact (add_le_add (push_H_le hmp _) le_rfl).trans h
  · obtain ⟨V,hqv,hw⟩ := halves_mean_subgroup hg hC hm hp hq hd
    have hΔ := halves_delta_nn hp hq hd
    have hi' : av q (fun s => H (halves p s)) ≤ H q + pairInfo q (halves p) := by
      unfold delta at hi hΔ
      linarith only [hi,hΔ]
    have hs := contract_small hC (H_nn hq) hD hI hΔ he hi' hsmall hqv hw
    have hav : av q (fun s => residual (halves p s) (V s) + M C*KL (halves p s) p +
          (1/10)*log (Nat.card (V s))) ≤ (1-eps C)*potential C q (conv p p) := by
      rw [av_add, av_add, av_mul, av_mul, halves_cost]
      exact hs
    obtain ⟨s,hqs,hs'⟩ := av_choose hq hav
    have hrs := halves_prob hp (hd s hqs)
    have hds := halves_dom hp s
    refine ⟨V s,halves p s,hrs,hds,?_⟩
    exact (add_le_add (potential_push hC hrs hp hds (V s)) le_rfl).trans hs'
end
end Bounty.Regular82.Ent
end SourceEntPotential
section SourceEntAtom
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {F : Type} [AddCommGroup F] [Fintype F]
variable {m : ℕ} {C : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atom_iter (hg : GGMT m C) (hC : 1 ≤ C) (j : ℕ)
    (hm : ∀ x : F, m • x = 0) {p q : F → ℝ}
    (hp : Prob p) (hq : Prob q) (hd : Dom q (dyad p j)) :
    ∃ (V : AddSubgroup F) (a : F),
      exp (-(potential C q (dyad p j)*(1-eps C)^j)) ≤ mass p V a ∧
      log (Nat.card V) ≤ 10*potential C q (dyad p j) := by
  induction j generalizing F with
  | zero =>
    change Dom q p at hd
    have hkl := kl_nn hq hp hd
    have he : cross q p ≤ potential C q p := by
      have h := mul_le_mul_of_nonneg_right (M_ge hC) hkl
      unfold potential KL
      unfold KL at hkl h
      linarith
    obtain ⟨a,ha,hc⟩ := av_choose hq he
    refine ⟨⊥, a, ?_, ?_⟩
    · rw [dyad,pow_zero,mul_one,mass_bot,← exp_log (hd a ha)]
      apply exp_le_exp.mpr
      unfold cost at hc
      linarith
    · rw [dyad,show log (Nat.card (⊥ : AddSubgroup F)) = 0 by simp]
      exact mul_nonneg (by norm_num) (potential_nn hC hq hp hd)
  | succ j ih =>
    let b := potential C q (dyad p (j+1))
    have hb : 0 ≤ b := potential_nn hC hq (prob_dyad hp _) hd
    obtain ⟨V,r,hr,hdr,hs⟩ := atom_halving hg hC hm (prob_dyad hp j) hq hd
    let f := QuotientAddGroup.mk' V
    have hd' : Dom (push r f) (dyad (push p f) j) := by
      rw [← push_dyad]
      exact dom_push (prob_dyad hp _) hdr f
    obtain ⟨W,z,hz,hw⟩ := ih (quotient_exp hm V) (prob_push hp f) (prob_push hr f) hd'
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective V z
    refine ⟨W.comap f,a,?_,?_⟩
    · rw [← mass_push]
      apply le_trans _ hz
      apply exp_le_exp.mpr
      apply neg_le_neg
      have h0 : 0 ≤ 1-eps C := by linarith [eps_small hC]
      rw [pow_succ, mul_comm ((1-eps C)^j), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg h0 _)
      rw [← push_dyad, mul_comm]
      exact le_trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (log_nat_card_nn V))) hs
    · rw [quotient_log]
      rw [← push_dyad] at hw
      change potential C (push r f) (push (dyad p j) f) +
        (1/10)*log (Nat.card V) ≤ (1-eps C)*b at hs
      change _ ≤ 10*b
      linarith only [hw,hs,mul_nonneg (eps_pos hC).le hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def point (b : F) (x : F) : ℝ := if x = b then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_point (b : F) : Prob (point b) := by
  constructor
  · intro x
    unfold point
    split <;> norm_num
  · simp [point]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_point (b : F) (g : F → ℝ) : av (point b) g = g b := by
  simp [av,point]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atom (hg : GGMT m C) (hC : 1 ≤ C) (hm : ∀ x : F, m • x = 0)
    {p : F → ℝ} (hp : Prob p) (j : ℕ) (b : F) {D : ℝ} (hb : exp (-D) ≤ dyad p j b) :
    ∃ (V : AddSubgroup F) (a : F),
      exp (-(10*M C*D*(1-eps C)^j)) ≤ mass p V a ∧ log (Nat.card V) ≤ 10*M C*D := by
  have hpos := (exp_pos (-D)).trans_le hb
  have hd : Dom (point b) (dyad p j) := by
    intro x hx
    by_cases he : x = b
    · exact he.symm ▸ hpos
    · simp [point,he] at hx
  have h1 : potential C (point b) (dyad p j) ≤ M C*D := by
    have h := log_le_log (exp_pos _) hb
    rw [log_exp] at h
    unfold potential KL H cross
    rw [av_point,av_point]
    have he : cost (point b) b = 0 := by simp [cost,point]
    rw [he, zero_add, sub_zero]
    exact mul_le_mul_of_nonneg_left (show cost (dyad p j) b ≤ D by unfold cost; linarith) (by linarith [M_ge hC])
  obtain ⟨V,a,he,hl⟩ := atom_iter hg hC j hm hp (prob_point b) hd
  refine ⟨V,a,?_,by linarith⟩
  apply le_trans _ he
  apply exp_le_exp.mpr
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith [eps_small hC]) _)
  linarith [potential_nn hC (prob_point b) (prob_dyad hp j) hd]
end
end Bounty.Regular82.Ent
end SourceEntAtom
section SourceEntExponent
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {F : Type} [AddCommGroup F] [Fintype F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def alpha (C : ℝ) := -log (1-eps C) / log 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem alpha_pos {C : ℝ} (hC : 1 ≤ C) : 0 < alpha C := by
  have h1 : 0 < 1-eps C := by linarith [eps_small hC]
  have h2 : 1-eps C < 1 := by linarith [eps_pos hC]
  exact div_pos (neg_pos.mpr (log_neg h1 h2)) (log_pos (by norm_num))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eps_power {C : ℝ} (hC : 1 ≤ C) (j : ℕ) :
    (1-eps C)^j = ((2:ℝ)^j)^(-alpha C) := by
  have h1 : 0 < 1-eps C := by linarith [eps_small hC]
  have h2 : log 2 ≠ 0 := (log_pos (show (1:ℝ)<2 by norm_num)).ne'
  rw [rpow_def_of_pos (by positivity), log_pow, ← exp_log (pow_pos h1 j), log_pow]
  apply congrArg exp
  unfold alpha
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atom_power {m : ℕ} {C : ℝ} (hg : GGMT m C) (hC : 1 ≤ C) (hm : ∀ x : F, m • x = 0)
    {p : F → ℝ} (hp : Prob p) (j : ℕ) (b : F) {D : ℝ} (hb : exp (-D) ≤ dyad p j b) :
    ∃ (V : AddSubgroup F) (a : F),
      exp (-(10*M C*D*((2:ℝ)^j)^(-alpha C))) ≤ mass p V a ∧ log (Nat.card V) ≤ 10*M C*D := by
  rw [← eps_power hC]
  exact atom hg hC hm hp j b hb
end
end Bounty.Regular82.Ent
end SourceEntExponent
section SourceRScaleBasic
namespace Bounty.Regular82.Residue
open Real Ent
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rankRate (C B : ℝ) : ℝ := 10 * M C * (B + 1) / log 2 + 3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cut (m : ℕ) (σ η D : ℝ) : ℝ := σ * η / (4096 * (m : ℝ)^2 * (D+1))
variable {m j : ℕ} {σ η D C B L : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rankRate_ge (hC : 1 ≤ C) (hB : 0 ≤ B) : 3 ≤ rankRate C B := by
  have hM : 0 < M C := by linarith [M_ge hC]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  unfold rankRate
  exact le_add_of_nonneg_left (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rankRate_floor (hL : 4 ≤ L) (hm : log m ≤ L) :
    log m + 10 * M C * ((B+1)*L) ≤ (⌊rankRate C B * L⌋₊ : ℝ) * log 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (rankRate C B * L)).le h2.le
  have he : rankRate C B * L * log 2 = 10 * M C * ((B+1)*L) + 3*L*log 2 := by
    unfold rankRate
    field_simp
  rw [he] at h
  linarith only [h, hL, hm, log_two_lt_d9,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ L by linarith)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cut_pos (hm : 1 ≤ m) (hσ : 0 < σ) (hη : 0 < η) (hD : 0 ≤ D) :
    0 < cut m σ η D := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold cut
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_description_le (m j : ℕ) : Nat.log 2 (m ^ j) ≤ m * j := by
  have hh := Nat.log_mono_right (b := 2)
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)).le j)
  rwa [← pow_mul, Nat.log_pow (by decide : 1 < 2)] at hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sample_sizes (hm : 1 ≤ m) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1) (hD : 0 ≤ D) (hL : 4 ≤ L)
    (hj : (j : ℝ) ≤ D * L) :
    ∃ q r : ℕ, σ * L / 32 ≤ q * η ∧
      2 * Nat.log 2 (m ^ j) ≤ r ∧
      8 * ((j : ℝ) + q + 1) * L ≤ r * (σ * L / 32) ∧
      m * cut m σ η D ≤ 1/2 ∧ r * (m * cut m σ η D) ≤ L / 4 := by
  let t := (m : ℝ) * (D+1)
  let q := ⌈σ * L / 32 / η⌉₊
  let r := ⌈896 * t * L / (σ * η)⌉₊
  have hL₀ : 0 < L := by linarith
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := by linarith
  have ht : D + 1 ≤ t := le_mul_of_one_le_left (by positivity) hm'
  have ht' : 1 ≤ t := by linarith
  have ht₀ : 0 < t := by linarith
  have htL : L ≤ t * L := le_mul_of_one_le_left hL₀.le ht'
  have hση : σ * η ≤ 1 := (mul_le_of_le_one_left hη.le hσ').trans hη'
  have hση₀ := mul_pos hσ hη
  have hq : (q : ℝ) * η ≤ L := by
    have hb := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (show 0 ≤ σ * L / 32 / η by positivity)).le hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at hb
    dsimp [q]
    linarith only [hb, hη', hL, mul_le_of_le_one_left hL₀.le hσ']
  have hr : 896 * t * L ≤ (r : ℝ) * (σ * η) := (div_le_iff₀ hση₀).mp (Nat.le_ceil _)
  have hr' : (r : ℝ) * (σ * η) ≤ 896 * t * L + σ * η := by
    have hb := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (show 0 ≤ 896 * t * L / (σ * η) by positivity)).le hση₀.le
    rwa [add_mul, div_mul_cancel₀ _ hση₀.ne', one_mul] at hb
  have he : (m : ℝ) * cut m σ η D = σ * η / (4096 * t) := by
    unfold cut t
    field_simp
  refine ⟨q,r,(div_le_iff₀ hη).mp (Nat.le_ceil _),?_,?_,?_,?_⟩
  · apply (Nat.mul_le_mul_left 2 (log_description_le m j)).trans
    have h1 : (m : ℝ) * j ≤ t * L := by
      unfold t
      have h := mul_le_mul_of_nonneg_left hj hm₀.le
      linarith only [h, mul_nonneg hm₀.le hL₀.le]
    have h2 : 2 * ((m : ℝ) * j) ≤ r := by
      linarith only [h1, hr, mul_le_of_le_one_right (Nat.cast_nonneg r) hση, htL, hL]
    exact_mod_cast h2
  · have hjη : (j : ℝ) * η ≤ t * L :=
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hη').trans
        (hj.trans (mul_le_mul_of_nonneg_right (by linarith) hL₀.le))
    have hs : ((j : ℝ) + q + 1) * η ≤ 3 * t * L := by
      linarith only [hjη, hq, hη', hL, htL]
    apply le_of_mul_le_mul_right _ hη
    linarith only [mul_le_mul_of_nonneg_right hs hL₀.le,
      mul_le_mul_of_nonneg_right hr hL₀.le, mul_nonneg ht₀.le (sq_nonneg L)]
  · rw [he, div_le_iff₀ (by positivity)]
    linarith only [hση, ht']
  · rw [he, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hr', hση, htL, hL]
end
end Bounty.Regular82.Residue
end SourceRScaleBasic
section SourceRScaleDefs
namespace Bounty.Regular82.Residue
open Real Ent
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PrefixOK (C B σ : ℝ) (h : ℕ) : Prop :=
  ∃ d : ℕ, 2 ^ d ≤ h ∧ 10 * M C * (B+1) * (1-eps C)^d ≤ σ / 128
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lengthScale (D τ α : ℝ) : ℕ := ⌈D * τ ^ (-2 / α)⌉₊
variable {D τ α : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lengthScale_bounds (hD : 1 ≤ D) (hτ : 0 < τ)
    (hτ' : τ ≤ 1) (hα : 0 < α) :
    D ≤ (lengthScale D τ α : ℝ) ∧
    (lengthScale D τ α : ℝ) ≤ (D+1) * τ ^ (-2 / α) ∧
    (lengthScale D τ α : ℝ) ^ (-(α/2)) ≤ τ := by
  have hD₀ : 0 < D := by linarith
  have ht := one_le_rpow_of_pos_of_le_one_of_nonpos hτ hτ'
    (show -2 / α ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le)
  have hlow : D * τ ^ (-2 / α) ≤ (lengthScale D τ α : ℝ) := Nat.le_ceil _
  have hlow' := (le_mul_of_one_le_left (rpow_pos_of_pos hτ _).le hD).trans hlow
  refine ⟨(le_mul_of_one_le_right hD₀.le ht).trans hlow, ?_, ?_⟩
  · unfold lengthScale
    linarith only [ht, Nat.ceil_lt_add_one (show 0 ≤ D * τ ^ (-2/α) by positivity)]
  · apply (rpow_le_rpow_of_nonpos (rpow_pos_of_pos hτ _) hlow'
      (show -(α/2) ≤ 0 by linarith)).trans
    rw [← rpow_mul hτ.le, show -2 / α * -(α/2) = 1 by field_simp, rpow_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lengthScale_log (hD : 1 ≤ D) (hτ : 0 < τ)
    (hτ' : τ ≤ 1) (hα : 0 < α) :
    log (2 * (lengthScale D τ α : ℝ) + 1) ≤
      log (2 * (D+1) + 1) + (2 / α) * log (1 / τ) := by
  have hD₀ : 0 < D := by linarith
  have ht := one_le_rpow_of_pos_of_le_one_of_nonpos hτ hτ'
    (show -2 / α ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le)
  have hu := (lengthScale_bounds hD hτ hτ' hα).2.1
  calc
    _ ≤ log ((2 * (D+1) + 1) * τ ^ (-2 / α)) :=
      log_le_log (by positivity) (by linarith only [ht,hu])
    _ = _ := by
      rw [log_mul (by positivity) (by positivity), log_rpow hτ, one_div, log_inv]
      ring
end
end Bounty.Regular82.Residue
end SourceRScaleDefs
section SourceDirectScalePacket
namespace Bounty.Regular82.DirectScale
open Real Filter
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def packetB (A : ℝ) (d : ℕ) := (A + 4) * log (2 * (d:ℝ) + 1) + 11
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def priority (d : ℕ) : ℕ := ⌊Real.sqrt (2 * (d:ℝ))⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def radius (A : ℝ) (d : ℕ) : ℕ := ⌈2 * packetB A d + 8⌉₊
variable {A α β C : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_log {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (hα : 0 < α) :
    ∀ᶠ d : ℕ in atTop, a * log (2 * (d:ℝ) + 1) + b < c * (d:ℝ) ^ α := by
  have h := (isLittleO_log_rpow_atTop hα).bound (show 0 < c / (2*a) by positivity)
  have hb := (tendsto_rpow_atTop hα).eventually
    (eventually_gt_atTop (2 * (a * log 3 + b) / c))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    tendsto_natCast_atTop_atTop.eventually hb, eventually_ge_atTop (1:ℕ)] with d hx hd hd'
  have hp : 1 ≤ (d:ℝ) := by exact_mod_cast hd'
  have hp₀ : (0:ℝ) < d := by linarith
  have hl := log_le_log (show 0 < 2 * (d:ℝ) + 1 by positivity)
    (show 2 * (d:ℝ) + 1 ≤ 3*d by linarith)
  rw [Real.log_mul (by norm_num) hp₀.ne'] at hl
  change 2 * (a * log 3 + b) / c < (d:ℝ) ^ α at hd
  rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hp), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hp₀.le α), div_mul_eq_mul_div] at hx
  linarith only [mul_le_mul_of_nonneg_left hl ha.le, (div_lt_iff₀ hc).mp hd,
    (le_div_iff₀ (by positivity : (0:ℝ) < 2*a)).mp hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem priority_bounds {d : ℕ} (hd : 2 ≤ d) :
    0 < priority d ∧ priority d ≤ d ∧
    Real.sqrt (d:ℝ) ≤ 2 * priority d ∧ (priority d : ℝ) ≤ 2 * Real.sqrt d := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hs := Real.sq_sqrt (show 0 ≤ 2 * (d:ℝ) by positivity)
  have ht := Real.sq_sqrt (show 0 ≤ (d:ℝ) by positivity)
  have ha := Real.sqrt_nonneg (2 * (d:ℝ))
  have hb := Real.sqrt_nonneg (d:ℝ)
  have hf : (priority d : ℝ) ≤ Real.sqrt (2 * (d:ℝ)) := Nat.floor_le ha
  have hu : Real.sqrt (2 * (d:ℝ)) < (priority d : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : 2 ≤ Real.sqrt (2 * (d:ℝ)) := by nlinarith only [hd', hs, ha]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ) < priority d by linarith)
  · exact_mod_cast hf.trans (show Real.sqrt (2 * (d:ℝ)) ≤ d by nlinarith only [hs, hd', ha])
  · linarith only [hu, h2, Real.sqrt_le_sqrt (show (d:ℝ) ≤ 2*d by linarith)]
  · exact hf.trans (by nlinarith only [hs, ht, ha, hb, hd'])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_scale {c : ℝ} (hA : 0 < A) (hβ : 0 < β) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop,
    0 < priority d ∧ priority d ≤ d ∧
    (radius A d : ℝ) ≤ β / 100 * priority d ∧ (radius A d : ℝ) ≤ c * d ∧
    A * log (2*(d:ℝ)+1) + 2 < d / (32 * (priority d : ℝ)) := by
  have hr := packet_log (a := 2 * (A+4)) (b := 31) (c := β/200) (α := 1/2)
    (by positivity) (by positivity) (by norm_num)
  have hc' := packet_log (a := 2 * (A+4)) (b := 31) (c := c) (α := 1)
    (by positivity) hc (by norm_num)
  have hk := packet_log (a := A) (b := 2) (c := 1/64) (α := 1/2) hA (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ), hr, hc', hk] with d hd hr hc' hk
  obtain ⟨hp,hp',hl,hu⟩ := priority_bounds hd
  rw [← sqrt_eq_rpow] at hr hk
  rw [rpow_one] at hc'
  have hb : 0 ≤ packetB A d := by
    have := log_nonneg (show 1 ≤ 2 * (d:ℝ) + 1 by linarith [Nat.cast_nonneg (α:=ℝ) d])
    unfold packetB
    positivity
  have hrad := Nat.ceil_lt_add_one (show 0 ≤ 2 * packetB A d + 8 by positivity)
  unfold packetB at hrad
  refine ⟨hp, hp', ?_, ?_, ?_⟩
  · unfold radius packetB
    linarith only [hr, hrad, mul_le_mul_of_nonneg_left hl hβ.le]
  · unfold radius packetB
    linarith only [hc', hrad]
  · apply hk.trans_le
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hu (sqrt_nonneg (d:ℝ)),
      Real.sq_sqrt (Nat.cast_nonneg d)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residue_scale (hA : 0 < A) (hC : 0 < C) (hα : 0 < α) :
    ∀ᶠ d : ℕ in atTop, ∀ t : ℕ, d ≤ 2*t →
    C * (packetB A d + 1) * (t:ℝ) ^ (-α) < (d:ℝ) ^ (-(α/2)) / 128 := by
  have h := packet_log (a := C * (A+4)) (b := C*12)
    (c := 1 / (128 * (2:ℝ)^α)) (α := α/2) (by positivity) (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ), h] with d hd hr
  intro t ht
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ht' : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hpow := Real.rpow_le_rpow hd'.le (show (d:ℝ) ≤ 2*t by exact_mod_cast ht) hα.le
  rw [Real.mul_rpow (by norm_num) ht'.le] at hpow
  have h1 : C * (packetB A d + 1) * (128 * (2:ℝ)^α) < (d:ℝ) ^ (α/2) := by
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)] at hr
    unfold packetB
    linarith only [hr]
  rw [Real.rpow_neg ht'.le, Real.rpow_neg hd'.le, ← div_eq_mul_inv]
  have h2 := mul_lt_mul_of_pos_right h1 (by positivity : 0 < (d:ℝ) ^ (α/2))
  rw [← Real.rpow_add hd', add_halves] at h2
  have h3 := h2.trans_le hpow
  apply (div_lt_iff₀ (by positivity)).mpr
  field_simp
  exact lt_of_mul_lt_mul_left (a := (2:ℝ)^α) (by linarith only [h3]) (by positivity)
end
end Bounty.Regular82.DirectScale
end SourceDirectScalePacket
section SourceRScalePacket
namespace Bounty.Regular82.Residue
open Real Filter Ent DirectScale
noncomputable section
variable {C A D τ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packetB_nonneg (hA : 0 < A) (d : ℕ) : 0 ≤ packetB A d := by
  have h := log_nonneg (show 1 ≤ 2 * (d : ℝ) + 1 from le_add_of_nonneg_left (by positivity))
  unfold packetB
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_rank_bound (hC : 1 ≤ C) (hA : 0 < A) (hD : 1 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      rankRate C (packetB A (lengthScale D τ (alpha C))) ≤ K * (1 + log (1 / τ)) := by
  let P := 10 * M C / log 2
  let U := P * ((A + 4) * log (2 * (D+1) + 1) + 12) + 3
  let V := P * ((A + 4) * (2 / alpha C))
  have hα := alpha_pos hC
  have hM : 0 < M C := by linarith only [M_ge hC]
  have hP : 0 < P := div_pos (by positivity) (log_pos (by norm_num))
  have hlog := log_nonneg (show 1 ≤ 2 * (D+1) + 1 by linarith)
  have hU : 0 < U := by unfold U; positivity
  have hV : 0 < V := by unfold V; positivity
  refine ⟨U+V,by positivity,?_⟩
  intro τ hτ hτ'
  have ht := log_nonneg ((one_le_div hτ).mpr hτ')
  have hb := lengthScale_log hD hτ hτ' hα
  have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ P * (A+4) by positivity)
  have he (B : ℝ) : rankRate C B = P * (B+1) + 3 := by unfold rankRate P; ring
  rw [he]
  have hlin : P * (packetB A (lengthScale D τ (alpha C)) + 1) + 3 ≤
      U + V * log (1 / τ) := by
    unfold packetB U V
    linarith only [hh]
  exact hlin.trans (by linarith only [hV, mul_nonneg hU.le ht])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prefix_packet (hC : 1 ≤ C) (hA : 0 < A) :
    ∀ᶠ d : ℕ in atTop, ∀ h : ℕ, d ≤ h → ∀ τ : ℝ, (d:ℝ)^(-(alpha C/2)) ≤ τ →
      PrefixOK C (packetB A d) τ h := by
  have hM : 0 < M C := by linarith only [M_ge hC]
  have hbase := residue_scale hA (show 0 < 10*M C by positivity) (alpha_pos hC)
  filter_upwards [hbase, eventually_ge_atTop (1:ℕ)] with d hd hd₀
  intro h hh τ hτ
  have hh' : h ≠ 0 := by omega
  have hs : d ≤ 2 * 2 ^ Nat.log 2 h := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) h
    rw [pow_succ'] at ht
    exact hh.trans ht.le
  refine ⟨Nat.log 2 h, Nat.pow_log_le_self _ hh', ?_⟩
  rw [eps_power hC]
  have he := hd _ hs
  push_cast at he
  exact he.le.trans (div_le_div_of_nonneg_right hτ (by norm_num))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_parameters (hC : 1 ≤ C) (hA : 0 < A) :
    ∀ᶠ D : ℝ in atTop, ∃ K : ℝ, 0 < K ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      let d := lengthScale D τ (alpha C)
      D ≤ (d : ℝ) ∧ (d : ℝ) ≤ (D+1) * τ ^ (-2 / alpha C) ∧
      rankRate C (packetB A d) ≤ K * (1 + log (1 / τ)) ∧
      ∀ h : ℕ, d ≤ h → PrefixOK C (packetB A d) τ h := by
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.1 (prefix_packet hC hA)
  filter_upwards [eventually_ge_atTop (d₀:ℝ), eventually_ge_atTop (1:ℝ)] with D hd hD
  obtain ⟨K,hK,hK'⟩ := packet_rank_bound hC hA hD
  refine ⟨K,hK,?_⟩
  intro τ hτ hτ'
  obtain ⟨hl,hu,hp⟩ := lengthScale_bounds hD hτ hτ' (alpha_pos hC)
  refine ⟨hl,hu,hK' τ hτ hτ',?_⟩
  intro h hh
  exact hd₀ _ (by exact_mod_cast hd.trans hl) h hh τ hp
end
end Bounty.Regular82.Residue
end SourceRScalePacket
section SourceResidueKernel
namespace Bounty.Regular82.Residue
open Finset
open scoped Classical
variable {m j : ℕ} [NeZero m] {R C X : Type} [Fintype R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem double_card_of_lt {F : Type} [AddGroup F] [Finite F]
    {H K : AddSubgroup F} (h : H < K) : 2 * Nat.card H ≤ Nat.card K := by
  have hlt := AddSubgroup.card_lt_of_lt h
  obtain ⟨a, ha⟩ := AddSubgroup.card_dvd_of_le h.le
  rw [ha] at hlt ⊢
  have : 2 ≤ a := by
    by_contra! h'
    have : a ≤ 1 := by omega
    exact hlt.not_ge (mul_le_of_le_one_right (Nat.zero_le _) this)
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ this
section Kernel
variable [AddCommGroup C] [Fintype C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rowKernel (M : C →+ (R → ZMod m)) (I : Finset R) : AddSubgroup C where
  carrier := {c | ∀ i ∈ I, M c i = 0}
  zero_mem' := by simp
/-
-/add_mem' := by
    intro a b ha hb i hi
    simp [map_add, ha i hi, hb i hi]
  neg_mem' := by
    intro a ha i hi
    simp [ha i hi]
omit [NeZero m] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row_compression (M : C →+ (R → ZMod m)) :
    ∃ I : Finset R, 2 ^ I.card ≤ Fintype.card C ∧
      ∀ a b : C, (∀ i ∈ I, M a i = M b i) → M a = M b := by
  let K := rowKernel M
  let good := univ.filter fun I : Finset R =>
    2 ^ I.card * Nat.card (K I) ≤ Nat.card C
  have hg : (∅ : Finset R) ∈ good := by
    have hc := Nat.card_le_card_of_injective (Subtype.val : K ∅ → C) Subtype.val_injective
    simpa [good] using hc
  obtain ⟨I, hI, hmin⟩ := good.exists_min_image (fun I => Nat.card (K I)) ⟨_,hg⟩
  have hi := (mem_filter.mp hI).2
  have hk : 0 < Nat.card (K I) := Nat.card_pos
  refine ⟨I, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card]
    exact (Nat.le_mul_of_pos_right _ hk).trans hi
  intro a b he
  have hab : a - b ∈ K I := by
    intro i hi'
    simp [he i hi']
  ext i
  by_contra hne
  have hnot : a - b ∉ K (insert i I) := by
    intro hab'
    have he' := hab' i (mem_insert_self _ _)
    simp [sub_eq_zero, hne] at he'
  have hlt : K (insert i I) < K I :=
    lt_of_le_not_ge (fun _ h x hx => h x (mem_insert_of_mem hx)) (fun h => hnot (h hab))
  have hj : insert i I ∈ good := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [card_insert_of_notMem (fun h => hne (he i h)), pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left _ (double_card_of_lt hlt)).trans hi
  exact (AddSubgroup.card_lt_of_lt hlt).not_ge (hmin _ hj)
end Kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def comb (g : Fin j → R → ZMod m) : (Fin j → ZMod m) →+ (R → ZMod m) where
  toFun c := ∑ i, c i • g i
  map_zero' := by simp
  map_add' := by intro a b; simp [add_smul, sum_add_distrib]
omit [NeZero m] [Fintype R] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comb_apply (g : Fin j → R → ZMod m) (c : Fin j → ZMod m) (i : R) :
    comb g c i = ∑ k, c k * g k i := by
  change (∑ k, c k • g k) i = _
  rw [Finset.sum_apply]
  rfl
omit [NeZero m] [Fintype R] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comb_cons (g : Fin j → R → ZMod m) (x : R → ZMod m)
    (a : ZMod m) (v : Fin j → ZMod m) :
    comb (Fin.cons x g) (Fin.cons a v) = a • x + comb g v := by
  simp [comb, Fin.sum_univ_succ]
omit [NeZero m] [Fintype R] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comb_grows (g : Fin j → R → ZMod m) (x : R → ZMod m) :
    (comb g).range ≤ (comb (Fin.cons x g)).range ∧
      x ∈ (comb (Fin.cons x g)).range := by
  constructor
  · rintro _ ⟨a,rfl⟩
    exact ⟨Fin.cons 0 a, by simp [comb_cons]⟩
  · exact ⟨Fin.cons 1 0, by simp [comb_cons]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem generators_aux [Nonempty X] (f : X → R → ZMod m) (j : ℕ) :
    ∃ g : Fin j → X, (∀ x, f x ∈ (comb (f ∘ g)).range) ∨
      2 ^ j ≤ Nat.card (comb (f ∘ g)).range := by
  induction j with
  | zero =>
    refine ⟨Fin.elim0, Or.inr ?_⟩
    rw [pow_zero]
    exact Nat.card_pos
  | succ j ih =>
    obtain ⟨g,hg⟩ := ih
    have consEq (x : X) : f ∘ Fin.cons x g = Fin.cons (f x) (f ∘ g) := by
      ext i
      cases i using Fin.cases <;> simp
    by_cases h : ∀ x, f x ∈ (comb (f ∘ g)).range
    · obtain ⟨x⟩ := ‹Nonempty X›
      refine ⟨Fin.cons x g, Or.inl ?_⟩
      rw [consEq]
      exact fun y => (comb_grows _ _).1 (h y)
    · obtain ⟨x,hx⟩ := not_forall.mp h
      refine ⟨Fin.cons x g, Or.inr ?_⟩
      rw [consEq, pow_succ', Nat.mul_comm 2]
      obtain ⟨hle, hmem⟩ := comb_grows (f ∘ g) (f x)
      have hlt := lt_of_le_not_ge hle (fun hh => hx (hh hmem))
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left _ (hg.resolve_left h)).trans (double_card_of_lt hlt)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coset_card (g : Fin j → R → ZMod m) (H : AddSubgroup (R → ZMod m))
    (a : R → ZMod m) (hg : ∀ i, g i - a ∈ H) :
    Nat.card (comb g).range ≤ m * Nat.card H := by
  let p : ZMod m × H → R → ZMod m := fun z => z.1 • a + z.2.val
  have hsub : ((comb g).range : Set (R → ZMod m)) ⊆ p '' Set.univ := by
    rintro _ ⟨c,rfl⟩
    have hmem : ∑ i, c i • (g i - a) ∈ H := by
      apply H.sum_mem
      intro i _
      simpa only [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.natCast_zmod_val] using
        H.nsmul_mem (hg i) (c i).val
    refine ⟨(∑ i, c i, ⟨_, hmem⟩), Set.mem_univ _, ?_⟩
    change (∑ i, c i) • a + ∑ i, c i • (g i - a) = ∑ i, c i • g i
    simp [sum_smul, smul_sub, sum_sub_distrib]
  have hh := (Set.ncard_le_ncard hsub).trans Set.ncard_image_le
  rw [Set.ncard_univ, Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod m), ZMod.card] at hh
  exact hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coset_generators [Nonempty X] (f : X → R → ZMod m)
    (H : AddSubgroup (R → ZMod m)) (a : R → ZMod m)
    (hf : ∀ x, f x - a ∈ H) (hj : m * Nat.card H ≤ 2 ^ j) :
    ∃ g : Fin j → X, ∀ x, f x ∈ (comb (f ∘ g)).range := by
  obtain ⟨g, hg⟩ := generators_aux f j
  refine ⟨g, ?_⟩
  intro x
  by_contra hx
  obtain ⟨hle, hmem⟩ := comb_grows (f ∘ g) (f x)
  have hlt := lt_of_le_not_ge hle (fun hh => hx (hh hmem))
  have hcard := coset_card (Fin.cons (f x) (f ∘ g)) H a (by
    intro i
    cases i using Fin.cases with
    | zero => simpa using hf x
    | succ i => simpa using hf (g i))
  have hlarge := hg.resolve_left (fun h => hx (h x))
  exact (AddSubgroup.card_lt_of_lt hlt).not_ge (hcard.trans (hj.trans hlarge))
end Bounty.Regular82.Residue
end SourceResidueKernel
section SourceResidueDecode
namespace Bounty.Regular82.Residue
open Finset
open scoped Classical
noncomputable section
variable {m j : ℕ} [NeZero m] {R X Y : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fit (A : Y → X → ZMod m) (u : X → Fin j → ZMod m)
    (v : Y → Fin j → ZMod m) (y : Y) (x : X) : Prop :=
  A y x = ∑ k, u x k * v y k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def solveRows (A : Y → X → ZMod m) (g : Fin j → X) (s : R → Y)
    (x : X) : Fin j → ZMod m :=
  if h : ∃ c : Fin j → ZMod m, ∀ i, A (s i) x = ∑ k, c k * A (s i) (g k)
    then h.choose else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def decode (A : Y → X → ZMod m) (g : Fin j → X) (I : Finset R)
    (s : R → Y) : X → Fin j → ZMod m :=
  solveRows A g (fun i : I => s i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem decode_congr (A : Y → X → ZMod m) (g : Fin j → X) (I : Finset R)
    {s t : R → Y} (h : ∀ i ∈ I, s i = t i) :
    decode A g I s = decode A g I t := by
  have he : (fun i : I => s i) = (fun i : I => t i) := funext fun i => h _ i.property
  unfold decode
  rw [he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def column (A : Y → X → ZMod m) (s : R → Y) (x : X) : R → ZMod m :=
  fun i => A (s i) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reconstruction [Fintype R] (A : Y → X → ZMod m) (g : Fin j → X) (s : R → Y) :
    ∃ I : Finset R, 2 ^ I.card ≤ m ^ j ∧
      ∀ x, column A s x ∈ (comb (column A s ∘ g)).range →
        ∀ i, fit A (decode A g I s) (fun y k => A y (g k)) (s i) x := by
  let M := comb (column A s ∘ g)
  obtain ⟨I,hI,he⟩ := row_compression M
  refine ⟨I, by simpa [Fintype.card_fun, ZMod.card] using hI, ?_⟩
  rintro x ⟨c,hc⟩
  have hc' : ∀ i, A (s i) x = ∑ k, c k * A (s i) (g k) := by
    intro i
    exact (congrFun hc i).symm.trans (comb_apply _ _ _)
  have hs : ∃ d : Fin j → ZMod m, ∀ i : I, A (s i) x = ∑ k, d k * A (s i) (g k) :=
    ⟨c, fun i => hc' i⟩
  have hd : ∀ i : I, A (s i) x = ∑ k, decode A g I s x k * A (s i) (g k) := by
    unfold decode solveRows
    rw [dite_eq_left hs]
    exact hs.choose_spec
  have hfull : M c = M (decode A g I s x) := by
    apply he
    intro i hi
    exact (congrFun hc i).trans ((hd ⟨i,hi⟩).trans (comb_apply (column A s ∘ g) (decode A g I s x) i).symm)
  intro i
  exact (congrFun hc i).symm.trans ((congrFun hfull i).trans (comb_apply _ _ _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def recovered [Fintype X] (A : Y → X → ZMod m) (g : Fin j → X)
    (I : Finset R) (s : R → Y) : Finset X :=
  univ.filter fun x => ∀ i, fit A (decode A g I s) (fun y k => A y (g k)) (s i) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sample_description [Fintype X] [Fintype R] (A : Y → X → ZMod m)
    (s : R → Y) (H : AddSubgroup (R → ZMod m)) (a : R → ZMod m)
    (hj : m * Nat.card H ≤ 2 ^ j) (S : ℝ) (hS : 0 < S)
    (h : S ≤ ((univ.filter fun x => column A s x - a ∈ H).card : ℝ)) :
    ∃ (g : Fin j → X) (I : Finset R), 2 ^ I.card ≤ m ^ j ∧
      S ≤ ((recovered A g I s).card : ℝ) := by
  let P := univ.filter fun x => column A s x - a ∈ H
  have hP : P.Nonempty := card_pos.mp (by exact_mod_cast (hS.trans_le h))
  have : Nonempty P := hP.to_subtype
  obtain ⟨g,hg⟩ := coset_generators (fun x : P => column A s x) H a
    (fun x => (mem_filter.mp x.property).2) hj
  obtain ⟨I,hI,hi⟩ := reconstruction A (fun k => g k) s
  refine ⟨fun k => g k, I, hI, h.trans ?_⟩
  have hh : P ⊆ recovered A (fun k => g k) I s := by
    intro x hx
    simp only [recovered, mem_filter, mem_univ, true_and]
    exact hi x (hg ⟨x,hx⟩)
  exact_mod_cast card_le_card hh
end
end Bounty.Regular82.Residue
end SourceResidueDecode
section SourceResidueValidate
namespace Bounty.Regular82.Residue
open Finset
open scoped Classical
noncomputable section
variable {m j q : ℕ} [NeZero m] {R X W : Type}
variable [Fintype W] {S η p : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def NoRect (A : W → X → ZMod m) (j : ℕ) (S η p : ℝ) : Prop :=
  ∀ (u : X → Fin j → ZMod m) (v : W → Fin j → ZMod m)
    (C : Finset X) (B : Finset W), S ≤ C.card → p * Fintype.card W < B.card →
    (∑ y ∈ B, ((C.filter (fit A u v y)).card : ℝ)) <
      B.card * ((1 - η) * C.card)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def potential (S : ℝ) (q : ℕ) (C : Finset X) : ℝ :=
  if S ≤ (C.card : ℝ) then (C.card : ℝ) ^ q else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem potential_nonneg (C : Finset X) : 0 ≤ potential S q C := by
  unfold potential
  split <;> positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem potential_le (C : Finset X) : potential S q C ≤ (C.card : ℝ) ^ q := by
  unfold potential
  split <;> first | exact le_rfl | positivity
omit [NeZero m] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem few_good_rows {A : W → X → ZMod m}
    (hno : NoRect A j S η p) (u : X → Fin j → ZMod m) (v : W → Fin j → ZMod m)
    (C : Finset X) (hC : S ≤ C.card) :
    ((univ.filter fun y => (1 - η) * C.card ≤ ((C.filter (fit A u v y)).card : ℝ)).card : ℝ)
      ≤ p * Fintype.card W := by
  let B := univ.filter fun y => (1 - η) * C.card ≤ ((C.filter (fit A u v y)).card : ℝ)
  by_contra! h
  apply (hno u v C B hC h).not_ge
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ hy => (mem_filter.mp hy).2
omit [NeZero m] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem potential_step {A : W → X → ZMod m}
    (hno : NoRect A j S η p) (hη : η ≤ 1)
    (u : X → Fin j → ZMod m) (v : W → Fin j → ZMod m) (C : Finset X) :
    ∑ y, potential S q (C.filter (fit A u v y)) ≤
      Fintype.card W * ((p + (1 - η) ^ q) * potential S q C) := by
  let N : W → ℝ := fun y => (C.filter (fit A u v y)).card
  have hn (y : W) : N y ≤ C.card := by
    dsimp [N]
    exact_mod_cast card_filter_le C (fit A u v y)
  by_cases hC : S ≤ C.card
  · have he : 0 ≤ 1 - η := sub_nonneg.mpr hη
    have hstep (y : W) : potential S q (C.filter (fit A u v y)) ≤
        (if (1 - η) * C.card ≤ N y then (C.card : ℝ) ^ q else 0) +
          ((1 - η) * C.card) ^ q := by
      apply (potential_le _).trans
      change N y ^ q ≤ _
      have h0 : 0 ≤ N y := Nat.cast_nonneg _
      split
      · exact (pow_le_pow_left₀ h0 (hn y) q).trans (le_add_of_nonneg_right (by positivity))
      · next h =>
        rw [zero_add]
        exact pow_le_pow_left₀ h0 (le_of_not_ge h) q
    apply (sum_le_sum (s := univ) fun y _ => hstep y).trans
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      card_univ, potential, ite_eq_left hC]
    apply (add_le_add_left (mul_le_mul_of_nonneg_right (few_good_rows hno u v C hC)
      (show 0 ≤ (C.card : ℝ) ^ q by positivity)) _).trans
    rw [mul_pow]
    exact le_of_eq (by ring)
  · rw [potential, ite_eq_right hC, mul_zero, mul_zero]
    have hz (y : W) : potential S q (C.filter (fit A u v y)) = 0 := by
      rw [potential, ite_eq_right (fun h => hC (h.trans (hn y)))]
    simp [hz]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem resample_sum [Fintype R] [DecidableEq R] (i : R) (f : (R → W) → ℝ) :
    ∑ s, ∑ y, f (Function.update s i y) = Fintype.card W * ∑ s, f s := by
  let swap : (R → W) × W → (R → W) × W := fun z => (Function.update z.1 i z.2, z.1 i)
  have hs : Function.Involutive swap := by
    rintro ⟨s,y⟩
    simp [swap, Function.update_idem]
  have he := Fintype.sum_equiv hs.toPerm
    (fun z => f (Function.update z.1 i z.2)) (fun z => f z.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simpa only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] using he
variable [Fintype X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def survivors (A : W → X → ZMod m) (g : Fin j → X)
    (I T : Finset R) (s : R → W) : Finset X :=
  univ.filter fun x => ∀ i ∈ T, fit A (decode A g I s) (fun y k => A y (g k)) (s i) x
omit [Fintype W] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem survivors_insert [DecidableEq R] (A : W → X → ZMod m) (g : Fin j → X)
    (I T : Finset R) (s : R → W) (y : W) (i : R) (hi : i ∉ I) (ht : i ∉ T) :
    survivors A g I (insert i T) (Function.update s i y) =
      (survivors A g I T s).filter (fit A (decode A g I s) (fun w k => A w (g k)) y) := by
  have he : decode A g I (Function.update s i y) = decode A g I s :=
    decode_congr _ _ _ (fun k hk => Function.update_of_ne (by rintro rfl; contradiction) _ _)
  ext x
  simp only [survivors, mem_filter, mem_univ, true_and, he, forall_mem_insert,
    Function.update_self, and_comm]
  have h (k : R) (hk : k ∈ T) : Function.update s i y k = s k :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  simp_all only
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem validation_moment [Fintype R] [DecidableEq R] [Nonempty W] {A : W → X → ZMod m}
    (hno : NoRect A j S η p) (hη : η ≤ 1) (hp : 0 ≤ p)
    (g : Fin j → X) (I T : Finset R) (hIT : Disjoint I T) :
    ∑ s : R → W, potential S q (survivors A g I T s) ≤
      (p + (1 - η) ^ q) ^ T.card *
        (Fintype.card (R → W) * (Fintype.card X : ℝ) ^ q) := by
  have he : 0 ≤ 1 - η := sub_nonneg.mpr hη
  induction T using Finset.induction_on with
  | empty =>
    simp only [card_empty, pow_zero, one_mul]
    rw [← card_univ (α := R → W), ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro s _
    exact (potential_le _).trans (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast card_le_univ _) _)
  | @insert i T ht ih =>
    obtain ⟨hi,hdis⟩ := disjoint_insert_right.mp hIT
    have hpos : 0 < (Fintype.card W : ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hpos
    rw [← resample_sum i, card_insert_of_notMem ht, pow_succ', mul_assoc]
    have hu (s : R → W) :
        ∑ y, potential S q (survivors A g I (insert i T) (Function.update s i y)) ≤
        Fintype.card W * ((p + (1 - η) ^ q) * potential S q (survivors A g I T s)) := by
      simp_rw [survivors_insert A g I T s _ i hi ht]
      exact potential_step hno hη _ _ _
    apply (sum_le_sum (s := univ) fun s _ => hu s).trans
    rw [← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ih hdis) (by positivity)) hpos.le
end
end Bounty.Regular82.Residue
end SourceResidueValidate
section SourceResidueUnion
namespace Bounty.Regular82.Residue
open Finset
open scoped Classical
noncomputable section
variable {m j q r : ℕ} [NeZero m] {X W : Type} [Fintype X] [Fintype W]
variable {S η p : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_witness {Z Ω : Type} [Fintype Ω] (E : Finset Ω) (D : Finset Z)
    (F : Z → Ω → ℝ) (h0 : ∀ z s, 0 ≤ F z s) (c : ℝ)
    (hw : ∀ s ∈ E, ∃ z ∈ D, c ≤ F z s) :
    E.card * c ≤ ∑ z ∈ D, ∑ s, F z s := by
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ E)
    (fun s _ _ => sum_nonneg (fun z _ => h0 z s)))
  apply sum_le_sum
  intro s hs
  obtain ⟨z,hz,he⟩ := hw s hs
  exact he.trans (single_le_sum (f := fun z => F z s) (fun z _ => h0 z s) hz)
omit [Fintype W] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem power_survivors (A : W → X → ZMod m) (g : Fin j → X)
    (I : Finset (Fin r)) (s : Fin r → W) (hS : 0 ≤ S)
    (h : S ≤ ((recovered A g I s).card : ℝ)) :
    S ^ q ≤ potential S q (survivors A g I Iᶜ s) := by
  have hsub : recovered A g I s ⊆ survivors A g I Iᶜ s := by
    intro x hx
    simp only [recovered, survivors, mem_filter, mem_univ, true_and] at hx ⊢
    exact fun i _ => hx i
  have hh : S ≤ ((survivors A g I Iᶜ s).card : ℝ) :=
    h.trans (by exact_mod_cast card_le_card hsub)
  rw [potential, ite_eq_left hh]
  exact pow_le_pow_left₀ hS hh q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem validation_union [Nonempty W] {A : W → X → ZMod m}
    (hno : NoRect A j S η p) (hη : η ≤ 1) (hp : 0 ≤ p)
    (hq : p + (1 - η) ^ q ≤ 1) (hS : 0 ≤ S)
    (E : Finset (Fin r → W))
    (hE : ∀ s ∈ E, ∃ (g : Fin j → X) (I : Finset (Fin r)),
      2 ^ I.card ≤ m ^ j ∧ S ≤ ((recovered A g I s).card : ℝ)) :
    E.card * S ^ q ≤
      ((Fintype.card X : ℝ) ^ j * 2 ^ r) *
      ((p + (1 - η) ^ q) ^ (r - Nat.log 2 (m ^ j)) *
        ((Fintype.card W : ℝ) ^ r * (Fintype.card X : ℝ) ^ q)) := by
  let Z := (Fin j → X) × Finset (Fin r)
  let D := univ.filter fun z : Z => 2 ^ z.2.card ≤ m ^ j
  let F : Z → (Fin r → W) → ℝ :=
    fun z s => potential S q (survivors A z.1 z.2 z.2ᶜ s)
  have h0 : ∀ z s, 0 ≤ F z s := fun _ _ => potential_nonneg _
  have he : 0 ≤ 1 - η := sub_nonneg.mpr hη
  have h1 : E.card * S ^ q ≤ ∑ z ∈ D, ∑ s, F z s := by
    apply weighted_witness E D F h0
    intro s hs
    obtain ⟨g,I,hI,hg⟩ := hE s hs
    refine ⟨(g,I),mem_filter.mpr ⟨mem_univ _,hI⟩, ?_⟩
    exact power_survivors (q := q) A g I s hS hg
  let L := (p + (1 - η) ^ q) ^ (r - Nat.log 2 (m ^ j)) *
    ((Fintype.card W : ℝ) ^ r * (Fintype.card X : ℝ) ^ q)
  have h2 (z : Z) (hz : z ∈ D) : ∑ s, F z s ≤ L := by
    have hn := Nat.le_log_of_pow_le (by decide : 1 < 2) (mem_filter.mp hz).2
    have hs := validation_moment (q := q) hno hη hp z.1 z.2 z.2ᶜ disjoint_compl_right
    rw [card_compl, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) hq (Nat.sub_le_sub_left hn r)) (by positivity))
  apply (h1.trans (sum_le_sum h2)).trans
  rw [sum_const, nsmul_eq_mul]
  have hcard : D.card ≤ (Fintype.card X) ^ j * 2 ^ r := by
    have hd : D.card ≤ Fintype.card ((Fin j → X) × Finset (Fin r)) := card_le_univ D
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_finset,
      Fintype.card_fin] using hd
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (show 0 ≤ L by
    dsimp [L]; positivity)
end
end Bounty.Regular82.Residue
end SourceResidueUnion
section SourceResidueSample
namespace Bounty.Regular82.Residue
open Finset
open scoped Classical
noncomputable section
variable {W T : Type} [Fintype W]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem switch_count (D : Finset T) (f : W → T → Prop)
    [∀ w, DecidablePred (f w)] [∀ t, DecidablePred (fun w => f w t)] :
    ∑ w, ((D.filter (f w)).card : ℝ) =
      ∑ t ∈ D, ((univ.filter fun w => f w t).card : ℝ) := by
  simp only [card_filter, Nat.cast_sum]
  rw [sum_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_lists (P : W → Prop) (r : ℕ) :
    (univ.filter fun s : Fin r → W => ∀ i, P (s i)).card =
      (univ.filter P).card ^ r := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  have e : {s : Fin r → W // ∀ i, P (s i)} ≃ (Fin r → {w // P w}) :=
    Equiv.subtypePiEquivPi
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem jensen_sum_pow (D : Finset T) (hd : D.Nonempty)
    (a : T → ℝ) (ha : ∀ t ∈ D, 0 ≤ a t)
    (c : ℝ) (hc : 0 ≤ c) (h : c * D.card ≤ ∑ t ∈ D, a t) (r : ℕ) :
    c ^ r * D.card ≤ ∑ t ∈ D, a t ^ r := by
  have hp : 0 < (D.card : ℝ) := by exact_mod_cast card_pos.mpr hd
  have hw : ∑ _ ∈ D, (D.card : ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']
  have hj := (convexOn_pow r).map_sum_le (p := a)
    (fun t _ => (inv_pos.mpr hp).le) hw ha
  simp only [smul_eq_mul, ← mul_sum] at hj
  rw [mul_comm _ (D.card : ℝ)] at h ⊢
  exact (le_inv_mul_iff₀ hp).mp ((pow_le_pow_left₀ hc ((le_inv_mul_iff₀ hp).mpr h) r).trans hj)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def simultaneous (f : W → T → Prop) (D : Finset T) {r : ℕ} (s : Fin r → W) :=
  D.filter fun t => ∀ i, f (s i) t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_simultaneous (D : Finset T) (hd : D.Nonempty)
    (f : W → T → Prop) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ w, c * D.card ≤ ((D.filter (f w)).card : ℝ)) (r : ℕ) :
    (Fintype.card W : ℝ) ^ r * c ^ r * D.card ≤
      ∑ s : Fin r → W, ((simultaneous f D s).card : ℝ) := by
  let a : T → ℝ := fun t => (univ.filter fun w => f w t).card
  have hs : (Fintype.card W : ℝ) * c * D.card ≤ ∑ t ∈ D, a t := by
    have hh := sum_le_sum (s := univ) (fun w _ => hf w)
    rw [sum_const, nsmul_eq_mul, card_univ, switch_count, ← mul_assoc] at hh
    exact hh
  rw [← mul_pow]
  apply (jensen_sum_pow D hd a (fun _ _ => Nat.cast_nonneg _) _ (by positivity) hs r).trans
  have he := switch_count D (fun (s : Fin r → W) t => ∀ i, f (s i) t)
  unfold simultaneous
  rw [he]
  apply sum_le_sum
  intro t _
  rw [count_lists (fun w => f w t), Nat.cast_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem many_samples (D : Finset T) (hd : D.Nonempty)
    (f : W → T → Prop) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ w, c * D.card ≤ ((D.filter (f w)).card : ℝ)) (r : ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (Fintype.card W : ℝ) ^ r * (c ^ r - δ) ≤
      ((univ.filter fun s : Fin r → W =>
        δ * D.card ≤ ((simultaneous f D s).card : ℝ)).card : ℝ) := by
  have hdp : 0 < (D.card : ℝ) := by exact_mod_cast card_pos.mpr hd
  have hh (s : Fin r → W) : ((simultaneous f D s).card : ℝ) ≤
      (if δ * D.card ≤ ((simultaneous f D s).card : ℝ) then (D.card : ℝ) else 0) +
        δ * D.card := by
    split
    · exact le_add_of_le_of_nonneg (by exact_mod_cast card_filter_le D _) (by positivity)
    · next h =>
      rw [zero_add]
      exact le_of_not_ge h
  have hs := (sum_simultaneous D hd f c hc hf r).trans (sum_le_sum (s := univ) fun s _ => hh s)
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hs
  apply le_of_mul_le_mul_right _ hdp
  linarith
variable {X F : Type} [Fintype X] [Nonempty X] [AddCommGroup F] [Fintype F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def atomCount (f : X → F) (h : ℕ) (b : F) : ℕ :=
  (univ.filter fun t : Fin h → X => ∑ i, f (t i) = b).card
omit [Nonempty X] [Fintype F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atom_split (f : X → F) (d k : ℕ) (b : F) :
    atomCount f (d + k) b = ∑ t : Fin k → X, atomCount f d (b - ∑ i, f (t i)) := by
  unfold atomCount
  simp only [card_filter]
  rw [← Equiv.sum_comp (Fin.appendEquiv d k), Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro s _
  change (if ∑ i, f (Fin.append s t i) = b then 1 else 0) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, eq_sub_iff_add_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atom_prefix (f : X → F) {h d : ℕ} (hhd : d ≤ h) (b : F) (a : ℝ)
    (h : a * (Fintype.card X : ℝ) ^ h ≤ atomCount f h b) :
    ∃ b' : F, a * (Fintype.card X : ℝ) ^ d ≤ atomCount f d b' := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hhd
  rw [atom_split, Nat.cast_sum, pow_add] at h
  by_contra! hb
  have hs := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin k → X))) univ_nonempty
    (fun t _ => hb (b - ∑ i, f (t i)))
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow] at hs
  exact hs.not_ge (by convert h using 1; ring)
end
end Bounty.Regular82.Residue
end SourceResidueSample
section SourceResidueTest
namespace Bounty.Regular82.Residue
open Finset
open scoped Classical
noncomputable section
variable {m j q h d r : ℕ} [NeZero m] {X W Y : Type}
variable [Fintype X] [Fintype W] [Fintype Y]
variable {S η p θ δ α : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def AtomInput (X : Type) [Fintype X] (m r d j : ℕ) [NeZero m] (α S : ℝ) : Prop :=
  ∀ (f : X → Fin r → ZMod m) (b : Fin r → ZMod m),
    α * (Fintype.card X : ℝ) ^ (2 ^ d : ℕ) ≤ atomCount f (2 ^ d) b →
    ∃ (H : AddSubgroup (Fin r → ZMod m)) (a : Fin r → ZMod m),
      m * Nat.card H ≤ 2 ^ j ∧ S ≤ ((univ.filter fun x => f x - a ∈ H).card : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem modal_description [Nonempty X] (A : W → X → ZMod m)
    (D : Finset (Fin h → X)) (s : Fin r → W) (b : W → ZMod m)
    (hatom : AtomInput X m r d j α S) (hd : 2 ^ d ≤ h) (hS : 0 < S)
    (hD : α * (Fintype.card X : ℝ) ^ h ≤ δ * D.card)
    (hs : δ * D.card ≤
      ((simultaneous (fun w t => ∑ i, A w (t i) = b w) D s).card : ℝ)) :
    ∃ (g : Fin j → X) (I : Finset (Fin r)), 2 ^ I.card ≤ m ^ j ∧
      S ≤ ((recovered A g I s).card : ℝ) := by
  have hsub : simultaneous (fun w t => ∑ i, A w (t i) = b w) D s ⊆
      univ.filter fun t : Fin h → X => ∑ i, column A s (t i) = b ∘ s := by
    intro t ht
    simp only [simultaneous, mem_filter] at ht
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    funext k
    rw [Finset.sum_apply]
    exact ht.2 k
  have hcnt : α * (Fintype.card X : ℝ) ^ h ≤ atomCount (column A s) h (b ∘ s) :=
    (hD.trans hs).trans (by
      unfold atomCount
      rw [filter_congr_decidable univ
        (fun t : Fin h → X => ∑ i, column A s (t i) = b ∘ s) _]
      exact_mod_cast card_le_card hsub)
  obtain ⟨c,hc⟩ := atom_prefix (column A s) hd (b ∘ s) α hcnt
  obtain ⟨H,a,hH,ha⟩ := hatom _ c hc
  exact sample_description A s H a hH S hS ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem validation_bound [Nonempty X] [Nonempty W] (A : W → X → ZMod m)
    (D : Finset (Fin h → X)) (hD₀ : D.Nonempty)
    (hbad : ∀ w, ¬TwoPopular A D θ w)
    (hno : NoRect A j S η p) (hatom : AtomInput X m r d j α S) (hd : 2 ^ d ≤ h)
    (hS : 0 < S) (hη : η ≤ 1) (hp : 0 ≤ p) (hq : p + (1 - η) ^ q ≤ 1)
    (hθ : 0 ≤ θ) (hθm : m * θ ≤ 1) (hδ : 0 ≤ δ)
    (hD : α * (Fintype.card X : ℝ) ^ h ≤ δ * D.card) :
    ((1 - m * θ) ^ r - δ) * S ^ q ≤
      ((Fintype.card X : ℝ) ^ j * 2 ^ r) *
        ((p + (1 - η) ^ q) ^ (r - Nat.log 2 (m ^ j)) * (Fintype.card X : ℝ) ^ q) := by
  choose b hb using fun w => modal_of_failure A D θ w hθ (hbad w)
  let f : W → (Fin h → X) → Prop := fun w t => ∑ i, A w (t i) = b w
  have hf (w : W) : (1 - m * θ) * D.card ≤ ((@Finset.filter _ (f w) (fun t => Classical.propDecidable (f w t)) D).card : ℝ) := by
    rw [filter_congr_decidable D (fun t => ∑ i, A w (t i) = b w) _]
    exact hb w
  let E := univ.filter fun s : Fin r → W => δ * D.card ≤ ((simultaneous f D s).card : ℝ)
  have hl : (Fintype.card W : ℝ) ^ r * ((1 - m * θ) ^ r - δ) ≤ E.card :=
    many_samples D hD₀ f _ (sub_nonneg.mpr hθm) hf r δ hδ
  have hu := validation_union hno hη hp hq hS.le E (fun s hs =>
    modal_description A D s b hatom hd hS hD (mem_filter.mp hs).2)
  have hh := (mul_le_mul_of_nonneg_right hl (show 0 ≤ S ^ q by positivity)).trans hu
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card W : ℝ) ^ r by positivity)
  convert hh using 1 <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def RectangleFree (A : Y → X → ZMod m) (j : ℕ) (S η T : ℝ) : Prop :=
  ∀ (u : X → Fin j → ZMod m) (v : Y → Fin j → ZMod m)
    (C : Finset X) (B : Finset Y), S ≤ C.card → T < B.card →
    (∑ y ∈ B, ((C.filter (fit A u v y)).card : ℝ)) <
      B.card * ((1 - η) * C.card)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem noRect_restrict (A : Y → X → ZMod m) (W : Finset Y) {T : ℝ}
    (hno : RectangleFree A j S η T) (hp : T ≤ p * W.card) :
    NoRect (fun w : W => A w.val) j S η p := by
  intro u v C B hC hB
  let v' : Y → Fin j → ZMod m := fun y => if h : y ∈ W then v ⟨y,h⟩ else 0
  let e : W ↪ Y := ⟨Subtype.val, Subtype.val_injective⟩
  have hT : T < ((B.map e).card : ℝ) := by
    rw [card_map]
    apply hp.trans_lt
    simpa only [Fintype.card_coe] using hB
  have hh := hno u v' C (B.map e) hC hT
  rw [sum_map, card_map] at hh
  apply lt_of_eq_of_lt _ hh
  apply sum_congr rfl
  intro y _
  have he : v' (e y) = v y := by simp [v', e, y.property]
  have he' : fit A u v' (e y) = fit (fun w : W => A w.val) u v y := by
    funext x
    unfold fit
    rw [he] <;> rfl
  rw [he']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_residue_test [Nonempty X] (A : Y → X → ZMod m)
    (D : Finset (Fin h → X)) (hD₀ : D.Nonempty)
    (E : ℝ) (hE : 0 < E) (hno : RectangleFree A j S η (p * E))
    (hatom : AtomInput X m r d j α S) (hd : 2 ^ d ≤ h)
    (hS : 0 < S) (hη : η ≤ 1) (hp : 0 ≤ p) (hq : p + (1 - η) ^ q ≤ 1)
    (hθ : 0 ≤ θ) (hθm : m * θ ≤ 1) (hδ : 0 ≤ δ)
    (hD : α * (Fintype.card X : ℝ) ^ h ≤ δ * D.card)
    (hnum : ((Fintype.card X : ℝ) ^ j * 2 ^ r) *
      ((p + (1 - η) ^ q) ^ (r - Nat.log 2 (m ^ j)) * (Fintype.card X : ℝ) ^ q) <
      ((1 - m * θ) ^ r - δ) * S ^ q) :
    ((univ.filter fun y => ¬TwoPopular A D θ y).card : ℝ) < E := by
  by_contra! h
  let W := univ.filter fun y => ¬TwoPopular A D θ y
  have hW : W.Nonempty := card_pos.mp (by exact_mod_cast hE.trans_le h)
  have : Nonempty W := hW.to_subtype
  have hnr := noRect_restrict A W hno (mul_le_mul_of_nonneg_left h hp)
  have hbad : ∀ w : W, ¬TwoPopular (fun z : W => A z.val) D θ w :=
    fun w => (mem_filter.mp w.property).2
  exact hnum.not_ge (validation_bound _ D hD₀ hbad hnr hatom hd hS hη hp hq hθ hθm hδ hD)
end
end Bounty.Regular82.Residue
end SourceResidueTest
section SourceResidueScale
namespace Bounty.Regular82.Residue
open Real
variable {p η S A L x δ : ℝ} {j r k q : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem step_rate (hA : 8 ≤ A) (hp : p ≤ exp (-A)) (hη : η ≤ 1) (hq : A ≤ q * η) :
    p + (1 - η) ^ q ≤ exp (-(3 * A / 4)) := by
  have he : (1 - η) ^ q ≤ exp (-A) := by
    calc
      _ ≤ exp (-η) ^ q := pow_le_pow_left₀ (sub_nonneg.mpr hη)
        (by linarith [Real.add_one_le_exp (-η)]) _
      _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp]; linarith
  calc
    _ ≤ 2 * exp (-A) := by linarith
    _ ≤ exp (A/4) * exp (-A) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (A/4)]) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem modal_rate (hL : 4 ≤ L) (hx : 0 ≤ x) (hhalf : x ≤ 1/2)
    (hr : r * x ≤ L / 4) (hδ : δ ≤ exp (-L)) :
    exp (-L) < (1 - x) ^ r - δ := by
  have hbase : exp (-(2*x)) ≤ 1 - x := by
    rw [exp_neg, inv_le_iff_one_le_mul₀' (exp_pos _)]
    calc
      _ ≤ (1 + 2*x) * (1-x) := by nlinarith
      _ ≤ exp (2*x) * (1-x) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2*x)]) (by linarith)
  have hpow : exp (-(L/2)) ≤ (1 - x) ^ r := by
    have h := pow_le_pow_left₀ (exp_pos _).le hbase r
    rw [← exp_nat_mul] at h
    exact (exp_le_exp.mpr (by linarith)).trans h
  have hlarge : 2 * exp (-L) < exp (-(L/2)) := by
    calc
      _ < exp (L/2) * exp (-L) :=
        mul_lt_mul_of_pos_right (by linarith [Real.add_one_le_exp (L/2)]) (exp_pos _)
      _ = _ := by rw [← exp_add]; congr 1; ring
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rate_budget {N : ℕ} (hA : 8 ≤ A) (hN : (N : ℝ) ≤ exp L)
    (hη : η ≤ 1) (hp₀ : 0 ≤ p) (hp : p ≤ exp (-A)) (hq : A ≤ q * η)
    (hk : 2 * k ≤ r) (hr : 8 * ((j : ℝ) + q + 1) * L ≤ r * A) :
    ((N : ℝ) ^ j * 2 ^ r) * ((p + (1 - η) ^ q) ^ (r - k) * (N : ℝ) ^ q)
      ≤ exp (-L) := by
  have he : 0 ≤ 1 - η := sub_nonneg.mpr hη
  have h1 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2 := step_rate hA hp hη hq
  have h3 := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hN j)
    (pow_le_pow_left₀ (by norm_num) h1 r) (by positivity) (by positivity)
  have h4 := mul_le_mul (pow_le_pow_left₀ (by positivity) h2 (r-k))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hN q) (by positivity) (by positivity)
  apply (mul_le_mul h3 h4 (by positivity) (by positivity)).trans
  simp only [← exp_nat_mul, ← exp_add, exp_le_exp]
  have hkr : (r : ℝ) ≤ 2 * ↑(r-k) := by exact_mod_cast (by omega : r ≤ 2 * (r-k))
  have hA₀ : 0 ≤ A := by linarith
  linarith [mul_le_mul_of_nonneg_right hkr hA₀,
    mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg r : 0 ≤ (r : ℝ))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sufficient_budget {N : ℕ} (hA : 8 ≤ A) (hL : 4 ≤ L) (hN : (N : ℝ) ≤ exp L)
    (hη : η ≤ 1) (hp₀ : 0 ≤ p) (hp : p ≤ exp (-A)) (hq : A ≤ q * η)
    (hk : 2 * k ≤ r) (hr : 8 * ((j : ℝ) + q + 1) * L ≤ r * A)
    (hx : 0 ≤ x) (hhalf : x ≤ 1/2) (hrx : r * x ≤ L / 4)
    (hδ : δ ≤ exp (-L)) (hS : 1 ≤ S) :
    p + (1 - η) ^ q ≤ 1 ∧
    ((N : ℝ) ^ j * 2 ^ r) * ((p + (1 - η) ^ q) ^ (r - k) * (N : ℝ) ^ q)
      < ((1 - x) ^ r - δ) * S ^ q := by
  constructor
  · exact (step_rate hA hp hη hq).trans (exp_le_one_iff.mpr (by linarith))
  have hl := modal_rate hL hx hhalf hrx hδ
  exact (rate_budget hA hN hη hp₀ hp hq hk hr).trans_lt
    (hl.trans_le (le_mul_of_one_le_right ((exp_pos _).trans hl).le (one_le_pow₀ hS)))
end Bounty.Regular82.Residue
end SourceResidueScale
section SourceEntUniform
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {F : Type} [AddCommGroup F] [Fintype F]
variable [Nonempty X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def flatLaw (X : Type) [Fintype X] : X → ℝ := fun _ => 1 / (Fintype.card X : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_flatLaw (X : Type) [Fintype X] [Nonempty X] : Prob (flatLaw X) := by
  have h : (0 : ℝ) < Fintype.card X := by positivity
  constructor
  · intro x
    unfold flatLaw
    positivity
  · simp [flatLaw,h.ne']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_flatLaw (g : X → ℝ) :
    av (flatLaw X) g * (Fintype.card X : ℝ) = ∑ x, g x := by
  have h : (0 : ℝ) < Fintype.card X := by positivity
  unfold av flatLaw
  rw [sum_mul]
  exact sum_congr rfl fun x _ => by field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_append (f : X → F) (g : F → ℝ) (n : ℕ) :
    ∑ t : Fin n → X, ∑ u : Fin n → X,
      g ((∑ i, f (t i))+(∑ i, f (u i))) =
      ∑ v : Fin (n+n) → X, g (∑ i, f (v i)) := by
  have h := Equiv.sum_comp (Fin.appendEquiv (α := X) n n)
    (fun v => g (∑ i, f (v i)))
  rw [Fintype.sum_prod_type] at h
  simpa only [Fin.appendEquiv_apply,Fin.sum_univ_add,Fin.append_left,Fin.append_right] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyad_uniform (f : X → F) (j : ℕ) (g : F → ℝ) :
    av (dyad (push (flatLaw X) f) j) g * (Fintype.card X : ℝ)^(2^j : ℕ) =
      ∑ v : Fin (2^j) → X, g (∑ i, f (v i)) := by
  induction j generalizing g with
  | zero =>
    rw [dyad, pow_zero, pow_one, ← av_push, av_flatLaw]
    have he := Equiv.sum_comp (Equiv.funUnique (Fin 1) X) (fun x => g (f x))
    rw [← he]
    apply sum_congr rfl
    intro t _
    rw [Fin.sum_univ_one]
    rfl
  | succ j ih =>
    rw [dyad, av_conv, pow_succ, Nat.mul_two, pow_add, ← mul_assoc, ih, sum_mul]
    refine Eq.trans ?_ (sum_append f g (2^j))
    apply sum_congr rfl
    intro t _
    exact ih (fun y => g ((∑ i, f (t i))+y))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyad_uniform_count (f : X → F) (j : ℕ) (b : F) :
    dyad (push (flatLaw X) f) j b * (Fintype.card X : ℝ)^(2^j : ℕ) =
      ((univ.filter fun t : Fin (2^j) → X => ∑ i, f (t i) = b).card : ℝ) := by
  have h := dyad_uniform f j (fun y => if y = b then 1 else 0)
  simpa [av, mul_ite, ← sum_filter] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_uniform (f : X → F) (V : AddSubgroup F) (a : F) :
    mass (push (flatLaw X) f) V a * (Fintype.card X : ℝ) =
    ((univ.filter fun x => f x - a ∈ V).card : ℝ) := by
  have h : av (push (flatLaw X) f) (fun y => if y-a ∈ V then 1 else 0) *
      (Fintype.card X : ℝ) = _ := (congrArg (fun u => u*(Fintype.card X : ℝ))
        (av_push (flatLaw X) f (fun y => if y-a ∈ V then 1 else 0)).symm).trans
          (av_flatLaw (fun x => if f x-a ∈ V then 1 else 0))
  simpa [av,mass,mul_ite,← sum_filter] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atom_uniform {m : ℕ} {C : ℝ} (hm : ∀ x : F, m • x = 0) (hC : 1 ≤ C)
    (hg : GGMT m C) (f : X → F) (j : ℕ) (b : F) {D : ℝ}
    (hb : exp (-D) * (Fintype.card X : ℝ)^(2^j : ℕ) ≤
      ((univ.filter fun t : Fin (2^j) → X => ∑ i, f (t i) = b).card : ℝ)) :
    ∃ V : AddSubgroup F, ∃ a : F,
      exp (-(10 * M C * D * (1-eps C)^j)) * (Fintype.card X : ℝ) ≤
      ((univ.filter fun x => f x - a ∈ V).card : ℝ) ∧ log (Nat.card V) ≤ 10 * M C * D := by
  rw [← dyad_uniform_count] at hb
  have h := le_of_mul_le_mul_right hb (by positivity)
  obtain ⟨V,a,h1,h2⟩ := atom hg hC hm (prob_push (prob_flatLaw X) f) j b h
  refine ⟨V,a,?_,h2⟩
  rw [← mass_uniform]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)
end
end Bounty.Regular82.Ent
end SourceEntUniform
section SourceResidueApply
namespace Bounty.Regular82.Residue
open Finset Real Ent
open scoped Classical
noncomputable section
variable {m j q h d r : ℕ} [NeZero m] {X Y : Type}
variable [Fintype X] [Nonempty X] [Fintype Y] {C L A₀ B η θ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atomInput_of_GGMT (hg : GGMT m C) (hC : 1 ≤ C)
    (hj : log m + 10 * M C * ((B+1)*L) ≤ j * log 2)
    (hd : 10 * M C * ((B+1)*L) * (1 - eps C) ^ d ≤ A₀ / 4)
    (hX : exp (L - A₀ / 4) ≤ (Fintype.card X : ℝ)) :
    AtomInput X m r d j (exp (-((B+1)*L))) (exp (L - A₀ / 2)) := by
  intro f b hf
  have hm (x : Fin r → ZMod m) : m • x = 0 := by
    ext i
    simp [nsmul_eq_mul]
  obtain ⟨H,a,hH,ha⟩ := atom_uniform hm hC hg f d b hf
  refine ⟨H,a,?_,?_⟩
  · have hm' : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
    have hh : 0 < (Nat.card H : ℝ) := by exact_mod_cast Nat.card_pos
    have hsize : (m : ℝ) * Nat.card H ≤ 2 ^ j := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_mul hm'.ne' hh.ne', log_pow]
      exact (add_le_add_right ha _).trans hj
    exact_mod_cast hsize
  · apply le_trans _ hH
    apply le_trans _ (mul_le_mul_of_nonneg_left hX (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residue_test (A : Y → X → ZMod m) (D : Finset (Fin h → X))
    (hg : GGMT m C) (hC : 1 ≤ C)
    (hD₀ : D.Nonempty)
    (hD : exp (-(B*L)) * (Fintype.card X : ℝ) ^ h ≤ D.card)
    (hX : exp (L - A₀ / 4) ≤ (Fintype.card X : ℝ))
    (hN : (Fintype.card X : ℝ) ≤ exp L)
    (hA : 8 ≤ A₀) (hL : 4 ≤ L) (hS : A₀ / 2 ≤ L)
    (hη : η ≤ 1) (hq : A₀ ≤ q * η)
    (hj : log m + 10 * M C * ((B+1)*L) ≤ j * log 2)
    (hprefix : 2 ^ d ≤ h)
    (hd : 10 * M C * ((B+1)*L) * (1 - eps C) ^ d ≤ A₀ / 4)
    (hk : 2 * Nat.log 2 (m ^ j) ≤ r)
    (hr : 8 * ((j : ℝ) + q + 1) * L ≤ r * A₀)
    (hθ : 0 ≤ θ) (hhalf : m * θ ≤ 1/2) (hrx : r * (m * θ) ≤ L / 4)
    (hno : RectangleFree A j (exp (L - A₀ / 2)) η (exp (-A₀) * exp (L - A₀))) :
    ((univ.filter fun y => ¬TwoPopular A D θ y).card : ℝ) < exp (L - A₀) := by
  have hatom := atomInput_of_GGMT (r := r) hg hC hj hd hX
  have hs := one_le_exp_iff.mpr (sub_nonneg.mpr hS)
  obtain ⟨hrate,hbound⟩ := sufficient_budget hA hL hN hη (exp_pos (-A₀)).le le_rfl hq
    hk hr (by positivity) hhalf hrx le_rfl hs
  refine common_residue_test A D hD₀ _ (exp_pos _) hno hatom hprefix (exp_pos _) hη
    (exp_pos _).le hrate hθ (by linarith) (exp_pos _).le ?_ hbound
  rw [show -((B+1)*L) = -L + -(B*L) by ring, exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left hD (exp_pos _).le
end
end Bounty.Regular82.Residue
end SourceResidueApply
section SourceRScaleTest
namespace Bounty.Regular82.Residue
open Finset Real Ent
open scoped Classical
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] {m d n h : ℕ} [NeZero m]
    {σ η C B : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaled_test (A : Y → X → ZMod m) (D : Finset (Fin h → X))
    (hg : GGMT m C) (hC : 1 ≤ C) (hB : 0 ≤ B)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hη : 0 < η) (hη' : η ≤ 1)
    (hn : 1 < n) (hm : log m ≤ log n) (hA : 8 ≤ σ * log n / 32)
    (hd : PrefixOK C B σ h)
    (hD : (n : ℝ) ^ (-B) * (Fintype.card X : ℝ) ^ h ≤ D.card)
    (hX : (n : ℝ) ^ (1 - σ/128) ≤ (Fintype.card X : ℝ))
    (hN : (Fintype.card X : ℝ) ≤ n)
    (hno : RectangleFree A ⌊rankRate C B * log n⌋₊
      ((n : ℝ) ^ (1 - σ/64)) η ((n : ℝ) ^ (1 - σ/16))) :
    ((univ.filter fun y => ¬TwoPopular A D (cut m σ η (rankRate C B)) y).card : ℝ)
      < (n : ℝ) ^ (1 - σ/32) := by
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hL := log_pos hn₁
  have hsmall := mul_le_of_le_one_left hL.le hσ'
  have hL' : 4 ≤ log n := by linarith only [hsmall,hA]
  have hD₀ : 0 ≤ rankRate C B := by linarith only [rankRate_ge hC hB]
  have hpos : 0 < (Fintype.card X : ℝ) := (rpow_pos_of_pos hn₀ _).trans_le hX
  haveI : Nonempty X := Fintype.card_pos_iff.mp (by exact_mod_cast hpos)
  have hne : D.Nonempty := card_pos.mp (by
    have h : 0 < (D.card : ℝ) := lt_of_lt_of_le (by positivity) hD
    exact_mod_cast h)
  obtain ⟨d,hprefix,hd⟩ := hd
  have hml : 1 ≤ m := NeZero.pos m
  obtain ⟨q,r,hq,hk,hr,hhalf,hrx⟩ := sample_sizes hml hσ hσ' hη hη' hD₀ hL'
    (Nat.floor_le (mul_nonneg hD₀ hL.le))
  have ht := cut_pos hml hσ hη hD₀
  rw [rpow_def_of_pos hn₀, show log n * -B = -(B * log n) by ring] at hD
  rw [rpow_def_of_pos hn₀, show log n * (1 - σ/128) = log n - σ * log n / 32 / 4 by ring] at hX
  rw [rpow_def_of_pos hn₀, rpow_def_of_pos hn₀,
    show log n * (1 - σ/64) = log n - σ * log n / 32 / 2 by ring,
    show log n * (1 - σ/16) = -(σ * log n / 32) + (log n - σ * log n / 32) by ring,
    exp_add] at hno
  rw [rpow_def_of_pos hn₀, show log n * (1 - σ/32) = log n - σ * log n / 32 by ring]
  exact residue_test A D hg hC hne hD hX (by rwa [exp_log hn₀]) hA hL'
    (by linarith only [hsmall,hL]) hη' hq (rankRate_floor hL' hm) hprefix
    (by linarith only [mul_le_mul_of_nonneg_right hd hL.le]) hk hr ht.le hhalf hrx hno
end
end Bounty.Regular82.Residue
end SourceRScaleTest
section SourceRScaleCoset
namespace Bounty.Regular82.Residue
open Real Filter Pairing
noncomputable section
variable {m d : ℕ} {D σ C L S T l : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coset_sizes (hm : 3 ≤ m) (hσ : σ ≤ 1/4)
    (hl : 0 < l) (hcost : l * (D * log m) ≤ σ / 8)
    (hL : 8 ≤ L) (hLm : log 2 + log m ≤ σ * L / 8)
    (hd : (d : ℝ) ≤ D * L)
    (hS : exp ((1-σ/2)*L) ≤ S) (hT : exp ((1-σ/2)*L) ≤ T) :
    exp ((1-σ)*L) ≤ (T / 2 * exp (-(l * (d * log m)))) / m ∧
    exp (L/4) * exp (L/5) ≤ (S / 2 * exp (-(l * (d * log m)))) / 2 := by
  have hL₀ : 0 < L := by linarith
  have hm' : 1 < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm₀ : 0 < (m : ℝ) := by linarith
  have hlog := log_pos hm'
  have hdl : l * (d * log m) ≤ σ * L / 8 := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hlog.le) hl.le
    linarith only [h,mul_le_mul_of_nonneg_right hcost hL₀.le]
  have h2 : (0:ℝ) < 2 := by norm_num
  constructor
  · rw [le_div_iff₀ hm₀]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hT h2.le) (exp_pos _).le)
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    nth_rw 1 [← exp_log hm₀]
    nth_rw 1 [← exp_log h2]
    rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
    linarith only [hLm,hdl,log_two_gt_d9,hlog]
  · rw [le_div_iff₀ h2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hS h2.le) (exp_pos _).le)
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    have hbase : exp (L/4) * exp (L/5) * 2 * 2 =
        exp (L/4 + L/5 + log 2 + log 2) := by
      rw [exp_add,exp_add,exp_add,exp_log h2]
    rw [hbase, ← exp_add, exp_le_exp]
    linarith only [hL,hdl,mul_le_mul_of_nonneg_right hσ hL₀.le, log_two_lt_d9]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coset_scales (hm : 3 ≤ m) (hD : 0 < D) (hσ : 0 < σ)
    (hσ' : σ ≤ 1/4) (C : ℝ) :
    ∃ (l : ℝ) (j : ℕ), 0 < l ∧ l ≤ 1 ∧ 100 * C * log 8 ≤ l * j ∧
      ∀ᶠ L : ℝ in atTop, ∀ (d : ℕ) (S T : ℝ), (d : ℝ) ≤ D * L →
        exp ((1-σ/2)*L) ≤ S → exp ((1-σ/2)*L) ≤ T →
        exp ((1-σ)*L) ≤ (T / 2 * exp (-(l * (d * log m)))) / m ∧
        exp (L/4) * exp (L/5) ≤ (S / 2 * exp (-(l * (d * log m)))) / 2 ∧
        rate (L/4) j ≤ cos (π / m) / 2 := by
  have hlog := log_pos (show (1 : ℝ) < m by exact_mod_cast (show 1 < m by omega))
  let l := min 1 (σ / 8 / (D * log m))
  let j := ⌈100 * C * log 8 / l⌉₊
  have hl : 0 < l := lt_min (by norm_num) (by positivity)
  have hcost : l * (D * log m) ≤ σ / 8 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hj : 100 * C * log 8 ≤ l * j := by
    rw [mul_comm l]
    exact (div_le_iff₀ hl).mp (Nat.le_ceil _)
  let K := 4 * (2:ℝ) ^ (2 * j)
  have hK : 0 < K := by unfold K; positivity
  have hc := Pairing.cos_pos hm
  refine ⟨l,j,hl,min_le_left _ _,hj,?_⟩
  filter_upwards [eventually_ge_atTop (8:ℝ),
    eventually_ge_atTop (8 * (log 2 + log m) / σ),
    eventually_ge_atTop (-4 * log (cos (π / m) / 2) * K)] with L hL hLm hr
  intro d S T hd hS hT
  have hLm' : log 2 + log m ≤ σ * L / 8 := by
    linarith only [(div_le_iff₀ hσ).mp hLm]
  obtain ⟨hu,hv⟩ := coset_sizes hm hσ' hl hcost hL hLm' hd hS hT
  refine ⟨hu,hv,?_⟩
  change exp (-(L/4) / K) ≤ _
  rw [← le_log_iff_exp_le (by positivity), div_le_iff₀ hK]
  linarith only [hr]
end
end Bounty.Regular82.Residue
end SourceRScaleCoset
section SourceResidueGraph
namespace Bounty.Regular82.Residue
open Finset
open scoped Classical
noncomputable section
variable {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] {m : ℕ} [NeZero m]
omit [Fintype V] [NeZero m] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conflict_count (G : SimpleGraph V) (T : Finset V) (x : V) (hm : 2 ≤ m)
    {a : ℝ} (h₁ : a ≤ degIn G T x) (h₀ : a ≤ (T.card : ℝ) - degIn G T x)
    (z : ZMod m) : a ≤ ∑ y ∈ T, err (incidence G m y x) z := by
  have hdeg : degIn G T x = (T.filter (G.Adj x)).card := by
    rw [degIn, ← Set.ncard_coe_finset]
    congr 1
    ext
    simp
  rw [hdeg] at h₁ h₀
  have : Fact (1 < m) := ⟨hm⟩
  by_cases hz : z = 0
  · subst z
    apply h₁.trans
    rw [card_filter, Nat.cast_sum]
    apply sum_le_sum
    intro y _
    by_cases hy : G.Adj x y <;> simp [incidence, err, hy]
  · have hsum := card_filter_add_card_filter_not (s := T) (G.Adj x)
    have hcast : ((T.filter fun y => ¬G.Adj x y).card : ℝ) =
        (T.card : ℝ) - (T.filter (G.Adj x)).card :=
      by rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast hsum
    apply h₀.trans
    rw [← hcast, card_filter, Nat.cast_sum]
    apply sum_le_sum
    intro y _
    by_cases hy : G.Adj x y
    · simp only [hy, not_true_eq_false, ↓reduceIte, Nat.cast_zero]
      exact err_nonneg _ _
    · simp [incidence, err, hy, Ne.symm hz]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich5_pools (G : SimpleGraph V) (i : X ↪ V) (k : Y ↪ V)
    {W : Set V} (hi : ∀ x, i x ∈ W) (hk : ∀ y, k y ∈ W)
    {ρ σ : ℝ} (hr : Pool.Rich5 G W ρ σ) (hm : 2 ≤ m) :
    RichOn (fun y x => incidence G m (k y) (i x)) univ univ ρ
      ((W.ncard : ℝ) ^ (1 - σ)) ((W.ncard : ℝ) ^ (1 / 5 : ℝ)) := by
  intro U _ hU
  let T := U.map k
  have ht : (T : Set V) ⊆ W := by
    intro z hz
    obtain ⟨y,-,rfl⟩ := mem_map.mp hz
    exact hk y
  have hr' := hr T ht (by simpa only [T, Set.ncard_coe_finset, card_map] using hU)
  rw [Set.ncard_coe_finset] at hr'
  let B : Set V := {x | x ∈ W ∧ ((degIn G T x : ℝ) < ρ * T.card ∨
    (T.card : ℝ) - degIn G T x < ρ * T.card)}
  let J := univ.filter fun x => i x ∈ B
  have hsub : (J.map i : Finset V) ⊆ B.toFinset := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    exact Set.mem_toFinset.mpr (mem_filter.mp hx).2
  have hc : J.card ≤ B.ncard := by
    rw [← card_map (f := i), ← Set.coe_toFinset B, Set.ncard_coe_finset]
    exact card_le_card hsub
  refine ⟨J, (Nat.cast_le.mpr hc).trans hr', ?_⟩
  intro x _ hx z
  have he : i x ∉ B := fun hb => hx (mem_filter.mpr ⟨mem_univ _,hb⟩)
  simp only [B, Set.mem_ofPred_eq, hi x, true_and, not_or, not_lt] at he
  have h := conflict_count G T (i x) hm he.1 he.2 z
  simpa only [T, card_map, sum_map] using h
end
end Bounty.Regular82.Residue
end SourceResidueGraph
section SourceResidueBridge
namespace Bounty.Regular82.Residue
open Finset
open scoped Classical
noncomputable section
variable {m j : ℕ} [NeZero m] {X Y V : Type}
omit [NeZero m] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem error_count (A : Y → X → ZMod m) (u : X → Fin j → ZMod m)
    (v : Y → Fin j → ZMod m) (C : Finset X) (B : Finset Y) :
    ∑ x ∈ C, ∑ y ∈ B, err (A y x) (∑ i, u x i * v y i) =
    (B.card : ℝ) * C.card - ∑ y ∈ B, ((C.filter (fit A u v y)).card : ℝ) := by
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  rw [card_filter, Nat.cast_sum]
  have h : (C.card : ℝ) = ∑ _ ∈ C, (1 : ℝ) := by simp
  rw [h, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hfit : fit A u v y x
  · simp [err, hfit, show A y x = _ from hfit]
  · simp [err, hfit, show A y x ≠ _ from hfit]
omit [NeZero m] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem free_of_edits {A : Y → X → ZMod m} {S T η : ℝ}
    (he : ∀ (u : X → Fin j → ZMod m) (v : Y → Fin j → ZMod m)
      (C : Finset X) (B : Finset Y), S ≤ C.card → T < B.card →
      η * C.card * B.card < ∑ x ∈ C, ∑ y ∈ B, err (A y x) (∑ i, u x i * v y i)) :
    RectangleFree A j S η T := by
  intro u v C B hc hb
  have hh := he u v C B hc hb
  rw [error_count] at hh
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binary_free [Fintype V] (G : SimpleGraph V) (i : X ↪ V) (k : Y ↪ V)
    {W : Set V} (hi : ∀ x, i x ∈ W) (hk : ∀ y, k y ∈ W)
    {S T η r : ℝ} (hno : ¬Pool.RefSplit G W S T r η) (hj : (j : ℝ) ≤ r) :
    RectangleFree (fun y x => Pool.adj G (i x) (k y)) j S η T := by
  apply free_of_edits
  intro u v C B hc hb
  by_contra! h
  let a := Function.extend i u 0
  let b := Function.extend k v 0
  let A : V → V → ZMod 2 := fun x y => ∑ l, a x l * b y l
  apply hno
  refine ⟨(C.map i : Finset V), (B.map k : Finset V), ?_, ?_, ?_, ?_,
    A, ⟨j,hj,a,b,fun _ _ _ _ => rfl⟩, ?_⟩
  · intro z hz
    obtain ⟨x,-,rfl⟩ := mem_map.mp hz
    exact hi x
  · intro z hz
    obtain ⟨y,-,rfl⟩ := mem_map.mp hz
    exact hk y
  · simpa only [Set.ncard_coe_finset, card_map] using hc
  · simpa only [Set.ncard_coe_finset, card_map] using hb.le
  · simp only [Pool.MeanLE, Set.ncard_coe_finset, Finset.toFinset_coe, card_map,
      sum_map, Pool.error, A, a, b, i.injective.extend_apply, k.injective.extend_apply]
    exact h
end
end Bounty.Regular82.Residue
end SourceResidueBridge
section SourceResidueNonbinary
namespace Bounty.Regular82.Residue
open Finset Real Pairing
open scoped Classical
noncomputable section
variable {m d j : ℕ} [NeZero m] {X Y : Type} {S : Finset X} {T : Finset Y}
variable {A : Y → X → ZMod m} {ρ M E C l R : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rotated_edit (z w : ZMod m) (hz : z = 0 ∨ z = 1) :
    cos (π / m) ≤ (rotate m * ZMod.stdAddChar w).re + 2 * err z w := by
  by_cases h : z = w
  · subst w
    simp [rotate_re _ hz, err]
  · have he := (abs_le.mp (Complex.abs_re_le_norm (rotate m * ZMod.stdAddChar w))).1
    rw [norm_mul, rotate_norm, std_norm] at he
    rw [err, ite_eq_right h]
    linarith [cos_le_one (π / m)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_edits (B : Y → X → ZMod m) (ha : ∀ y x, A y x = 0 ∨ A y x = 1)
    (hB : ‖∑ x ∈ S, ∑ y ∈ T, ZMod.stdAddChar (B y x)‖ ≤
      cos (π / m) / 2 * S.card * T.card) :
    cos (π / m) / 4 * S.card * T.card ≤
      ∑ x ∈ S, ∑ y ∈ T, err (A y x) (B y x) := by
  have hs := sum_le_sum (s := S) fun x _ =>
    sum_le_sum (s := T) fun y _ => rotated_edit (A y x) (B y x) (ha y x)
  simp only [sum_add_distrib, ← mul_sum, ← Complex.re_sum, sum_const, nsmul_eq_mul] at hs
  have he := Complex.re_le_norm (rotate m * ∑ x ∈ S, ∑ y ∈ T, ZMod.stdAddChar (B y x))
  rw [norm_mul, rotate_norm, one_mul] at he
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem RichOn.restrict {P : Finset X} {Q : Finset Y} (h : RichOn A S T ρ M E)
    (hp : P ⊆ S) (hq : Q ⊆ T) : RichOn A P Q ρ M E := by
  intro U hu hsize
  obtain ⟨B,hB,hx⟩ := h U (hu.trans hq) hsize
  exact ⟨B,hB,fun x hxp => hx x (hp hxp)⟩
variable [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def separation (m : ℕ) (ρ : ℝ) := min (ρ / (2 * m)) (cos (π / m) / 4)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piece_edits (a : X → Fin d → ZMod m) (b : Y → Fin d → ZMod m)
    (hg : Ent.GGMT m C) (hC : 1 ≤ C)
    (hl : 0 < l) (hl' : l ≤ 1) (hj : 100 * C * log 8 ≤ l * j)
    (hρ : 0 ≤ ρ) (hE : 0 ≤ E) (hr : RichOn A S T ρ M E)
    (ha : ∀ y x, A y x = 0 ∨ A y x = 1)
    (hc : CappedPiece a l S) (hc' : CappedPiece b l T)
    (hM : M ≤ (T.card : ℝ) / m) (hsize : exp R * E ≤ S.card / 2)
    (hrate : rate R j ≤ cos (π / m) / 2) :
    separation m ρ * S.card * T.card ≤
      ∑ x ∈ S, ∑ y ∈ T, err (A y x) (∑ i, a x i * b y i) := by
  obtain ⟨hS,U,x,φ,hφ,hφc⟩ := hc
  obtain ⟨hT,V,y,ψ,hψ,hψc⟩ := hc'
  let K := U ⧸ ((dotChar_bichar m d).restrict U V).leftKernel
  have hpos : 0 < (Nat.card K : ℝ) := by exact_mod_cast Nat.card_pos
  rcases le_total (log (Nat.card K)) R with hk | hk
  · have he : (Nat.card K : ℝ) ≤ exp R := by
      simpa only [exp_log hpos] using exp_le_exp.mpr hk
    have hlow := low_order hr hρ hφ hψ hM
      ((mul_le_mul_of_nonneg_right he hE).trans hsize)
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hlow
  · have hrate' : rate (log (Nat.card K)) j ≤ cos (π / m) / 2 := by
      apply le_trans _ hrate
      exact exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hk) (by positivity))
    have hsum := affine_dot_le hg hC hl hl' hj hS hT hφ hψ hφc hψc
    have hu := hsum.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrate' (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    have hhigh := character_edits (S := S) (T := T) (fun y x => ∑ i, a x i * b y i) ha hu
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hhigh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_pieces (a : X → Fin d → ZMod m) (b : Y → Fin d → ZMod m)
    {δ : ℝ} (hl : 0 ≤ l) (hδ : 0 ≤ δ) (w : X → Y → ℝ)
    (hw : ∀ x y, 0 ≤ w x y)
    (h : ∀ P ⊆ S, ∀ Q ⊆ T, CappedPiece a l P → CappedPiece b l Q →
      pieceSize (Fin d → ZMod m) l S ≤ P.card → pieceSize (Fin d → ZMod m) l T ≤ Q.card →
      δ * P.card * Q.card ≤ ∑ x ∈ P, ∑ y ∈ Q, w x y) :
    δ / 4 * S.card * T.card ≤ ∑ x ∈ S, ∑ y ∈ T, w x y := by
  have haux (P : Finset X) (hp : P ⊆ S) (hc : CappedPiece a l P)
      (hs : pieceSize (Fin d → ZMod m) l S ≤ P.card) :
      δ * (T.card / 2) * P.card ≤ ∑ x ∈ P, ∑ y ∈ T, w x y := by
    rw [sum_comm]
    calc
      _ = δ * P.card * (T.card / 2) := by ring
      _ ≤ _ := by
        apply sum_over_pieces b T hl (by positivity) _ (fun y => sum_nonneg fun x _ => hw x y)
        intro Q hq hq' hqsize
        rw [sum_comm]
        exact h P hp Q hq hc hq' hs hqsize
  rw [show δ / 4 * S.card * T.card = δ * (T.card / 2) * (S.card / 2) by ring]
  exact sum_over_pieces a S hl (by positivity) _ (fun x => sum_nonneg fun y _ => hw x y) haux
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonbinary_edits (hm : 3 ≤ m) (a : X → Fin d → ZMod m) (b : Y → Fin d → ZMod m)
    (hg : Ent.GGMT m C) (hC : 1 ≤ C)
    (hl : 0 < l) (hl' : l ≤ 1) (hj : 100 * C * log 8 ≤ l * j)
    (hρ : 0 ≤ ρ) (hE : 0 ≤ E) (hr : RichOn A S T ρ M E)
    (ha : ∀ y x, A y x = 0 ∨ A y x = 1)
    (hM : M ≤ pieceSize (Fin d → ZMod m) l T / m)
    (hsize : exp R * E ≤ pieceSize (Fin d → ZMod m) l S / 2)
    (hrate : rate R j ≤ cos (π / m) / 2) :
    separation m ρ / 4 * S.card * T.card ≤
      ∑ x ∈ S, ∑ y ∈ T, err (A y x) (∑ i, a x i * b y i) := by
  have hc := Pairing.cos_pos hm
  have hsep : 0 ≤ separation m ρ := le_min (by positivity) (by positivity)
  apply pair_pieces a b hl.le hsep _ (fun _ _ => err_nonneg _ _)
  intro P hp Q hq hcP hcQ hP hQ
  exact piece_edits a b hg hC hl hl' hj hρ hE (hr.restrict hp hq) ha hcP hcQ
    (hM.trans (div_le_div_of_nonneg_right hQ (Nat.cast_nonneg _)))
    (hsize.trans (div_le_div_of_nonneg_right hP (by norm_num))) hrate
end
end Bounty.Regular82.Residue
end SourceResidueNonbinary
section SourceResidueFree
namespace Bounty.Regular82.Residue
open Finset Real Pairing
open scoped Classical
noncomputable section
variable {m d j : ℕ} [NeZero m] {X Y : Type} [Fintype X] [Fintype Y]
variable {A : Y → X → ZMod m} {ρ M E C l R S₀ T₀ η : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pieceSize_ge {Z : Type} {Z₀ : ℝ} {P : Finset Z}
    (h : Z₀ ≤ (P.card : ℝ)) :
    Z₀ / 2 * exp (-(l * (d * log m))) ≤ pieceSize (Fin d → ZMod m) l P := by
  rw [pieceSize, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_pow, log_pow]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (by norm_num)) (exp_pos _).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonbinary_free (hm : 3 ≤ m) (hg : Ent.GGMT m C) (hC : 1 ≤ C)
    (hl : 0 < l) (hl' : l ≤ 1) (hj : 100 * C * log 8 ≤ l * j)
    (hρ : 0 ≤ ρ) (hE : 0 ≤ E) (hr : RichOn A univ univ ρ M E)
    (ha : ∀ y x, A y x = 0 ∨ A y x = 1)
    (hS : 0 < S₀) (hT : 0 ≤ T₀)
    (hM : M ≤ (T₀ / 2 * exp (-(l * (d * log m)))) / m)
    (hsize : exp R * E ≤ (S₀ / 2 * exp (-(l * (d * log m)))) / 2)
    (hrate : rate R j ≤ cos (π / m) / 2) (hη : η < separation m ρ / 4) :
    RectangleFree A d S₀ η T₀ := by
  apply free_of_edits
  intro a b S T hs ht
  have hM' : M ≤ pieceSize (Fin d → ZMod m) l T / m :=
    hM.trans (div_le_div_of_nonneg_right (pieceSize_ge ht.le) (Nat.cast_nonneg _))
  have hsize' : exp R * E ≤ pieceSize (Fin d → ZMod m) l S / 2 :=
    hsize.trans (div_le_div_of_nonneg_right (pieceSize_ge hs) (by norm_num))
  have hlow := nonbinary_edits hm a b hg hC hl hl' hj hρ hE
    (hr.restrict (subset_univ S) (subset_univ T)) ha hM' hsize' hrate
  exact (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hη (hS.trans_le hs)) (hT.trans_lt ht)).trans_le hlow
end
end Bounty.Regular82.Residue
end SourceResidueFree
section SourceRScaleGraph
namespace Bounty.Regular82.Residue
open Finset Real Filter
open scoped Classical
noncomputable section
variable {m h n : ℕ} [NeZero m] {ρ σ C B D η : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ambient_bound {X V : Type} [Fintype X] [Fintype V] (i : X ↪ V)
    {W : Set V} (hi : ∀ x, i x ∈ W) (hW : W.ncard = n) :
    (Fintype.card X : ℝ) ≤ n := by
  have hsub : (↑(univ.map i) : Set V) ⊆ W := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_map.mp hy
    exact hi x
  have h := (Set.ncard_le_ncard hsub).trans_eq hW
  rw [Set.ncard_coe_finset,card_map,card_univ] at h
  exact_mod_cast h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tolerance (m : ℕ) (ρ : ℝ) : ℝ := separation m ρ / 8
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tolerance_bounds (hm : 3 ≤ m) (hρ : 0 < ρ) :
    0 < tolerance m ρ ∧ tolerance m ρ ≤ 1 ∧ tolerance m ρ < separation m ρ / 4 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hc := Pairing.cos_pos hm
  have hpos : 0 < separation m ρ := lt_min (by positivity) (by positivity)
  have hu : separation m ρ ≤ cos (π/m) / 4 := min_le_right _ _
  unfold tolerance
  exact ⟨by positivity, by linarith only [hu,cos_le_one (π / m)], by linarith only [hpos]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventual_nonbinary_free (hm : 3 ≤ m) (hg : Ent.GGMT m C) (hC : 1 ≤ C)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hσ' : σ ≤ 1/4) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
      (G : SimpleGraph V) (W : Set V) (i : X ↪ V) (k : Y ↪ V),
      W.ncard = n → Pool.Rich5 G W ρ σ → (∀ x, i x ∈ W) → (∀ y, k y ∈ W) →
      ∀ d : ℕ, (d : ℝ) ≤ D * log n →
      RectangleFree (fun y x => incidence G m (k y) (i x)) d
        ((n:ℝ)^(1-σ/64)) (tolerance m ρ) ((n:ℝ)^(1-σ/16)) := by
  obtain ⟨l,j,hl,hl',hj,hsc⟩ := coset_scales hm hD hσ hσ' C
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually hsc, eventually_gt_atTop (1:ℕ)] with n hs hn
  intro V X Y _ _ _ G W i k hW hr hi hk d hd
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hL := log_pos hn'
  have hrich := rich5_pools G i k hi hk hr (show 2 ≤ m by omega)
  rw [hW, rpow_def_of_pos hn₀, rpow_def_of_pos hn₀,
    show log n * (1-σ) = (1-σ)*log n by ring,
    show log n * (1/5) = log n / 5 by ring] at hrich
  have hS : exp ((1-σ/2)*log n) ≤ (n:ℝ)^(1-σ/64) := by
    rw [rpow_def_of_pos hn₀, exp_le_exp]
    linarith only [mul_pos hσ hL]
  have hT : exp ((1-σ/2)*log n) ≤ (n:ℝ)^(1-σ/16) := by
    rw [rpow_def_of_pos hn₀, exp_le_exp]
    linarith only [mul_pos hσ hL]
  obtain ⟨hM,hsize,hrate⟩ := hs d _ _ hd hS hT
  exact nonbinary_free hm hg hC hl hl' hj hρ.le (exp_pos _).le hrich
    (by intro y x; unfold incidence; split <;> simp) (rpow_pos_of_pos hn₀ _)
    (rpow_pos_of_pos hn₀ _).le hM hsize hrate (tolerance_bounds hm hρ).2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonbinary_test (hm : 3 ≤ m) (hg : Ent.GGMT m C) (hC : 1 ≤ C)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hσ' : σ ≤ 1/4) (hB : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
      (G : SimpleGraph V) (W : Set V) (i : X ↪ V) (k : Y ↪ V),
      W.ncard = n → Pool.Rich5 G W ρ σ → (∀ x, i x ∈ W) → (∀ y, k y ∈ W) →
      (n:ℝ)^(1-σ/128) ≤ (Fintype.card X : ℝ) →
      ∀ {h : ℕ} (F : Finset (Fin h → X)), PrefixOK C B σ h →
      (n:ℝ)^(-B) * (Fintype.card X : ℝ)^h ≤ F.card →
      ((univ.filter fun y => ¬TwoPopular (fun y x => incidence G m (k y) (i x)) F
        (cut m σ (tolerance m ρ) (rankRate C B)) y).card : ℝ) < (n:ℝ)^(1-σ/32) := by
  have hD : 0 < rankRate C B := by linarith only [rankRate_ge hC hB]
  have hfree := eventual_nonbinary_free hm hg hC hρ hσ hσ' hD
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hfree, eventually_gt_atTop (1:ℕ),
    hlog.eventually (eventually_ge_atTop (log m)),
    hlog.eventually (eventually_ge_atTop (256/σ))] with n hf hn hnm hns
  intro V X Y _ _ _ G W i k hW hr hi hk hX h F hd hF
  obtain ⟨hη,hη',_⟩ := tolerance_bounds hm hρ
  have hL := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  have hA : 8 ≤ σ * log n / 32 := by linarith only [(div_le_iff₀ hσ).mp hns]
  exact scaled_test _ F hg hC hB hσ (by linarith only [hσ']) hη hη' hn hnm hA hd
    hF hX (ambient_bound i hi hW) (hf G W i k hW hr hi hk _ (Nat.floor_le (by positivity)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binary_test {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
    (G : SimpleGraph V) (W : Set V) (i : X ↪ V) (k : Y ↪ V) (F : Finset (Fin h → X))
    (hg : Ent.GGMT 2 C) (hC : 1 ≤ C) (hB : 0 ≤ B)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hη : 0 < η) (hη' : η ≤ 1)
    (hn : 1 < n) (hA : 8 ≤ σ * log n / 32) (hW : W.ncard = n)
    (hi : ∀ x, i x ∈ W) (hk : ∀ y, k y ∈ W)
    (hd : PrefixOK C B σ h)
    (hF : (n:ℝ)^(-B) * (Fintype.card X : ℝ)^h ≤ F.card)
    (hX : (n:ℝ)^(1-σ/128) ≤ (Fintype.card X : ℝ))
    (hrank : rankRate C B ≤ D)
    (hno : ¬Pool.RefSplit G W ((n:ℝ)^(1-σ/64)) ((n:ℝ)^(1-σ/16)) (D*log n) η) :
    ((univ.filter fun y => ¬TwoPopular (fun y x => incidence G 2 (k y) (i x)) F
      (cut 2 σ η (rankRate C B)) y).card : ℝ) < (n:ℝ)^(1-σ/32) := by
  have hm : log (2:ℕ) ≤ log n := log_le_log (by norm_num)
    (by exact_mod_cast (show 2 ≤ n by omega))
  have hD : 0 < rankRate C B := by linarith only [rankRate_ge hC hB]
  have hL := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  have hj := (Nat.floor_le (mul_pos hD hL).le).trans (mul_le_mul_of_nonneg_right hrank hL.le)
  exact scaled_test _ F hg hC hB hσ hσ' hη hη' hn hm hA hd hF hX (ambient_bound i hi hW)
    (binary_free G i k hi hk hno hj)
end
end Bounty.Regular82.Residue
end SourceRScaleGraph
