import Conjectures.Erdos.P82.Part034

section SourceSelectScales
namespace Bounty.Regular82
namespace Selection
open Finset Real
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget_scale {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hpoly : 2 * (log 2 + B * L) ≤ exp (L / 32)) :
    budget (exp (-(B * L))) (exp (L / 16)) 1 ≤ exp (-(L / 32)) := by
  have hd : exp (-(B * L)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hB hL))
  unfold budget
  rw [div_le_iff₀ (exp_pos _), ← exp_add,
    show -(L / 32) + L / 16 = L / 32 by ring,
    log_div (by positivity) (exp_pos _).ne', log_exp]
  apply le_trans _ hpoly
  linarith [log_le_log (show 0 < exp (-(B * L)) + 1 by positivity)
    (show exp (-(B * L)) + 1 ≤ 2 by linarith)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem record_scale {N k J Q : ℕ} {A L : ℝ} (hq : 0 < Q)
    (hk : k ≤ A * L + 1)
    (hextra : log (N + 1 : ℝ) + (N * J : ℝ) * log (k + 1 : ℝ) +
      (N : ℝ) * log (Q : ℝ) ≤ L) :
    ((N : ℝ) + 1) ^ k * ((k : ℝ) + 1) ^ (N * J) * (Q : ℝ) ^ N ≤
      exp ((A * log (N + 1 : ℝ) + 1) * L) := by
  rw [←log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
  push_cast
  have hl : 0 ≤ log (N + 1 : ℝ) := log_nonneg (by simp)
  linarith [mul_le_mul_of_nonneg_right hk hl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compression_margin {L A R K b κ : ℝ} {N M : ℕ}
    (hL : 40 ≤ L) (hA : 0 ≤ A) (hr : 0 ≤ R) (hb : 0 ≤ b)
    (hrec : R ≤ exp ((A + 1) * L)) (hsets : K ≤ exp L)
    (hpoly : 2 * (log 2 + (A + 10) * L) ≤ exp (L / 32))
    (hdepth : 32 * (A + 2) ≤ M)
    (hmass : exp (-(L / 4)) ≤ κ ^ N)
    (hpair : (N : ℝ) * N ≤ exp (L / 8))
    (hlabel : b ≤ exp (-(L / 2))) :
    κ ^ N / 2 + R * budget (exp (-((A + 10) * L))) (exp (L / 16)) 1 ^ M +
      K * (R * exp (-((A + 10) * L))) + N * (N * b) ≤ κ ^ N := by
  have hl : 0 < L := by linarith
  have ht : 6 * exp (-(3 * L / 8)) ≤ κ ^ N := by
    apply le_trans _ hmass
    have h6 : 6 ≤ exp (L / 8) := by linarith [add_one_le_exp (L / 8)]
    apply le_trans (mul_le_mul_of_nonneg_right h6 (exp_pos _).le)
    rw [←exp_add]
    apply le_of_eq
    congr 1
    ring
  have h₁ : R * budget (exp (-((A + 10) * L))) (exp (L / 16)) 1 ^ M ≤
      exp (-(3 * L / 8)) := by
    have hbudget := budget_scale hl.le (show 0 ≤ A + 10 by linarith) hpoly
    have hpos := budget_nonneg (exp_pos (-((A + 10) * L))) (exp_pos (L / 16))
      (show (0:ℝ) ≤ 1 by norm_num)
    apply le_trans (mul_le_mul hrec (pow_le_pow_left₀ hpos hbudget M)
      (pow_nonneg hpos M) (exp_pos _).le)
    rw [←exp_nat_mul,←exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hdepth hl.le]
  have h₂ : K * (R * exp (-((A + 10) * L))) ≤ exp (-(3 * L / 8)) := by
    apply le_trans (mul_le_mul hsets
      (mul_le_mul_of_nonneg_right hrec (exp_pos (-((A + 10) * L))).le)
      (mul_nonneg hr (exp_pos _).le) (exp_pos _).le)
    rw [←exp_add,←exp_add,exp_le_exp]
    linarith
  have h₃ : N * (N * b) ≤ exp (-(3 * L / 8)) := by
    rw [←mul_assoc]
    apply le_trans (mul_le_mul hpair hlabel hb (exp_pos _).le)
    rw [←exp_add,exp_le_exp]
    linarith
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deletion_depth {d p : ℕ} (hp : 0 < p) {A : ℝ}
    (h : A + 2 < (d : ℝ) / (32 * p)) :
    let M := ⌈(d : ℝ) / p⌉₊
    (M ≠ 0 → d + M * p ≤ 2 * d + p) ∧ 32 * (A + 2) ≤ M := by
  let M := ⌈(d : ℝ) / p⌉₊
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hlow : (d : ℝ) ≤ M * (p : ℝ) := (div_le_iff₀ hp').mp (Nat.le_ceil _)
  have hhigh : (M : ℝ) * p ≤ d + p := by
    have ht := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (show 0 ≤ (d : ℝ) / p by positivity)) hp'
    rw [add_mul,div_mul_cancel₀ _ hp'.ne',one_mul] at ht
    exact ht.le
  constructor
  · intro _
    have hn : M * p ≤ d + p := by exact_mod_cast hhigh
    change d + M * p ≤ _
    omega
  · apply le_of_mul_le_mul_right _ hp'
    exact le_trans (by linarith [(lt_div_iff₀ (show 0 < 32 * (p : ℝ) by positivity)).mp h])
      hlow
end
end Selection
end Bounty.Regular82
end SourceSelectScales
section SourceSelectKit
namespace Bounty.Regular82
namespace Selection
open Finset
open Real (exp log exp_pos)
open scoped Classical
noncomputable section
variable {X M P Q : Type} [Fintype X] [Fintype P] [Nonempty P]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure PacketKit (adj : X → P → Prop) (block : X → M) (tag : P → Q)
    (d p : ℕ) (δ D κ C hit repeatCost : ℝ) where
  L : Type
  S : Type
  J : L → Type
  [fl : Fintype L]
  [fs : Fintype S]
  [fj : ∀ l, Fintype (J l)]
  π : Law L
  σ : L → Law S
  base : ∀ l, S → Law (J l → P)
  valid : OnePacket adj block tag d p δ D κ C hit repeatCost π σ base
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PacketKit.weaken {adj : X → P → Prop} {block : X → M} {tag : P → Q}
    {d p : ℕ} {δ D κ C hit repeatCost C' hit' repeatCost' : ℝ}
    (u : PacketKit adj block tag d p δ D κ C hit repeatCost)
    (hc : C ≤ C') (hh : hit ≤ hit') (hr : repeatCost ≤ repeatCost') :
    PacketKit adj block tag d p δ D κ C' hit' repeatCost' := by
  obtain ⟨L,S,J,π,σ,base,h⟩ := u
  exact ⟨L,S,J,π,σ,base,h.length,h.controlled,h.flat,h.fixed,
    fun l y => (h.density l y).trans (mul_le_mul_of_nonneg_right hc (Law.nonneg _ _)),h.mean,
    fun l q => (h.single l q).trans hh,fun l => (h.repeats l).trans hr⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_from_raw {I S : Type} [Fintype I] [Fintype S]
    {d p : ℕ} {δ D κ C a t : ℝ} {hd : 0 < δ} {hD : 0 < D}
    {adj : X → P → Prop} {block : X → M} {tag : P → Q} {z₀ : P}
    {π : Law S} {orig : S → I → P} {pick : S → Finset I} {base : S → Law (I → P)}
    (raw : Raw (Record.realData adj block tag z₀) (Law.uniform P) p d hd hD κ C
      π orig pick base)
    (hI : Fintype.card I = 2 * d) (hdlen : 0 < d) (hc : 0 ≤ C)
    (ht : 0 < t) (hm : (Fintype.card I + 1 : ℝ) * t ≤ κ) (hk : κ < 1)
    (ha : 0 ≤ a) (hcap : ∀ q, (Law.uniform P).prob (fun z => tag z = q) ≤ a) :
    Nonempty (PacketKit adj block tag d p δ D κ
      (C / t * (Fintype.card I : ℝ) ^ Fintype.card I)
      (2 * (Fintype.card I * (a / κ)) / t)
      (2 * (Fintype.card I * (Fintype.card I * (a / κ))) / t)) := by
  let J := fun l : Lengths π pick t => Fin l.val.val
  obtain ⟨ρ,σ,out,h⟩ := raw.finish hI hdlen hc ht hm hk ha hcap J (fun _ => Fintype.card_fin _)
  exact ⟨_,S,J,ρ,σ,out,h⟩
variable [Fintype M] [Fintype Q]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_criterion {I : Type} [Fintype I]
    (adj : X → P → Prop) (block : X → M) (tag : P → Q) {d p : ℕ}
    {δ D κ a t : ℝ} (hd : 0 < δ) (hD : 0 < D)
    (hI : Fintype.card I = 2 * d) (hdlen : 0 < d) (hk : 0 < κ) (hk' : 2 * κ < 1)
    (ht : 0 < t) (hm : (Fintype.card I + 1 : ℝ) * t ≤ κ)
    (ha : 0 ≤ a) (hcap : ∀ q, (Law.uniform P).prob (fun z => tag z = q) ≤ a)
    (n : ℕ) (hlen : n ≠ 0 → d + n * p ≤ Fintype.card I + p)
    (hmargin : κ ^ Fintype.card I / 2 +
      Fintype.card (Record.Data I X M Q) * budget δ D 1 ^ n +
      Fintype.card (Finset I) * (Fintype.card (Record.Data I X M Q) * δ) +
      Fintype.card I * (Fintype.card I * (Fintype.card P : ℝ)⁻¹) ≤ κ ^ Fintype.card I) :
    Nonempty (PacketKit adj block tag d p δ D κ
      ((Fintype.card (Finset I) / (κ ^ Fintype.card I / 2)) / t *
        (Fintype.card I : ℝ) ^ Fintype.card I)
      (2 * (Fintype.card I * (a / κ)) / t)
      (2 * (Fintype.card I * (Fintype.card I * (a / κ))) / t)) := by
  let r := Record.realData (I := I) adj block tag (Classical.arbitrary P)
  obtain ⟨π,pick,base,hraw⟩ := raw_exists r (Law.uniform P) p d hd hD n hdlen hlen
    (show 0 ≤ (Fintype.card P : ℝ)⁻¹ by positivity) (fun _ => le_rfl) hk hk' hmargin
  exact packet_from_raw hraw hI hdlen (by positivity) ht hm (by linarith) ha hcap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem select_packet {I : Type} [Fintype I] (adj : X → P → Prop) (block : X → M) (tag : P → Q)
    {N d p : ℕ} {L A κ a t : ℝ}
    (hI : Fintype.card I = N) (hN : N = 2 * d) (hdlen : 0 < d) (hp : 0 < p)
    (hk : 0 < κ) (hk' : 2 * κ < 1) (ht : 0 < t) (hm : (N + 1 : ℝ) * t ≤ κ)
    (ha : 0 ≤ a) (hcap : ∀ q, (Law.uniform P).prob (fun z => tag z = q) ≤ a)
    (hL : 40 ≤ L) (hA : 0 ≤ A)
    (hrec : ((N:ℝ)+1) ^ Fintype.card X *
      ((Fintype.card X : ℝ)+1) ^ (N * Fintype.card M) * (Fintype.card Q : ℝ) ^ N ≤
      exp ((A + 1) * L))
    (hsets : (2 : ℝ)^N ≤ exp L)
    (hpoly : 2 * (log 2 + (A + 10) * L) ≤ exp (L / 32))
    (hdepth : A + 2 < (d : ℝ) / (32 * p))
    (hmass : exp (-(L / 4)) ≤ κ ^ N)
    (hpair : (N : ℝ) * N ≤ exp (L / 8))
    (hlabel : (Fintype.card P : ℝ)⁻¹ ≤ exp (-(L / 2))) :
    Nonempty (PacketKit adj block tag d p (exp (-((A + 10) * L))) (exp (L / 16)) κ
      ((2 ^ N / (κ ^ N / 2)) / t * (N : ℝ) ^ N)
      (2 * (N * (a / κ)) / t) (2 * (N * (N * (a / κ))) / t)) := by
  have hr : (Fintype.card (Record.Data I X M Q) : ℝ) ≤ exp ((A + 1) * L) := by
    rw [Record.card_data,hI]
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hrec
  obtain ⟨hn,hmn⟩ := deletion_depth hp hdepth
  have hbudget := compression_margin hL hA (by positivity) (by positivity) hr hsets
    hpoly hmn hmass hpair hlabel
  have hout := packet_criterion (I := I) adj block tag (p := p)
    (exp_pos (-((A + 10) * L))) (exp_pos (L / 16)) (hI.trans hN)
    hdlen hk hk' ht (by rw [hI]; exact hm) ha hcap ⌈(d : ℝ) / p⌉₊ (by rw [hI,hN]; exact hn)
    (by simpa only [Fintype.card_finset,hI,Nat.cast_pow,Nat.cast_ofNat]
      using hbudget)
  simpa only [Fintype.card_finset,hI,Nat.cast_pow,Nat.cast_ofNat] using hout
end
end Selection
end Bounty.Regular82
end SourceSelectKit
section SourceAffineSelectionScale
namespace Bounty.Regular82.DirectScale
open Real Filter
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure SelectionWindow (A L ε : ℝ) (H J Q : ℕ) : Prop where
  large : 40 ≤ L
  record : ∀ {N k j q : ℕ}, N ≤ H → k ≤ original A L → j ≤ J → 0 < q → q ≤ Q →
    ((N : ℝ) + 1) ^ k * ((k : ℝ) + 1) ^ (N * j) * (q : ℝ) ^ N ≤
      exp ((A * log (N + 1 : ℝ) + 1) * L)
  poly : ∀ {N : ℕ}, N ≤ H →
    2 * (log 2 + (A * log (N + 1 : ℝ) + 10) * L) ≤ exp (L / 32)
  mass : ∀ {N : ℕ}, N ≤ H → exp (-(L / 4)) ≤ (ε/100) ^ N
  pair : ∀ {N : ℕ}, N ≤ H → (N : ℝ) * N ≤ exp (L / 8)
  sets : ∀ {N : ℕ}, N ≤ H → (2:ℝ)^N ≤ exp L
variable {A L ε : ℝ} {H J Q : ℝ → ℕ} {e : ℝ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selection_record (ha : 0 < A) (hh : Small H) (hj : Small J) (hq : Small Q) :
    ∀ᶠ L in atTop, ∀ {N k j q : ℕ}, N ≤ H L → k ≤ original A L → j ≤ J L →
    0 < q → q ≤ Q L →
    ((N : ℝ) + 1) ^ k * ((k : ℝ) + 1) ^ (N * j) * (q : ℝ) ^ N ≤
      exp ((A * log (N + 1 : ℝ) + 1) * L) := by
  have hlog : Tiny (fun L => log ((original A L:ℝ) + 1)) := by
    simpa only [Nat.cast_one, one_mul, add_comm] using log_message_tiny ha (Small.const 1)
  have ht := (hh.tiny.add ((hh.tiny.mul hj.tiny).mul hlog)).add (hh.tiny.mul hq.tiny)
  filter_upwards [ht 1 one_pos, eventually_ge_atTop (0:ℝ)] with L ht hL
  intro N k j q hn hk hj' hq' hq''
  apply Selection.record_scale hq'
  · have hk' : (k:ℝ) ≤ original A L := by exact_mod_cast hk
    exact hk'.trans (Nat.ceil_lt_add_one (mul_nonneg ha.le hL)).le
  have h₁ : log (N + 1 : ℝ) ≤ H L := by
    have h : (N:ℝ) ≤ H L := by exact_mod_cast hn
    linarith only [h, Real.log_le_sub_one_of_pos (show 0 < (N:ℝ) + 1 by positivity)]
  have h₂ : log (k + 1 : ℝ) ≤ log ((original A L : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by gcongr)
  have h₃ : log (q:ℝ) ≤ Q L := by
    have h : (q:ℝ) ≤ Q L := by exact_mod_cast hq''
    linarith only [h, Real.log_le_sub_one_of_pos (show 0 < (q:ℝ) by positivity)]
  have hk₀ : 0 ≤ log (k + 1 : ℝ) := Real.log_nonneg (by simp)
  have hq₀ : 0 ≤ log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hq')
  rw [Real.rpow_one] at ht
  exact (add_le_add (add_le_add h₁
    (mul_le_mul (by gcongr) h₂ hk₀ (by positivity)))
      (mul_le_mul (by exact_mod_cast hn) h₃ hq₀ (by positivity))).trans ht.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selection_poly (ha : 0 < A) :
    ∀ᶠ L in atTop, ∀ {N : ℕ}, (N:ℝ) ≤ L →
      2 * (log 2 + (A * log (N + 1 : ℝ) + 10) * L) ≤ exp (L / 32) := by
  obtain ⟨x,hx⟩ := eventually_atTop.1 ((tendsto_exp_div_rpow_atTop 2).eventually
    (eventually_ge_atTop (2 * (A+11) * 32^2)))
  filter_upwards [eventually_ge_atTop (32*x), eventually_ge_atTop (1:ℝ)] with L hL h1
  intro N hn
  have hL' : 0 < L := by linarith
  have h₂ := hx (L/32) (by linarith)
  rw [Real.rpow_two, le_div_iff₀ (by positivity)] at h₂
  have hlog : log (N + 1 : ℝ) ≤ L := by
    linarith only [hn, Real.log_le_sub_one_of_pos (show 0 < (N:ℝ)+1 by positivity)]
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog ha.le) hL'.le
  have h₄ := mul_le_mul_of_nonneg_right h1 hL'.le
  linarith only [h₂,h₃,h₄,h1,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selection_mass {N M : ℕ} (hn : N ≤ M) (he : 0 < ε)
    (h : 400 * M * ε⁻¹ ≤ L) : exp (-(L / 4)) ≤ (ε/100) ^ N := by
  have hε : 0 < ε/100 := by positivity
  have hk : -log (ε/100) ≤ 100*ε⁻¹ := by
    rw [← Real.log_inv, inv_div, div_eq_mul_inv]
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 100*ε⁻¹ by positivity)]
  have hn' : (N:ℝ) ≤ M := by exact_mod_cast hn
  apply (Real.log_le_log_iff (exp_pos _) (pow_pos hε N)).mp
  rw [Real.log_exp,Real.log_pow]
  linarith only [h,mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) N),
    mul_le_mul_of_nonneg_right hn' (inv_nonneg.mpr he.le)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selection_window (ha : 0 < A) (hh : Small H) (hj : Small J) (hq : Small Q)
    (he : Tiny (fun L => (e L)⁻¹)) :
    ∀ᶠ L in atTop, 0 < e L → e L ≤ 1 → SelectionWindow A L (e L) (H L) (J L) (Q L) := by
  have hm := ((Tiny.const (show (0:ℝ) ≤ 400 by norm_num)).mul hh.tiny).mul he
  have hp := (Tiny.const (show (0:ℝ) ≤ 8 by norm_num)).mul (hh.tiny.mul hh.tiny)
  filter_upwards [eventually_ge_atTop (40:ℝ), selection_record ha hh hj hq,
    selection_poly ha, hh.tiny 1 one_pos, hm 1 one_pos, hp 1 one_pos]
    with L hL hrec hpoly hh' hm' hp'
  intro he' _
  rw [Real.rpow_one] at hh' hm' hp'
  have hn {N : ℕ} (h : N ≤ H L) : (N:ℝ) ≤ L :=
    (show (N:ℝ) ≤ H L by exact_mod_cast h).trans hh'.2
  refine ⟨hL,hrec,fun h => hpoly (hn h),fun h => selection_mass h he' hm'.2,?_,?_⟩
  · intro N h
    have hN : (N:ℝ)*N ≤ (H L:ℝ)*H L := by gcongr
    linarith only [hN,hp'.2,Real.add_one_le_exp (L/8)]
  intro N h
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  have hl : log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hl).trans (hn h)
end
end Bounty.Regular82.DirectScale
end SourceAffineSelectionScale
section SourceSelectDirect
namespace Bounty.Regular82
namespace Selection
open Finset
open Real (exp log)
open scoped Classical
noncomputable section
variable {X M P Q : Type} [Fintype X] [Fintype P] [Nonempty P]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PacketKit.lower {adj : X → P → Prop} {block : X → M} {tag : P → Q}
    {d p : ℕ} {δ δ' D κ C hit cost : ℝ}
    (u : PacketKit adj block tag d p δ D κ C hit cost)
    (hd : 0 < δ') (h : δ' ≤ δ) :
    PacketKit adj block tag d p δ' D κ C hit cost := by
  obtain ⟨L,S,J,π,σ,base,q⟩ := u
  refine ⟨L,S,J,π,σ,base,q.length,?_,q.flat,q.fixed,q.density,q.mean,q.single,q.repeats⟩
  intro l s hs
  have hc := q.controlled l s hs
  exact ⟨hc.1,fun E => (hc.2 E).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left zero_le_one hd h) (Law.prob_nonneg _ _))⟩
variable [Fintype M] [Fintype Q]
open DirectScale
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem select_direct (adj : X → P → Prop) (block : X → M) (tag : P → Q)
    {A L ε a : ℝ} {H J Qmax d p : ℕ}
    (hw : SelectionWindow A L ε H J Qmax)
    (hA : 0 < A) (he : 0 < ε) (he' : ε ≤ 1)
    (hx : Fintype.card X ≤ original A L) (hj : Fintype.card M ≤ J)
    (hq : Fintype.card Q ≤ Qmax)
    (hP : (Fintype.card P : ℝ)⁻¹ ≤ exp (-(L/2)))
    (ha : 0 ≤ a) (hcap : ∀ q, (Law.uniform P).prob (fun z => tag z = q) ≤ a)
    (hd : 0 < d) (hp : 0 < p) (hH : 2 * d ≤ H)
    (hdepth : A * log (((2 * d : ℕ) : ℝ) + 1) + 2 < (d : ℝ) / (32 * p)) :
    Nonempty (PacketKit adj block tag d p
      (exp (-(((A+4) * log (((2*d : ℕ) : ℝ) + 1) + 10) * L))) (exp (L/16))
      (ε/100) (densityCap H ε) (tagFactor H ε * a) (tagFactor H ε * a)) := by
  let N := 2 * d
  let κ := ε / 100
  let t := κ / ((N:ℝ) + 1)
  have hn : 0 < N := by unfold N; omega
  have hk : 0 < κ := by unfold κ; positivity
  have ht : 0 < t := by unfold t; positivity
  have hm : ((N : ℝ) + 1) * t ≤ κ := by
    unfold t
    rw [mul_div_cancel₀ _ (by positivity)]
  have hq' : 0 < Fintype.card Q :=
    Fintype.card_pos_iff.mpr ⟨tag (Classical.arbitrary P)⟩
  have hl : 0 ≤ log ((N : ℝ) + 1) := Real.log_nonneg (by simp)
  obtain ⟨u⟩ := select_packet (I := Fin N) adj block tag (Fintype.card_fin N) rfl
    hd hp hk (by unfold κ; linarith) ht hm ha hcap hw.large
    (mul_nonneg hA.le hl) (hw.record hH hx hj hq' hq) (hw.sets hH)
    (hw.poly hH) hdepth (hw.mass hH) (hw.pair hH) hP
  obtain ⟨hc₁,hc₂⟩ := tagFactor_cost hn hH he ha
  let v := u.weaken (densityCap_bound hn hH he) hc₁ hc₂
  refine ⟨v.lower (Real.exp_pos _) ?_⟩
  rw [Real.exp_le_exp,neg_le_neg_iff]
  have hL : 0 ≤ L := by linarith [hw.large]
  apply mul_le_mul_of_nonneg_right _ hL
  change A * log ((N : ℝ) + 1) + 10 ≤ (A+4) * log ((N : ℝ) + 1) + 10
  linarith
end
end Selection
end Bounty.Regular82
end SourceSelectDirect
section SourceAffineSelectionBounds
namespace Bounty.Regular82.DirectScale
open Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selection_polynomial {H : ℕ} {y ε : ℝ} (hy : (H:ℝ)+1 ≤ y)
    (he : ε⁻¹ ≤ y) (he' : 0 < ε) :
    2 * densityCap H ε ^ H ≤ exp (104 * y^3) ∧ tagFactor H ε ≤ 20000 * y^5 := by
  have hy' : 1 ≤ y := le_trans (by simp) hy
  have hy0 : 0 < y := one_pos.trans_le hy'
  have hH : (H:ℝ) ≤ y := le_trans (le_add_of_nonneg_right zero_le_one) hy
  constructor
  · unfold densityCap
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_exp]
    have h₂ : 2 + 100 * ε⁻¹ ≤ 102 * y := by linarith only [he,hy']
    have h₃ : log 2 ≤ y^3 := le_trans
      (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
      (one_le_pow₀ hy')
    calc
      _ ≤ y^3 + y * (y * (102*y) + y^2) := by gcongr
      _ = _ := by ring
  unfold tagFactor
  calc
    _ ≤ 2*y^2*y*(100*y)^2 := by gcongr
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_inv {n s : ℕ} {τ : ℝ} (hn : 1 < n) (hτ : τ ≤ 1)
    (hs : (n:ℝ)^(1-τ/256) ≤ (s:ℝ)) :
    (s:ℝ)⁻¹ ≤ exp (-(log n/2)) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hr := Real.log_pos hn'
  rw [Real.rpow_def_of_pos (one_pos.trans hn')] at hs
  rw [Real.exp_neg]
  have h : log n / 2 ≤ log n * (1-τ/256) := by
    linarith [mul_le_mul_of_nonneg_left hτ hr.le]
  exact (inv_le_inv₀ ((exp_pos _).trans_le hs) (exp_pos _)).mpr
    ((Real.exp_le_exp.mpr h).trans hs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_delta (A L : ℝ) (d : ℕ) :
    exp (-(((A+4) * log (((2*d : ℕ) : ℝ) + 1) + 10) * L)) =
    exp (-((packetB A d - 1) * L)) := by
  unfold packetB
  push_cast
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_delta_inv (A : ℝ) (d : ℕ) {n : ℕ} (hn : 1 < n) :
    1 / exp (-(((A+4) * log (((2*d : ℕ) : ℝ) + 1) + 10) * log n)) =
      (n:ℝ)^(packetB A d - 1) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [packet_delta, Real.exp_neg, one_div, inv_inv, Real.rpow_def_of_pos hn', mul_comm]
end
end Bounty.Regular82.DirectScale
namespace Bounty.Regular82.Residue
open Real DirectScale
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TypeChoice.Eligible.select_bounds {s : TypeChoice} {A ρ σ M : ℝ}
    {τ : ℕ → ℝ} {d₀ n : ℕ} (h : s.Eligible A ρ σ M τ d₀ n) (i : Option (FixedKind s.Q)) :
    let d := s.d (log n) i
    0 < d ∧ 0 < priority d ∧ 2*d ≤ s.H (log n) ∧
      A * log (((2*d:ℕ):ℝ)+1) + 2 < (d:ℝ)/(32*priority d) := by
  intro d
  refine ⟨h.params.hpos i, (h.scale i).priority_bounds.1, ?_, ?_⟩
  · have hv := h.params.hmax i
    have hD := h.params.hD
    have hN := h.params.hpos none
    have hp : 1 ≤ copies s.D (s.d (log n) none) := by
      unfold copies
      exact Nat.mul_pos hD (pow_pos hN 5)
    unfold TypeChoice.H DirectScale.length
    apply le_trans _ (Nat.le_mul_of_pos_right _ hp)
    unfold d
    omega
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using (h.scale i).count
end
end Bounty.Regular82.Residue
end SourceAffineSelectionBounds
section SourceSelectEligible
namespace Bounty.Regular82
namespace Selection
open DirectScale Residue
open Real (log exp)
open scoped Classical
noncomputable section
variable {X M P Q : Type} [Fintype X] [Fintype M] [Fintype P] [Fintype Q] [Nonempty P]
    {s : TypeChoice} {A ρ σ B ε a : ℝ} {τ : ℕ → ℝ} {d₀ n J Qmax : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Kits (s : TypeChoice) (n : ℕ) (A ε a : ℝ)
    (adj : X → P → Prop) (block : X → M) (tag : P → Q) :=
  ∀ i : Option (FixedKind s.Q), PacketKit adj block tag (s.d (log n) i)
    (priority (s.d (log n) i))
    (1 / exp ((packetB A (s.d (log n) i) - 1) * log n))
    (exp (log n / 16)) (ε / 100) (densityCap (s.H (log n)) ε)
    (tagFactor (s.H (log n)) ε * a) (tagFactor (s.H (log n)) ε * a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem select_eligible (adj : X → P → Prop) (block : X → M) (tag : P → Q)
    (hs : s.Eligible A ρ σ B τ d₀ n)
    (hw : SelectionWindow A (log n) ε (s.H (log n)) J Qmax)
    (hn : 1 < n) (hτ : τ n ≤ 1) (hA : 0 < A) (he : 0 < ε) (he' : ε ≤ 1)
    (hx : Fintype.card X ≤ original A (log n)) (hj : Fintype.card M ≤ J)
    (hq : Fintype.card Q ≤ Qmax)
    (hP : (n : ℝ) ^ (1 - τ n / 256) ≤ (Fintype.card P : ℝ))
    (ha : 0 ≤ a) (hcap : ∀ q, (Law.uniform P).prob (fun z => tag z = q) ≤ a) :
    Nonempty (Kits s n A ε a adj block tag) := by
  refine ⟨fun i => Classical.choice ?_⟩
  obtain ⟨hd,hp,hH,hdepth⟩ := hs.select_bounds i
  have h := select_direct adj block tag hw hA he he' hx hj hq
    (sender_inv hn hτ hP) ha hcap hd hp hH hdepth
  rw [packet_delta, Real.exp_neg,← one_div] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem select_untagged (adj : X → P → Prop) (block : X → M)
    (hs : s.Eligible A ρ σ B τ d₀ n)
    (hw : SelectionWindow A (log n) ε (s.H (log n)) J Qmax)
    (hn : 1 < n) (hτ : τ n ≤ 1) (hA : 0 < A) (he : 0 < ε) (he' : ε ≤ 1)
    (hx : Fintype.card X ≤ original A (log n)) (hj : Fintype.card M ≤ J)
    (hq : 1 ≤ Qmax)
    (hP : (n : ℝ) ^ (1 - τ n / 256) ≤ (Fintype.card P : ℝ)) :
    Nonempty (Kits s n A ε 1 adj block (fun _ => ())) :=
  select_eligible adj block _ hs hw hn hτ hA he he' hx hj (by simpa using hq) hP
    zero_le_one (fun _ => Law.prob_le_one _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem select_tagged (adj : X → P → Prop) (block : X → M) (tag : P → Q)
    (hs : s.Eligible A ρ σ B τ d₀ n)
    (hw : SelectionWindow A (log n) ε (s.H (log n)) J Qmax)
    (hn : 1 < n) (hτ : τ n ≤ 1) (hA : 0 < A) (he : 0 < ε) (he' : ε ≤ 1)
    (hx : Fintype.card X ≤ original A (log n)) (hj : Fintype.card M ≤ J)
    (hq : Fintype.card Q ≤ Qmax)
    (hP : (n : ℝ) ^ (1 - τ n / 256) ≤ (Fintype.card P : ℝ))
    (uniform : ∀ q, (Finset.univ.filter fun x => tag x = q).card * Fintype.card Q =
      Fintype.card P) :
    Nonempty (Kits s n A ε (Fintype.card Q : ℝ)⁻¹ adj block tag) := by
  apply select_eligible adj block tag hs hw hn hτ hA he he' hx hj hq hP (by positivity)
  intro q
  have hq' : 0 < (Fintype.card Q : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨q⟩)
  rw [Law.prob_uniform,←one_div,div_le_div_iff₀ (by positivity) hq',one_mul]
  exact_mod_cast (uniform q).le
end
end Selection
end Bounty.Regular82
end SourceSelectEligible
section SourceSmallSpecBundle
namespace Bounty.Regular82.Selection.Spec
open DirectScale RoundReplay Residue Update
open Real (log exp)
open scoped Classical
noncomputable section
variable {X P M Q V Tags : Type} [Fintype X] [Fintype V] [Fintype P] [Nonempty P]
  {s : TypeChoice} {n d₀ N B Qsize : ℕ} {A ρ σ U ε p η : ℝ} {τ : ℕ → ℝ}
  {G : SimpleGraph V} {W : Set V} {φ : P ↪ V} {block : X → M}
  {tag : P → Q} {x : X → V} {labels : X → Law V} {ν : Law V}
  {pools : LabelPools N B Tags V} {u : Fin N}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem has_bundle (o : M) (he : s.Eligible A ρ σ U τ d₀ n)
    (kit : Kits s n A ε (tagRate Qsize (B ≤ u.val)) (edge G φ x) block tag)
    (hm : let H := s.H (log n)
          let b := tagFactor H ε * tagRate Qsize (B ≤ u.val)
          Margin (B ≤ u.val) H (densityCap H ε) b b ε (ε/100) η)
    (hφ : ∀ y, φ y ∈ W) (hp : exp ((1-τ n/256)*log n) ≤ Fintype.card P)
    (hν : (Law.uniform P).map φ = ν)
    (hclose : ∀ i y, 0 < (labels i).wt y → |ν.prob (G.Adj y) - p| ≤ η)
    (hin : ∀ t : Fin (s.H (log n)) → P, (B ≤ u.val → Function.Injective (tag ∘ t)) →
      InPool pools u (φ ∘ t)) :
    let H := s.H (log n)
    ∃ (Y : Type) (_ : Fintype Y) (ψ : Law Y) (d : Y → Bundle (Fin H) V)
        (r : Y → Fin H → M → ℤ) (v : Y → X → ℤ),
      Single G labels ν block o x p (2 * densityCap H ε ^ H) (ε * H)
        ψ (fun b => (d b).kernel) r v ∧
      ∀ b, 0 < ψ.wt b →
        ∃ (_ : Nonempty (d b).P) (kind : (d b).J → Option (FixedKind s.Q)) (D K : ℕ),
          (d b).Typed W n τ A s kind ∧
          (letI := (d b).index
           letI := (d b).slots
           Packet.Sized (d b).I (ρ/10) (d b).priority (d b).reserve (d b).tag (d b).order D K) ∧
          (d b).Inside pools u := by
  intro H
  let L := fun i => (kit i).L
  let S := fun i => (kit i).S
  let J : ∀ i, L i → Type := fun i => (kit i).J
  let _ : ∀ i, Fintype (L i) := fun i => (kit i).fl
  let _ : ∀ i, Fintype (S i) := fun i => (kit i).fs
  let _ : ∀ i l, Fintype (J i l) := fun i => (kit i).fj
  let π : ∀ i, Law (L i) := fun i => (kit i).π
  let σ' : ∀ i, L i → Law (S i) := fun i => (kit i).σ
  let μ : ∀ i l, S i → Law (J i l → P) := fun i => (kit i).base
  let δ := fun i => 1 / exp ((packetB A (s.d (log n) i) - 1) * log n)
  let pri := priority ∘ s.d (log n)
  let b := tagFactor H ε * tagRate Qsize (B ≤ u.val)
  have h (i) : OnePacket (edge G φ x) block tag (s.d (log n) i) (pri i) (δ i)
      (exp (log n/16)) (ε/100) (densityCap H ε) b b (π i) (σ' i) (μ i) := (kit i).valid
  have hl (i) (l : L i) : s.d (log n) i ≤ Fintype.card (J i l) ∧
      Fintype.card (J i l) ≤ 2 * s.d (log n) i := (h i).length l
  let R := copies s.D (s.d (log n) none)
  let c := Packet.fixedCopies J (s.d (log n)) none s.D
  obtain ⟨hf,hsized⟩ := he.params.layout J hl
  have hz : Fintype.card (Fin H) = s.H (log n) := Fintype.card_fin H
  have hf' : Fits J R c (Packet.fixedVolume J (s.d (log n)) none s.D)
      (Fintype.card (Fin H)) := by rw [hz]; exact hf
  let e := fun a => Classical.choice (layout hf' a)
  have hw (a : Lengths L) : Fintype.card (Index R c a) ≤ Fintype.card (Fin H) ∧
      ∀ k, 0 < Fintype.card (Slot J R c a k) ∧
        Fintype.card (Slot J R c a k) ≤ Fintype.card (Fin H) := by
    rw [hz]
    exact he.params.widths J hl a
  let _ : DecidableEq (FixedKind s.Q) := fun _ _ => Classical.propDecidable _
  let _ := indexDecidable (R := R) (copies := c)
  obtain ⟨ψ,hψ,hvalid⟩ := draw_single G φ x block labels ν o π σ' μ e h hf' hw
    (need := B ≤ u.val) (by rw [hz]; exact hm) he.params.hpos hν hclose
  let d : Draw R c S → Bundle (Fin H) V := fun y =>
    ⟨P,Index R c y.1,Slot J R c y.1,inferInstance,inferInstance,fun _ => inferInstance,
      φ,e y.1,packets μ y,
      fun k => pri k.1, fun k => radius A (s.d (log n) k.1), fun k => kindTag k.1,
      s.γ (log n),s.Q⟩
  refine ⟨Draw R c S,_,ψ,d,fun y => scores G φ x block (base μ e y),
    fun y => counts G φ x (base μ e y),?_,?_⟩
  · rw [hz] at hψ
    exact hψ
  intro y hy
  obtain ⟨hv,ht⟩ := hvalid y hy
  refine ⟨inferInstanceAs (Nonempty P), fun k => k.1,
    2*s.d (log n) none,DirectScale.reserve (ρ/10),?_,hsized y.1,?_⟩
  · refine ⟨(he.params.widths J hl y.1).1,hφ,hp,rfl,rfl,?_⟩
    intro k
    obtain ⟨hl₁,hl₂⟩ := hl k.1 (chosen y.1 k.1)
    refine ⟨hl₁,hl₂,rfl,rfl,rfl,(h k.1).flat _ _ (hv k),?_⟩
    have hc := (h k.1).controlled _ _ (hv k)
    unfold δ at hc
    rw [one_div,one_div,inv_inv] at hc
    exact hc
  · intro t ht'
    exact hin t (fun hn => ht hn t ht')
end
end Bounty.Regular82.Selection.Spec
end SourceSmallSpecBundle
section SourceUpdateEncode
namespace Bounty.Regular82.Control.Physical
open Selection RoundReplay Update DirectScale
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem assemble {X U Z V : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
    {N : ℕ} {G : SimpleGraph V} {lab : X → Law V} {ν : Fin N → Law V}
    {block : X → U} {owner : Fin N → U} {p F δ : ℝ}
    {ok : Fin N → Bundle Z V → Prop}
    (h : ∀ s x, ∃ (A : Type) (_ : Fintype A) (π : Law A) (d : A → Bundle Z V)
      (r : A → Z → U → ℤ) (v : A → X → ℤ),
      Spec.Single G lab (ν s) block (owner s) x p F δ π (fun b => (d b).kernel) r v ∧
      ∀ b, 0 < π.wt b → ok s (d b)) :
    ∃ (A : Type) (_ : Fintype A) (spec : (X → V) → Fin N → Law A)
      (d : Fin N → A → Bundle Z V) (r : Fin N → A → Z → U → ℤ)
      (v : Fin N → A → X → ℤ),
    Spec.Encoded G lab ν block owner p F δ spec (fun s b => (d s b).kernel) r v ∧
    ∀ s b, ok s (d s b) := by
  choose A hA π d r v hs ho using h
  let z := fun i => (lab i).atom
  let spec := fun x s => Spec.lifted π z s (Spec.mask block (owner s) z x)
  refine ⟨Spec.Code π, inferInstance, spec, Spec.decode π d, Spec.decode π r,
    Spec.decode π v, ?_, ?_⟩
  · exact Spec.encode z π (fun s x b => (d s x b).kernel) r v hs
  · exact fun s b => ho s (b s).1 (b s).2.val (b s).2.property
variable {V P : Type} [Fintype V] [Fintype P] {G : SimpleGraph V} {W : Set V}
  {n k H J Q R T E f : ℕ} {ρ τ F : ℝ}
  (a : Physical G W n k H J Q R T E f ρ τ P)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem encode {j : 0 < J} (h : ∀ s x, a.Local j F s x) :
    ∃ (A : Type) (_ : Fintype A) (spec : (Fin k → V) → Fin (T*J) → Law A)
      (d : Fin (T*J) → A → Bundle (Fin H) V)
      (r : Fin (T*J) → A → Fin H → Fin J → ℤ)
      (v : Fin (T*J) → A → Fin k → ℤ),
    Spec.Encoded G a.orig a.send (Schedule.cyclic j) (Schedule.cyclic j) a.p F
      (tolerance (ρ/100) J * H) spec (fun s b => (d s b).kernel) r v ∧
    ∀ s b, a.Offers j s (d s b) := by
  exact assemble (ok := a.Offers j) (G := G) (lab := a.orig) (ν := a.send)
    (block := Schedule.cyclic j) (owner := Schedule.cyclic j)
    (p := a.p) (F := F) (δ := tolerance (ρ/100) J * H) h
end
end Bounty.Regular82.Control.Physical
end SourceUpdateEncode
section SourcePath82Owner
namespace Bounty.Regular82
namespace Path82
namespace Owner
open Selection Finset
open scoped Classical
noncomputable section
variable {I G X Y Q : Type} [Fintype I] [Fintype G] [Fintype X] [Fintype Y] [Fintype Q]
  {A : I → Type} [∀ i, Fintype (A i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marginal (spec : G → Law X) (seed : G → Law Y) (g : G) (E : X → Prop) :
    (Law.product fun j => (spec j).paired (seed j)).prob (fun ω => E (ω g).1) =
      (spec g).prob E := by
  have h := Law.marginal (fun j => (spec j).paired (seed j)) g
    (fun z => if E z.1 then 1 else 0)
  change _ = ((spec g).paired (seed g)).prob (fun z => E z.1) at h
  rw [Law.prob_paired] at h
  refine h.trans ?_
  apply congrArg (spec g).mean
  funext x
  by_cases he : E x <;> simp [Law.prob,he,Law.mean_const]
variable (labels : ∀ i, Law (A i)) (spec : (∀ i, A i) → G → Law X)
  (seed : (∀ i, A i) → G → Law Y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one (i : I) (g : G) (E : (∀ i, A i) → X → Prop) {b : ℝ}
    (outside : ∀ x a, spec (Function.update x i a) g = spec x g)
    (marks : ∀ x u, (labels i).prob (fun a => E (Function.update x i a) u) ≤ b) :
    (Law.product labels).mean (fun x =>
      (Law.product fun j => (spec x j).paired (seed x j)).prob (fun ω => E x (ω g).1)) ≤ b := by
  simp only [marginal]
  rw [Law.resample_one labels i]
  apply Law.mean_le
  intro x
  simp only [outside, Law.prob]
  rw [Law.mean_comm]
  exact Law.mean_le _ (marks x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem all (coord : Q → I) (group : Q → G)
    (E : Q → (∀ i, A i) → X → Prop) {b : ℝ}
    (outside : ∀ q x a, spec (Function.update x (coord q) a) (group q) = spec x (group q))
    (marks : ∀ q x u, (labels (coord q)).prob
      (fun a => E q (Function.update x (coord q) a) u) ≤ b) :
    (Law.product labels).mean (fun x =>
      (Law.product fun j => (spec x j).paired (seed x j)).prob
        (fun ω => ∃ q, E q x (ω (group q)).1)) ≤ Fintype.card Q * b := by
  let f := fun q x => (Law.product (fun j => (spec x j).paired (seed x j))).prob
    (fun ω => E q x (ω (group q)).1)
  have h : (Law.product labels).mean (fun x => ∑ q, f q x) ≤ Fintype.card Q * b := by
    rw [Law.mean_sum]
    have hq : ∀ q, (Law.product labels).mean (f q) ≤ b :=
      fun q => one labels spec seed (coord q) (group q) (E q) (outside q) (marks q)
    simpa using sum_le_sum (s := univ) (fun q _ => hq q)
  refine le_trans ?_ h
  exact Law.mean_mono _ fun x => Law.prob_exists _
    (fun q (ω : G → X × Y) => E q x (ω (group q)).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem good_list {Ω : Type} [Fintype Ω] (μ : Law Ω) (good : Ω → Prop) (loss : Ω → ℝ)
    {g b v : ℝ} (hg : g ≤ μ.prob good) (hl : μ.mean loss ≤ b)
    (hn : ∀ x, 0 ≤ loss x) (hv : 0 ≤ v) (margin : b < g * v) :
    ∃ x, 0 < μ.wt x ∧ good x ∧ loss x < v := by
  by_contra! h
  have hm : μ.prob good * v ≤ μ.mean loss := by
    rw [Law.prob, ← Law.mean_mul]
    apply sum_le_sum
    intro x _
    rcases (μ.nonneg x).eq_or_lt with he | hp
    · rw [← he, zero_mul, zero_mul]
    apply mul_le_mul_of_nonneg_left _ hp.le
    by_cases hx : good x
    · simpa [hx] using h x hp hx
    · simpa [hx] using hn x
  exact (not_le_of_gt margin) ((mul_le_mul_of_nonneg_right hg hv).trans (hm.trans hl))
end
end Owner
end Path82
end Bounty.Regular82
end SourcePath82Owner
section SourceUpdateTrial
namespace Bounty.Regular82.Update
open scoped Classical
open Selection Path82 Path82.Controller
noncomputable section
variable {I M Q Z S V A Y : Type} {N B k : ℕ}
  [Fintype I] [Fintype M] [Fintype Q] [Fintype Z] [Nonempty Z] [Fintype V]
  [Fintype A] [Fintype Y] {X : I → Type} [∀ i, Fintype (X i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trial_of_laws (G : SimpleGraph V) (W : Set V)
    (labels : ∀ i, Law (X i))
    (spec : (∀ i, X i) → Fin N → Law A)
    (seed : (∀ i, X i) → Fin N → Law Y)
    (good : (∀ i, X i) → Prop)
    (schedule : (∀ i, X i) → (Fin N → A) → Prop)
    (msg : (∀ i, X i) → (Fin N → A) → M)
    (p : (∀ i, X i) → Replay N V Z S M A Y)
    (base : (∀ i, X i) → Fin N → A → Law (Z → V))
    (refLaw : (∀ i, X i) → Fin N → Z → Law V)
    (coord : Q → I) (group : Q → Fin N) (owner : Q → (∀ i, X i) → A → Prop)
    {g u b r C D : ℝ}
    (hg : g ≤ (Law.product labels).prob good)
    (hs : ∀ x, 0 < (Law.product labels).wt x → good x →
      u ≤ tapeProb (spec x) (seed x) (fun ω => schedule x (fun i => (ω i).1)))
    (outside : ∀ q x a, spec (Function.update x (coord q) a) (group q) = spec x (group q))
    (marks : ∀ q x v, (labels (coord q)).prob
      (fun a => owner q (Function.update x (coord q) a) v) ≤ r)
    (bounds : ∀ x, 0 < (Law.product labels).wt x → good x →
      (p x).machine.Bounds B (p x).failure (spec x) (seed x) (base x) (refLaw x) C D b)
    (hu : cost N B M Z C D b ≤ u)
    (margin : Fintype.card Q * r < g * (u - cost N B M Z C D b))
    (produce : ∀ x, 0 < (Law.product labels).wt x → good x →
      ∀ ω : Fin N → A × Y, (∀ i, 0 < (spec x i).wt (ω i).1 ∧ 0 < (seed x i).wt (ω i).2) →
      schedule x (fun i => (ω i).1) → (∀ q, ¬ owner q x (ω (group q)).1) →
      (p x).Equipped (msg x (fun i => (ω i).1)) ω G W k B) :
    Trial G W k := by
  let fail := fun x (ω : Fin N → A × Y) => ∃ q, owner q x (ω (group q)).1
  let loss := fun x => tapeProb (spec x) (seed x) (fail x)
  have ha : (Law.product labels).mean loss ≤ Fintype.card Q * r :=
    Owner.all labels spec seed coord group owner outside marks
  have hn : ∀ x, 0 ≤ loss x := by
    intro x
    let : DecidableEq (Fin N) := fun a b => Classical.propDecidable (a = b)
    exact Law.prob_nonneg (tape (spec x) (seed x)) (fail x)
  obtain ⟨x,hx,hgood,hsmall⟩ := Owner.good_list _ good loss hg ha hn
    (sub_nonneg.mpr hu) margin
  refine ⟨N,B,Z,S,M,A,Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    p x,spec x,seed x,base x,refLaw x,fun ω => msg x (fun i => (ω i).1),
    fun ω => schedule x (fun i => (ω i).1),fail x,u,loss x,C,D,b,
    bounds x hx hgood,hs x hx hgood,le_rfl,lt_sub_iff_add_lt.mp hsmall,?_⟩
  intro ω hω hs' hf
  exact produce x hx hgood ω hω hs' (fun q hq => hf ⟨q,hq⟩)
end
end Bounty.Regular82.Update
end SourceUpdateTrial
section SourcePath82Choose
namespace Bounty.Regular82
namespace Path82
open Selection Controller Finset
open scoped Classical
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def scheduleProb {G : Type} [Fintype G] (spec : G → Law X) (E : (G → X) → Prop) :=
  (Law.product spec).prob E
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tape_schedule {G : Type} [Fintype G] (spec : G → Law X) (seed : G → Law Y)
    (E : (G → X) → Prop) :
    (tape spec seed).prob (fun ω => E (fun i => (ω i).1)) = (Law.product spec).prob E := by
  have h : (tape spec seed).prob (fun ω => E (fun i => (ω i).1)) =
      ((Law.product spec).paired (Law.product seed)).prob (fun z => E z.1) := by
    apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow G (fun _ => X) (fun _ => Y))
    intro ω
    simp only [tape,Law.product,Law.paired,prod_mul_distrib]
    rfl
  rw [h,Law.prob_paired]
  apply congrArg (Law.product spec).mean
  funext x
  by_cases he : E x <;> simp [Law.prob,he,Law.mean_const]
variable {I M Q H S V : Type} {N B : ℕ}
  [Fintype I] [Fintype M] [Fintype Q] [Fintype H] [Fintype V]
  {A : I → Type} [∀ i, Fintype (A i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_path
    (labels : ∀ i, Law (A i))
    (spec : (∀ i, A i) → Fin N → Law X)
    (seed : (∀ i, A i) → Fin N → Law Y)
    (good : (∀ i, A i) → Prop)
    (schedule : (∀ i, A i) → (Fin N → X) → Prop)
    (msg : (∀ i, A i) → (Fin N → X) → M)
    (p : (∀ i, A i) → Controller N M X Y S (H → V))
    (test : (∀ i, A i) → Fin N → Fin N → S → X → H → (H → V) → Prop)
    (base : (∀ i, A i) → Fin N → X → Law (H → V))
    (refLaw : (∀ i, A i) → Fin N → H → Law V)
    (coord : Q → I) (group : Q → Fin N) (owner : Q → (∀ i, A i) → X → Prop)
    {g u b r C D : ℝ}
    (hg : g ≤ (Law.product labels).prob good)
    (hs : ∀ x, good x → u ≤ scheduleProb (spec x) (schedule x))
    (outside : ∀ q x a, spec (Function.update x (coord q) a) (group q) = spec x (group q))
    (marks : ∀ q x v, (labels (coord q)).prob
      (fun a => owner q (Function.update x (coord q) a) v) ≤ r)
    (bounds : ∀ x, good x →
      (p x).Bounds B (test x) (spec x) (seed x) (base x) (refLaw x) C D b)
    (hu : cost N B M H C D b ≤ u)
    (margin : Fintype.card Q * r < g * (u - cost N B M H C D b)) :
    ∃ x, ∃ ω : Fin N → X × Y, 0 < (Law.product labels).wt x ∧ good x ∧
      (∀ i, 0 < (spec x i).wt (ω i).1 ∧ 0 < (seed x i).wt (ω i).2) ∧
      schedule x (fun i => (ω i).1) ∧ (∀ q, ¬ owner q x (ω (group q)).1) ∧
      (p x).Passes B (test x) (msg x (fun i => (ω i).1)) ω := by
  let : DecidableEq (Fin N) := fun a b => Classical.propDecidable (a = b)
  let fail := fun x (ω : Fin N → X × Y) => ∃ q, owner q x (ω (group q)).1
  let a := fun x => tapeProb (spec x) (seed x) (fail x)
  have ha : (Law.product labels).mean a ≤ Fintype.card Q * r :=
    Owner.all labels spec seed coord group owner outside marks
  obtain ⟨x,hx,hgood,hsmall⟩ := Owner.good_list _ good a hg ha
    (fun x => Law.prob_nonneg (tape (spec x) (seed x)) (fail x)) (sub_nonneg.mpr hu) margin
  have hs' : u ≤ tapeProb (spec x) (seed x) (fun ω => schedule x (fun i => (ω i).1)) :=
    (hs x hgood).trans_eq (tape_schedule (spec x) (seed x) (schedule x)).symm
  obtain ⟨ω,hω,hsch,ho,hp⟩ := (bounds x hgood).survival
    (fun ω => msg x (fun i => (ω i).1)) _ (fail x) hs' (le_refl (a x))
    (lt_sub_iff_add_lt.mp hsmall)
  exact ⟨x,ω,hx,hgood,hω,hsch,fun q hq => ho ⟨q,hq⟩,hp⟩
end
end Path82
end Bounty.Regular82
end SourcePath82Choose
section SourceUpdateEngine
namespace Bounty.Regular82.Update
open scoped Classical
open Selection Path82 Path82.Controller RoundReplay
noncomputable section
variable {V X Z M A : Type} [Fintype V] [Fintype X] [Fintype Z] [Nonempty Z]
  [Fintype M] [Fintype A] {N B P k : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Prepared (d : Engine N B P X V Z M A) (W : Set V) (k : ℕ)
    (msg : M) (α : Fin N → A) (base : Fin N → A → Law (Z → V)) (C : ℝ) : Prop :=
  ∃ (T J : Type) (_ : Fintype J) (color : T → Bool) (g m E : ℕ)
      (bank : Control.Bank T J color g m E) (a : J × Control.Variant ↪ V)
      (full : X → Bool) (D : ℤ) (p : Plan N B P Z) (r : Fin N → X → ℤ),
    d.plan msg = some p ∧
    (∀ i : Fin N, i.val < B → ∀ v : Fin N → X → ℤ,
      (∀ j ≤ i, d.record j (α j) = v j) → r i = d.row msg v i) ∧
    Profile d.G W k d.x p r d.L bank a full D ∧
    d.L 0 d.start.labels ∧
    ∀ (i : Fin N) w, d.L i.val w →
      (∀ j : Fin N, j.val < B → j < i → ∀ z, ¬d.test j i w (α i) z (w j)) →
      d.Available p r i w (α i) (base i (α i)) C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Prepared.apply {d : Engine N B P X V Z M A} {W : Set V} {msg : M}
    {ω : Fin N → A × Seed A Z V} {base : Fin N → A → Law (Z → V)} {C : ℝ}
    (h : Prepared d W k msg (fun i => (ω i).1) base C)
    (hy : ∀ i, 0 < (Engine.seeds base C i).wt (ω i).2) :
    d.replay.Equipped msg ω d.G W k B := by
  obtain ⟨T,J,ij,color,g,m,E,bank,a,full,D,p,r,hp,hr,hprof,hinit,hav⟩ := h
  exact d.equipped hp hr hprof hy hinit hav
variable {I Q : Type} [Fintype I] [Fintype Q] {O : I → Type} [∀ i, Fintype (O i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trial_of_engines (G : SimpleGraph V) (W : Set V)
    (labels : ∀ i, Law (O i))
    (spec : (∀ i, O i) → Fin N → Law A)
    (good : (∀ i, O i) → Prop)
    (schedule : (∀ i, O i) → (Fin N → A) → Prop)
    (msg : (∀ i, O i) → (Fin N → A) → M)
    (d : (∀ i, O i) → Engine N B P X V Z M A)
    (hG : ∀ x, (d x).G = G)
    (base : (∀ i, O i) → Fin N → A → Law (Z → V))
    (refLaw : (∀ i, O i) → Fin N → Z → Law V)
    (coord : Q → I) (group : Q → Fin N) (owner : Q → (∀ i, O i) → A → Prop)
    {g u b r C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hg : g ≤ (Law.product labels).prob good)
    (hs : ∀ x, 0 < (Law.product labels).wt x → good x →
      u ≤ scheduleProb (spec x) (schedule x))
    (outside : ∀ q x a, spec (Function.update x (coord q) a) (group q) = spec x (group q))
    (marks : ∀ q x v, (labels (coord q)).prob
      (fun a => owner q (Function.update x (coord q) a) v) ≤ r)
    (tested : ∀ x, 0 < (Law.product labels).wt x → good x →
      ∀ i j : Fin N, i.val < B → i < j → ∀ w α z t,
        (refLaw x i z).prob (fun v => (d x).test i j w α z (Function.update t z v)) ≤ b)
    (density : ∀ x, 0 < (Law.product labels).wt x → good x →
       ∀ i : Fin N, i.val < B → ∀ t, ((spec x i).bind (base x i)).wt t ≤
        D * (Law.product (refLaw x i)).wt t)
    (hu : cost N B M Z C D b ≤ u)
    (margin : Fintype.card Q * r < g * (u - cost N B M Z C D b))
    (produce : ∀ x, 0 < (Law.product labels).wt x → good x →
      ∀ α : Fin N → A, (∀ i, 0 < (spec x i).wt (α i)) →
      schedule x α → (∀ q, ¬ owner q x (α (group q))) →
      Prepared (d x) W k (msg x α) α (base x) C) :
    Trial G W k := by
  refine trial_of_laws G W labels spec (fun x => Engine.seeds (base x) C)
    good schedule msg (fun x => (d x).replay) base refLaw coord group owner
    hg ?_ outside marks ?_ hu margin ?_
  · intro x hx hgood
    exact (hs x hx hgood).trans_eq
      (tape_schedule (spec x) (Engine.seeds (base x) C) (schedule x)).symm
  · intro x hx hgood
    exact (d x).bounds _ _ _ hC hD (tested x hx hgood) (density x hx hgood)
  · intro x hx hgood ω hω hsch howner
    have h := produce x hx hgood (fun i => (ω i).1) (fun i => (hω i).1) hsch howner
    rw [← hG x]
    exact h.apply (ω := ω) (fun i => (hω i).2)
end
end Bounty.Regular82.Update
end SourceUpdateEngine
section SourceUpdateJoint
namespace Bounty.Regular82.Update
open Selection Path82 RoundReplay Finset
open scoped Classical
noncomputable section
variable {X U V Z M A Q : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Nonempty Z] [Fintype A] [Fintype Q] [Fintype M]
  {N B P T J : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Windows (Z : Type) [Fintype Z] (block : X → U) (owner : Fin N → U)
    (tail : U → Finset ℕ) (T J m : ℕ) (a l δ u : ℝ) : Prop where
  pos : 0 < N
  cycles : N = T * J
  rotating : ∀ j, ∀ t < T, ∃ k < J, ∀ i < J, ∀ s : Fin N,
    s.val = t*J+i → (owner s = j ↔ i = k)
  rate : 0 < l
  step : 0 ≤ a
  magnitude : a ≤ Fintype.card Z
  growth : l * Fintype.card Z ≤ 1
  error : 0 ≤ δ
  contraction : J * ((l * Fintype.card Z)^2 + l*δ) ≤ (l*a)/6
  initial : l * (u + 1 + 1 + 2 * m) ≤ T * (l*a/6)
  originals : 0 < Fintype.card X
  rows : ∀ j, tail j ⊆ range N
  own : ∀ j, ∀ s : Fin N, s.val ∈ tail j → owner s = j
  enough : ∀ j, 2 * (Real.log (2000 * Fintype.card X) / l) + 1 ≤ (tail j).card
  share : ∀ j, (Fintype.card {i // block i = j} * (u + 1 + 1 + 2 * m) +
    N * (Fintype.card Z * u)) / Fintype.card {s // owner s = j} + 1 ≤
      (Fintype.card {i // block i = j} : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trial_of_schedule (G : SimpleGraph V) (W : Set V)
    (labels : X → Law V) (ν : Fin N → Law V)
    (block : X → U) (owner : Fin N → U) (ho : Function.Surjective owner)
    [∀ j, Nonempty {i // block i = j}]
    (full : X → Bool) (D : ℤ) (m : ℕ)
    (p u η a l δ : ℝ) (tail : U → Finset ℕ)
    (spec : (X → V) → Fin N → Law A) (base : Fin N → A → Law (Z → V))
    (R : Fin N → A → Z → U → ℤ) (v : Fin N → A → X → ℤ)
    (msg : (Fin N → A) → M) (d : (X → V) → Engine N B P X V Z M A)
    (hG : ∀ x, (d x).G = G)
    (coord : Q → X) (group : Q → Fin N) (fails : Q → (X → V) → A → Prop)
    (hwin : Windows Z block owner tail T J m a l δ u)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u)
    (hD : |(D : ℝ) - p * (Fintype.card X + N * (Fintype.card Z : ℝ))| ≤ 1)
    (hg : 1/2 ≤ (Law.product labels).prob
      (TagBound.GoodOriginal G (TagBound.blocks block) ν p u η))
    {C F L : ℝ} (hL : 16 ≤ L) (hN : (N : ℝ) ≤ L) (hM : (Fintype.card M : ℝ) ≤ L)
    (hH : (Fintype.card Z : ℝ) ≤ L) (hQ : (Fintype.card Q : ℝ) ≤ L ^ 2)
    (hC : 0 ≤ C) (hC' : C ≤ 2 * L) (hF : 0 ≤ F) (hF' : F ≤ L)
    (hcost : 1 / 2 ≤ 1 - N * (F * (Fintype.card Z * η)) - 13 / 1000)
    (outside : ∀ q x y, spec (Function.update x (coord q) y) (group q) = spec x (group q))
    (marks : ∀ q x α, (labels (coord q)).prob
      (fun y => fails q (Function.update x (coord q) y) α) ≤ 1 / L ^ 50)
    (tested : ∀ x, 0 < (Law.product labels).wt x →
      TagBound.GoodOriginal G (TagBound.blocks block) ν p u η x →
      ∀ i j : Fin N, i.val < B → i < j → ∀ w α z t,
        (ν i).prob (fun y => (d x).test i j w α z (Function.update t z y)) ≤ 1 / L ^ 50)
    (hv : ∀ s α i, block i ≠ owner s → 0 ≤ v s α i ∧ v s α i ≤ Fintype.card Z)
    (laws : ∀ x, 0 < (Law.product labels).wt x →
      TagBound.GoodOriginal G (TagBound.blocks block) ν p u η x →
      (∀ s t, ((spec x s).bind (base s)).wt t ≤ F * (Law.product fun _ : Z => ν s).wt t) ∧
      (∀ s α, 0 < (spec x s).wt α → ∀ t, 0 < (base s α).wt t →
        TagBound.Recorded G x block (owner s) t (R s α) (v s α)) ∧
      ∀ s i, block i ≠ owner s → |((spec x s).bind (base s)).mean
        (fun t => (Update.count G (x i) t : ℝ)) - p * Fintype.card Z| ≤ δ)
    (produce : ∀ x, 0 < (Law.product labels).wt x →
      TagBound.GoodOriginal G (TagBound.blocks block) ν p u η x →
      ∀ α : Fin N → A, (∀ i, 0 < (spec x i).wt (α i)) →
      TagBound.Scheduled G block owner ho x full D m p u a tail
        (fun s => R s (α s)) (fun s => v s (α s)) →
      (∀ q, ¬ fails q x (α (group q))) →
      Prepared (d x) W (Fintype.card X) (msg α) α base C) :
    Trial G W (Fintype.card X) := by
  have hl : 0 < L := by linarith
  have hsmall : 0 ≤ 1 / L ^ 50 := by positivity
  have hm := Controller.margin B hL hN hM hH hQ hC hC' hF hF' hsmall le_rfl
    (le_refl (1 / L ^ 50)) (le_refl (1/2 : ℝ)) hcost
  let sched := fun x (α : Fin N → A) => TagBound.Scheduled G block owner ho x full D m p u a tail
    (fun s => R s (α s)) (fun s => v s (α s))
  refine trial_of_engines G W labels spec (TagBound.GoodOriginal G (TagBound.blocks block) ν p u η)
    sched (fun _ => msg) d hG (fun _ => base) (fun _ i _ => ν i)
    coord group fails hC hF hg ?_ outside marks tested ?_ hm.1 hm.2 produce
  · intro x hx hgood
    obtain ⟨hd,hr,hmean⟩ := laws x hx hgood
    exact hgood.schedule (Ω := fun _ => A) (spec x) base R v ho full D m hp hu hD hF hd hr hv
      a l δ hmean hwin.pos hwin.cycles hwin.rotating hwin.rate hwin.step hwin.magnitude
      hwin.growth hwin.error hwin.contraction hwin.initial hwin.originals tail hwin.rows
      hwin.own hwin.enough hwin.share
  · intro x hx hgood i _ t
    exact (laws x hx hgood).1 i t
end
end Bounty.Regular82.Update
end SourceUpdateJoint
section SourceUpdateProgram
namespace Bounty.Regular82.RoundReplay.Program
open Selection Update Path82
open scoped Classical
noncomputable section
variable {X U V Z A Q : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Nonempty Z] [Fintype A] {N B P T J : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem check_card (d : Program N B P X U V Z A Q) :
    Fintype.card d.Check ≤ N * Fintype.card X := by
  apply Controller.owner_pairs (fun q : d.Check => q.1) (fun q => q.2.val)
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have he : i = j := congrArg Prod.fst h
  subst j
  have hx : x = y := Subtype.ext (congrArg Prod.snd h)
  rw [hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trial (d : Program N B P X U V Z A Q) (W : Set V)
    (labels : X → Law V) (ν : Fin N → Law V) (spec : (X → V) → Fin N → Law A)
    (u η l δ F L : ℝ) (tail : U → Finset ℕ)
    (hwin : Windows Z d.block d.owner tail T J d.m d.a l δ u)
    (hp : d.p ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u)
    (hD : |(d.D : ℝ) - d.p * (Fintype.card X + N * (Fintype.card Z : ℝ))| ≤ 1)
    (hg : 1/2 ≤ (Law.product labels).prob
      (TagBound.GoodOriginal d.G (TagBound.blocks d.block) ν d.p u η))
    (hL : Controller.ReplayBudget (Fintype.card X) L F) (hF : 0 ≤ F)
    (hN : N ≤ Fintype.card X) (hH : Fintype.card Z ≤ Fintype.card X)
    (hM : (1 + Fintype.card Z * (Fintype.card X : ℝ)) ^ (N * Fintype.card U) ≤ L)
    (hcost : 1 / 2 ≤ 1 - N * (F * (Fintype.card Z * η)) - 13 / 1000)
    (enc : Spec.Encoded d.G labels ν d.block d.owner d.p F δ spec d.base d.R d.record)
    (hown : ∀ (j : d.Check) α, d.Risk j.1 α (labels j.2.val) (1 / L ^ 50))
    (hprior : ∀ i s : Fin N, i.val < B → i < s → ∀ α, d.Risk s α (ν i) (1 / L ^ 50))
    (hproduce : letI := d.populated
      ∀ x, 0 < (Law.product labels).wt x →
        TagBound.GoodOriginal d.G (TagBound.blocks d.block) ν d.p u η x →
        ∀ α : Fin N → A, (∀ i, 0 < (spec x i).wt (α i)) →
        TagBound.Scheduled d.G d.block d.owner d.surj x d.full d.D d.m d.p u d.a tail
          (fun s => d.R s (α s)) (fun s => d.record s (α s)) →
        (∀ q : d.Check, ¬ d.failed q x (α q.1)) →
        Prepared (d.engine x) W (Fintype.card X) (d.msg α) α d.base (2*L)) :
    Trial d.G W (Fintype.card X) := by
  letI := d.populated
  have hL' : 0 < L := by linarith [hL.sixteen]
  have hz : 0 ≤ 1 / L ^ 50 := by positivity
  have hn : (N : ℝ) ≤ L := le_trans
    (show (N : ℝ) ≤ Fintype.card X by exact_mod_cast hN) hL.originals
  have hh : (Fintype.card Z : ℝ) ≤ L := le_trans
    (show (Fintype.card Z : ℝ) ≤ Fintype.card X by exact_mod_cast hH) hL.originals
  have hq : (Fintype.card d.Check : ℝ) ≤ L ^ 2 := by
    have h : (Fintype.card d.Check : ℝ) ≤ N * (Fintype.card X : ℝ) :=
      by exact_mod_cast d.check_card
    rw [sq]
    exact h.trans (mul_le_mul hn hL.originals (by positivity) hL'.le)
  refine trial_of_schedule d.G W labels ν d.block d.owner d.surj d.full d.D d.m
    d.p u η d.a l δ tail spec d.base d.R d.record d.msg d.engine (fun _ => rfl)
    (fun q : d.Check => q.2.val) (fun q => q.1) d.failed hwin hp hu hD hg
    hL.sixteen hn (Controller.message_bound hM) hh hq (C := 2 * L) (by positivity)
    le_rfl hF hL.density hcost ?_ ?_ ?_ (fun s a i _ => enc.bounded s a i) ?_ hproduce
  · intro q x y
    exact enc.outside x q.1 q.2.val y (Finset.mem_filter.mp q.2.property).2
  · intro q x α
    exact d.owner_marks (labels q.2.val) hz (j := q) (hown q α) x
  · intro x _ _ i j hi hij w α z t
    exact d.bulk_marks (ν i) hz (hprior i j hi hij α) i hi hij x w z t
  · intro x hx _
    exact ⟨enc.density x,enc.recorded x,enc.mean x hx⟩
end
end Bounty.Regular82.RoundReplay.Program
end SourceUpdateProgram
section SourceMatrixPassRecords
namespace Bounty.Regular82.MatrixPass
open Selection TagBound Finset
open scoped Classical
noncomputable section
variable {V X Z J S : Type} [Fintype X] [Fintype Z] [Fintype J]
  {G : SimpleGraph V} {x : X → V} {b : X → J} {o : J}
  {v r : X → ℤ} {t : Z → V} {R : Z → J → ℤ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem records (h : Recorded G x b o t R v) (hr : ∀ i, b i ≠ o → r i = v i) :
    Update.records G x (blocks b o) r (exterior o R) t := by
  constructor
  · intro i hi
    have hne : b i ≠ o := by simpa [blocks] using hi
    exact ((hr i hne).trans (h.counts i hne)).symm
  · intro z
    exact (h.exterior_eq z).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_map {Ω T : Type} [Fintype Ω] [Fintype T] (μ : Law Ω) (f : Ω → T)
    {w : Ω} (hw : 0 < μ.wt w) : 0 < (μ.map f).wt (f w) := by
  change 0 < μ.prob (fun z => f z = f w)
  unfold Law.prob Law.mean
  exact lt_of_lt_of_le (show 0 < μ.wt w * (if f w = f w then (1:ℝ) else 0) by simpa using hw)
    (single_le_sum (f := fun z => μ.wt z * (if f z = f w then (1:ℝ) else 0))
      (fun z _ => mul_nonneg (μ.nonneg z) (by split <;> norm_num)) (mem_univ _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem records_on [Fintype V] {P A : Type} [Fintype P] [Fintype A]
    {I : A → Type} [∀ i, Fintype (I i)]
    (φ : P → V) (e : Z ≃ (Σ i, I i)) (μ : ∀ i, Law (I i → P))
    (h : ∀ y, 0 < (baseOn φ e μ).wt y → Recorded G x b o y R v)
    (hr : ∀ i, b i ≠ o → r i = v i) :
    ∀ u, 0 < (base e μ).wt u → Update.records G x (blocks b o) r (exterior o R) (φ ∘ u) := by
  intro u hu
  exact records (h _ (positive_map (base e μ) (fun t => φ ∘ t) hu)) hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem score_deviation [Nonempty Z] {owner : S → J} {B : J → Finset X}
    {p U θ : ℝ} {R : S → Z → J → ℤ} (h : GoodScores owner B p U R)
    (s : S) (hu : 2*U ≤ θ*(B (owner s)).card) (z : Z) :
    |(∑ j, (exterior (owner s) (R s) j : ℝ)) / Fintype.card Z - exterior (owner s) (R s) z| ≤
      θ*(B (owner s)).card := by
  have hc : 0 < (Fintype.card Z : ℝ) := by positivity
  let m := p * (((B (owner s))ᶜ).card : ℝ)
  have hm : |(∑ j, (exterior (owner s) (R s) j : ℝ)) / Fintype.card Z - m| ≤ U := by
    rw [div_sub' hc.ne', abs_div, abs_of_pos hc, div_le_iff₀ hc]
    have he := h.total s
    rw [Int.cast_sum] at he
    unfold m
    rw [show (Fintype.card Z:ℝ)*(p * ((B (owner s))ᶜ).card) =
      p * Fintype.card Z * ((B (owner s))ᶜ).card by ring, mul_comm U]
    exact he
  refine (abs_sub_le _ m _).trans ?_
  rw [abs_sub_comm m]
  exact (add_le_add hm (h.column s z)).trans (by linarith)
end
end Bounty.Regular82.MatrixPass
end SourceMatrixPassRecords
section SourceRoundReplayApply
namespace Bounty.Regular82.RoundReplay.Program
open Selection Update
open scoped Classical
noncomputable section
variable {N B P : ℕ} {X U V Z A Q : Type} [Fintype X] [Fintype U] [Fintype Z]
  [Fintype V] [Nonempty Z] (d : Program N B P X U V Z A Q)
  {x : X → V} {α : Fin N → A} {C u : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem has_owner (s : Fin N) : (d.owners s).Nonempty := by
  obtain ⟨i,hi⟩ := d.populated (d.owner s)
  exact ⟨i,by simp [owners, TagBound.blocks, hi]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem available (hθ : 0 ≤ d.θ)
    (hs : TagBound.GoodScores d.owner (TagBound.blocks d.block) d.p u
      (fun i => d.R i (α i)))
    (ho : ∀ j : d.Check, ¬ d.failed j x (α j.1))
    {p : Plan N B P Z} (hμ : p.μ = d.p * Fintype.card Z)
    (hδ : p.δ = d.θ * Fintype.card Z) (hK : p.K = d.K)
    {r : Fin N → X → ℤ} (s : Fin N) (hsz : 2*u ≤ d.θ * (d.owners s).card)
    (hrow : ∀ i, d.block i ≠ d.owner s → r s i = d.record s (α s) i)
    (hcnt : ∀ i, d.block i = d.owner s → |(r s i : ℝ) - p.μ| ≤ 4 * p.δ)
    (hsound : d.Sound s (α s) C)
    (hrec : ∀ t, 0 < (d.base s (α s)).wt t →
      TagBound.Recorded d.G x d.block (d.owner s) t (d.R s (α s)) (d.record s (α s)))
    (w : Fin N → Z → V) (hw : PoolPrefix d.pools x s.val w)
    (ht : ∀ i : Fin N, i.val < B → i < s → ∀ z, ¬ d.tested x i s w (α s) z (w i)) :
    (d.engine x).Available p r s w (α s) (d.base s (α s)) C := by
  let h := d.data s (α s)
  let _ := h.pool
  let _ := h.index
  let _ := h.slots
  obtain ⟨hen,β,η,b,D,k,hsize,hγ,hbudget,hlo,hhi,hη,hmass,hcap,hb,h1,h2,hcost,hpool⟩ := hsound
  have hp := pass_of_tests (fun v y => d.G.Adj v (h.φ y)) h.μ h.priority h.reserve h.tag
    h.γ h.order (d.listing s) x (d.chronological s) hsize hγ w
    (fun j hj => ho ⟨s,j⟩ ⟨hen,hj⟩)
    (fun i hi his z hz => ht i hi his z ⟨hen,hz⟩)
  have hr : ∀ i ∈ d.owners s, |(r s i : ℝ) - p.μ| ≤ 4 * p.δ :=
    fun i hi => hcnt i (by simpa [owners,TagBound.blocks] using hi)
  have ha := MatrixPass.score_deviation hs s (θ := d.θ) hsz
  have hsupp := MatrixPass.extend_pool d.pools h.φ d.G x s w h.e
    (TagBound.exterior (d.owner s) (d.R s (α s))) h.μ (r s) hw hpool
    (MatrixPass.records_on h.φ h.e h.μ hrec hrow)
  exact MatrixPass.available h.φ d.G x w (d.listing s) h.e
    (TagBound.exterior (d.owner s) (d.R s (α s))) h.μ (r s) (p.request d.G x w s) p.K
    (PoolPrefix d.pools x) (fun t => Packet.clean (used B x s w) (h.φ ∘ t))
    (d.base s (α s)) hp (d.has_owner s) hθ hμ hδ (hbudget.trans_eq hK.symm)
    hlo hhi ha hr hη hmass hcap (fun _ _ => rfl)
    (clean_risk B x s w h.φ h.e h.μ hb h1 h2 hcost) hsupp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HasProfile (x : X → V) (α : Fin N → A) (W : Set V)
    {T J : Type} [Fintype J] {color : T → Bool} {q E : ℕ}
    (bank : Control.Bank T J color q d.m E) (emb : J × Control.Variant ↪ V) : Prop :=
  letI := d.populated
  let v := fun s => d.record s (α s)
  let M := d.msg α
  let m := d.p * Fintype.card Z
  let δ := d.θ * Fintype.card Z
  ∃ (plan : Plan N B P Z) (r : Fin N → X → ℤ),
    Schedule.replayPlan d.G d.block d.owner d.surj x d.full d.D d.m B P Z
      (TagBound.target B d.D d.m) m δ d.K M = some plan ∧
    plan.μ = m ∧ plan.δ = δ ∧ plan.K = d.K ∧
    Profile d.G W (Fintype.card X) x plan r (PoolPrefix d.pools x) bank emb d.full d.D ∧
    (∀ s : Fin N, s.val < B → ∀ v' : Fin N → X → ℤ, (∀ j ≤ s, v j = v' j) →
      r s = Schedule.replayRow d.G d.block d.owner d.surj x d.full d.D d.m
        (Fintype.card Z) m d.a (-(N*m)) M v' s) ∧
    (∀ s i, d.block i ≠ d.owner s → r s i = v s i) ∧
    ∀ s i, d.block i = d.owner s → |(r s i : ℝ) - plan.μ| ≤ 4 * plan.δ
variable [Fintype A]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prepared {W : Set V} {T J : Type} [Fintype J] {color : T → Bool} {q E : ℕ}
    {bank : Control.Bank T J color q d.m E} {emb : J × Control.Variant ↪ V}
    (hθ : 0 ≤ d.θ)
    (hsz : ∀ s, 2*u ≤ d.θ * (d.owners s).card)
    (hs : TagBound.GoodScores d.owner (TagBound.blocks d.block) d.p u
      (fun i => d.R i (α i)))
    (hsound : ∀ s, d.Sound s (α s) C)
    (hrec : ∀ s t, 0 < (d.base s (α s)).wt t →
      TagBound.Recorded d.G x d.block (d.owner s) t (d.R s (α s)) (d.record s (α s)))
    (ho : ∀ j : d.Check, ¬ d.failed j x (α j.1))
    (hprof : d.HasProfile x α W bank emb) :
    Prepared (d.engine x) W (Fintype.card X) (d.msg α) α d.base C := by
  obtain ⟨p,r,hp,hμ,hδ,hK,hprofile,hr,hrow,hcnt⟩ := hprof
  refine ⟨T,J,inferInstance,color,q,d.m,E,bank,emb,d.full,d.D,p,r,hp,hr,hprofile,
    PoolPrefix.zero d.pools x _,?_⟩
  intro s w hw ht
  exact d.available hθ hs ho hμ hδ hK s (hsz s) (hrow s) (hcnt s)
    (hsound s) (hrec s) w hw ht
end
end Bounty.Regular82.RoundReplay.Program
end SourceRoundReplayApply
section SourceShiftPrefixPlace
namespace Bounty.Regular82.Update
open Finset
open scoped Classical
noncomputable section
variable {X Z V Q J : Type} [Fintype X] [Fintype Z] [Fintype J]
  {N B g m E : ℕ} {G : SimpleGraph V} {R : Finset V} {W : Set V}
  {c : ↥(tails N B) × Q → Bool}
  {bank : Control.Bank (↥(tails N B) × Q) J c g m E}
  {a : J × Control.Variant ↪ V} {M : LabelPools N B Q V}
  {x : X → V} {full : X → Bool}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PoolPrefix.bulk {n : ℕ} {w : Fin N → Z → V} (hw : PoolPrefix M x n w)
    (i : Fin N) (hi : i.val < n) (hb : i.val < B) (z : Z) :
    w i z ∈ M (.inr false) := (hw i hi).1.1 hb z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PoolPrefix.safe_tail
    (h : Control.Supports G R bank a M)
    (hx : ∀ j, x j ∈ M (.inr (full j)))
    {i : Fin N} {w : Fin N → Z → V} {t : Z → V}
    (hw : PoolPrefix M x i.val w) (hi : i ∈ tails N B)
    (tag : Z ↪ Q) (ht : ∀ z, t z ∈ M (.inl (⟨i,hi⟩,tag z))) :
    Safe M x i w t := by
  have hn (z : Z) (b : Bool) : t z ∉ M (.inr b) := by
    intro hm
    exact disjoint_left.mp (h.disjoint (by simp :
      Sum.inl ((⟨i,hi⟩ : ↥(tails N B)),tag z) ≠ Sum.inr b)) (ht z) hm
  refine ⟨InPool.tail hi tag ht, ?_, ?_⟩
  · intro z z' heq
    by_contra hne
    have hj : (Sum.inl ((⟨i,hi⟩ : ↥(tails N B)),tag z) : (↥(tails N B) × Q) ⊕ Bool) ≠
        Sum.inl (⟨i,hi⟩,tag z') := by
      intro e
      exact hne (tag.injective (Prod.mk.inj (Sum.inl.inj e)).2)
    exact disjoint_left.mp (h.disjoint hj) (ht z) (heq.symm ▸ ht z')
  · intro z hz
    rcases mem_union.mp hz with ho | hb
    · obtain ⟨j,_,hj⟩ := mem_image.mp ho
      exact hn z (full j) (hj ▸ hx j)
    · obtain ⟨⟨j,y⟩,hj,he⟩ := mem_image.mp hb
      obtain ⟨hb',hn'⟩ := mem_prior.mp (mem_product.mp hj).1
      change w j y = t z at he
      exact hn z false (he ▸ hw.bulk j hn' hb' y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PoolPrefix.labels
    (h : Control.Supports G R bank a M)
    (hc : ∀ tag : ↥(tails N B) → (Z ↪ Q), Control.Balanced c (Control.zipTags tag) g)
    (hx : ∀ j, x j ∈ M (.inr (full j))) (hxi : Function.Injective x)
    (hW : (R : Set V) ⊆ W) (w : Fin N → Z → V) (hw : PoolPrefix M x N w) :
    Placed G x w B bank a full ∧ ∀ i, Update.labels B x w i ∈ W := by
  have htag (i : ↥(tails N B)) :
      ∃ tag : Z ↪ Q, ∀ z, w i.val z ∈ M (.inl (i, tag z)) :=
    (hw i.val i.val.isLt).1.2 i.property
  choose tag ht using htag
  have hm (i : Fin N) := (hw i i.isLt).2
  have hbulk (i : Fin N) (hi : i.val < B) := hw.bulk i i.isLt hi
  have hxo (i : Fin N) (_ : i.val < B) (z : Z) (j : X) : w i z ≠ x j := by
    intro he
    exact (hm i).2 z (he.symm ▸ used_orig B x i w j)
  have hbo (i j : Fin N) (hij : i < j) (hj : j.val < B) (z z' : Z) : w j z ≠ w i z' := by
    intro he
    have hi : i ∈ prior B j := mem_prior.mpr ⟨lt_trans (show i.val < j.val from hij) hj, hij⟩
    exact (hm j).2 z (he.symm ▸ used_prior x w hi z')
  obtain ⟨hp, hv⟩ := h.placed x w full tag (hc tag) hx hbulk ht hxi
    (fun i _ => (hm i).1) hxo hbo
  exact ⟨hp, fun i => hW (hv i)⟩
end
end Bounty.Regular82.Update
end SourceShiftPrefixPlace
section SourceTagBoundCyclic
namespace Bounty.Regular82.TagBound.Cyclic
open Selection
open scoped Classical
noncomputable section
variable {k J Q R T E m : ℕ} {θ β C p U η d : ℝ}
  {V Z A : Type} [Fintype V] [Fintype Z] [Fintype A]
  {G : SimpleGraph V} {x : Fin k → V}
  {ν : Fin (T*J) → Law V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Event (h : DirectScale.Scheduled k (Fintype.card Z) J Q R T E (2*m) θ β C)
    (G : SimpleGraph V) (x : Fin k → V) (full : Fin k → Bool) (D : ℤ)
    (p U : ℝ) (r : Fin (T*J) → Z → Fin J → ℤ) (v : Fin (T*J) → Fin k → ℤ) : Prop :=
  letI := block_nonempty h.ready.owners h.ready.owners_fit
  Scheduled G (Schedule.cyclic h.ready.owners) (Schedule.cyclic h.ready.owners)
    (owner_onto h.ready) x full D m p U (θ * Fintype.card Z / 8)
    (Schedule.tailSet T R) r v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem windows
    (h : DirectScale.Scheduled k (Fintype.card Z) J Q R T E (2*m) θ β C)
    (hu : 0 ≤ U) (hu' : U ≤ DirectScale.score C k) :
    Update.Windows Z (Schedule.cyclic (k := k) h.ready.owners)
      (Schedule.cyclic (k := T*J) h.ready.owners) (Schedule.tailSet T R)
      T J m (θ * Fintype.card Z / 8) (DirectScale.rate θ J (Fintype.card Z))
      (DirectScale.tolerance θ J * Fintype.card Z) U := by
  have hj : 1 ≤ (J : ℝ) := by exact_mod_cast h.ready.owners
  have hh : 1 ≤ (Fintype.card Z : ℝ) := by exact_mod_cast h.ready.group_size
  obtain ⟨hl,hε,hh',ha,haH,hμ,_⟩ := DirectScale.potential_window h.ready.theta h.ready.theta_le hj hh
  have hn : 0 < T*J := lt_of_lt_of_le (by decide : 0 < 3) h.ready.count
  have hwin := cyclic_windows h.ready hu hu'
  have hstart := (hwin ⟨0,h.ready.owners⟩).2.2.1
  exact ⟨hn, rfl, (fun j t _ => Schedule.cyclic_cycle h.ready.owners j t),
    hl, ha, haH, hh', by positivity, hμ, hstart,
    by rw [Fintype.card_fin]; exact h.ready.original_pos,
    Schedule.tailSet_range rfl h.ready.tail, Schedule.tailSet_owner h.ready.owners,
    fun j => by rw [Fintype.card_fin,Schedule.tailSet_card h.ready.owners]; exact h.rows,
    fun j => (hwin j).1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem schedule
    (h : DirectScale.Scheduled k (Fintype.card Z) J Q R T E (2*m) θ β C)
    (hg : GoodOriginal G (blocks (Schedule.cyclic h.ready.owners)) ν p U η x)
    (π : Fin (T*J) → Law A) (base : Fin (T*J) → A → Law (Z → V))
    (r : Fin (T*J) → A → Z → Fin J → ℤ) (v : Fin (T*J) → A → Fin k → ℤ)
    (full : Fin k → Bool) (D : ℤ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ U) (hu' : U ≤ DirectScale.score C k)
    (hnear : |(D : ℝ) - p * (k + (↑(T*J) : ℝ) * Fintype.card Z)| ≤ 1)
    (hd : 0 ≤ d)
    (hdens : ∀ s t, ((π s).bind (base s)).wt t ≤ d * (Law.product fun _ : Z => ν s).wt t)
    (hrec : ∀ s a, 0 < (π s).wt a → ∀ t, 0 < (base s a).wt t →
      Recorded G x (Schedule.cyclic h.ready.owners) (Schedule.cyclic h.ready.owners s)
        t (r s a) (v s a))
    (hv : ∀ s a i, 0 ≤ v s a i ∧ v s a i ≤ Fintype.card Z)
    (hm : ∀ s i, Schedule.cyclic h.ready.owners i ≠ Schedule.cyclic h.ready.owners s →
      |((π s).bind (base s)).mean (fun t => (Update.count G (x i) t : ℝ)) -
        p * Fintype.card Z| ≤ DirectScale.tolerance θ J * Fintype.card Z) :
    1 - (↑(T*J) : ℝ) * (d * (Fintype.card Z * η)) - 13 / 1000 ≤
      Path82.scheduleProb π (fun z => Event h G x full D p U
        (fun s => r s (z s)) (fun s => v s (z s))) := by
  let _ := block_nonempty h.ready.owners h.ready.owners_fit
  have w := windows h hu hu'
  exact hg.schedule π base r v (owner_onto h.ready) full D m hp hu
    (by rw [Fintype.card_fin]; exact hnear) hd hdens hrec (fun s a i _ => hv s a i)
    (θ * Fintype.card Z / 8) (DirectScale.rate θ J (Fintype.card Z))
    (DirectScale.tolerance θ J * Fintype.card Z) hm w.pos w.cycles w.rotating
    w.rate w.step w.magnitude w.growth w.error w.contraction w.initial w.originals
    (Schedule.tailSet T R) w.rows w.own w.enough w.share
end
end Bounty.Regular82.TagBound.Cyclic
end SourceTagBoundCyclic
section SourceTagBoundPlan
namespace Bounty.Regular82.TagBound.Cyclic
open Selection Update Finset
open scoped Classical
noncomputable section
variable {k J Q R T E m : ℕ} {ρ C p U η : ℝ}
  {V Z : Type} [Fintype V] [Fintype Z]
  {G : SimpleGraph V} {x : Fin k → V} {D : ℤ} {full : Fin k → Bool}
  {ν : Fin (T*J) → Law V}
  {r : Fin (T*J) → Z → Fin J → ℤ} {v : Fin (T*J) → Fin k → ℤ}
  {Y F : Type} [Fintype F] {color : Y → Bool} {q : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Event.profile
    (h : DirectScale.Scheduled k (Fintype.card Z) J Q R T E (2*m) (ρ/100) (ρ/10) C)
    (hs : Event h G x full D p U r v)
    (hg : GoodOriginal G (blocks (Schedule.cyclic h.ready.owners)) ν p U η x)
    (hl : ρ/2 ≤ p) (hu : p ≤ 1 - ρ/2)
    (hU : 0 ≤ U) (hU' : U ≤ DirectScale.score C k)
    (hnear : |(D : ℝ) - p * (k + (↑(T*J) : ℝ) * Fintype.card Z)| ≤ 1)
    (hD : Even D) (hcnt : ∀ s i, 0 ≤ v s i ∧ v s i ≤ Fintype.card Z)
    (W : Set V) (L : ℕ → (Fin (T*J) → Z → V) → Prop)
    (bank : Control.Bank Y F color q m E) (emb : F × Control.Variant ↪ V)
    (hgraph : ∀ u v, G.Adj (emb u) (emb v) ↔ bank.graph.Adj u v)
    (hrange : ∀ u, emb u ∈ W)
    (hfull : (∑ i, Control.iv (full i = true)) + m = D)
    (hlab : ∀ w, L (T*J) w → Placed G x w ((T-R)*J) bank emb full ∧
      ∀ i, Update.labels ((T-R)*J) x w i ∈ W) :
    let _ := block_nonempty h.ready.owners h.ready.owners_fit
    let block := Schedule.cyclic (k := k) h.ready.owners
    let owner := Schedule.cyclic (k := T*J) h.ready.owners
    let M := Schedule.encode (H := Fintype.card Z) (k := Fintype.card (Fin k))
      (Schedule.message block owner v)
    let μ := p * Fintype.card Z
    let δ := ρ/100 * Fintype.card Z
    let B := (T-R)*J
    let K := DirectScale.budget (Fintype.card Z) (ρ/10)
    ∃ (plan : Plan (T*J) B (DirectScale.triangles (ρ/100)) Z) (rows : Fin (T*J) → Fin k → ℤ),
      Schedule.replayPlan G block owner (owner_onto h.ready) x full D m B
        (DirectScale.triangles (ρ/100)) Z (target B D m) μ δ K M = some plan ∧
      plan.μ = μ ∧ plan.δ = δ ∧ plan.K = K ∧
      Profile G W (Fintype.card (Fin k)) x plan rows L bank emb full D ∧
      (∀ s : Fin (T*J), s.val < B → ∀ v' : Fin (T*J) → Fin k → ℤ,
        (∀ j ≤ s, v j = v' j) →
        rows s = Schedule.replayRow G block owner (owner_onto h.ready) x full D m
          (Fintype.card Z) μ (δ/8) (-((↑(T*J) : ℝ)*μ)) M v' s) ∧
      (∀ s i, block i ≠ owner s → rows s i = v s i) ∧
      ∀ s i, block i = owner s → |(rows s i : ℝ) - plan.μ| ≤ 4 * plan.δ := by
  let _ := block_nonempty h.ready.owners h.ready.owners_fit
  have hρ : 0 < ρ := by linarith only [h.ready.theta]
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hl,hρ], by linarith only [hu,hρ]⟩
  have hh : 1 ≤ (Fintype.card Z : ℝ) := by exact_mod_cast h.ready.group_size
  obtain ⟨_,_,hmargin,hlo,hhi,hwin,hstep⟩ :=
    DirectScale.row_window hρ hl hu hh h.ready.margin
  obtain ⟨hpos,hsmall⟩ := DirectScale.triangle_window h.ready.theta hh h.ready.margin
  have hcount := h.tail_count
  have htail := (tail_card_le (T*J) ((T-R)*J)).trans_eq hcount.1
  have hsize := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr htail : ((tails (T*J) ((T-R)*J)).card : ℝ) ≤ ↑(R*J))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card Z))
  have hbudget := h.correction_size
  rw [mul_comm (Fintype.card Z : ℝ)] at hbudget
  unfold Event at hs
  refine Scheduled.profile hs hg hp hU (by rw [Fintype.card_fin]; exact hnear)
    hD (bank_even h.divisible) (ρ/100 * Fintype.card Z)
    (DirectScale.budget (Fintype.card Z) (ρ/10)) (fun j => (cyclic_windows h.ready hU hU' j).2.1)
    h.ready.count hwin hcount.2.1 hpos hmargin hlo hhi
    (by rw [hcount.1]; exact h.slack) ?_ Schedule.tailSet_late ?_ hcnt W L bank emb
    hgraph hrange hfull (le_trans (add_le_add le_rfl hsize) hbudget) hlab
  · linarith only [hsmall,hwin]
  · linarith only [hstep,hmargin]
end
end Bounty.Regular82.TagBound.Cyclic
end SourceTagBoundPlan
section SourceRoundReplayCyclic
namespace Bounty.Regular82.RoundReplay.Program
open Selection Update
open scoped Classical
noncomputable section
variable {L ρ τ C w p F δ u η c : ℝ}
  {k H J Q R T E f g : ℕ} {V A Y : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cyclic (h : DirectScale.Choices L ρ τ C w k H J Q R T E f)
    (G : SimpleGraph V) (full : Fin k → Bool) (initial : V) (D : ℤ) (p : ℝ)
    (pools : LabelPools (T*J) ((T-R)*J) (Fin Q) V)
    (record : Fin (T*J) → A → Fin k → ℤ) (r : Fin (T*J) → A → Fin H → Fin J → ℤ)
    (data : Fin (T*J) → A → Bundle (Fin H) V) :
    Program (T*J) ((T-R)*J) (DirectScale.triangles (ρ/100)) (Fin k) (Fin J) V
      (Fin H) A (Fin Q) :=
  { G := G
    block := Schedule.cyclic h.schedule.ready.owners
    owner := Schedule.cyclic h.schedule.ready.owners
    surj := TagBound.owner_onto h.half_bank.2.ready
    populated := TagBound.block_nonempty h.schedule.ready.owners h.schedule.ready.owners_fit
    full := full
    initial := initial
    D := D
    m := f/2
    p := p
    θ := ρ/100
    K := DirectScale.budget (Fintype.card (Fin H)) (ρ/10)
    a := ρ/100 * Fintype.card (Fin H) / 8
    pools := pools
    record := record
    R := r
    data := data
    enabled := fun _ _ => True }
variable [Fintype V] [Fintype A] [Fintype Y]
  {G : SimpleGraph V} {full : Fin k → Bool} {initial : V} {D : ℤ}
  {pools : LabelPools (T*J) ((T-R)*J) (Fin Q) V}
  {record : Fin (T*J) → A → Fin k → ℤ} {r : Fin (T*J) → A → Fin H → Fin J → ℤ}
  {data : Fin (T*J) → A → Bundle (Fin H) V}
  {x : Fin k → V} {α : Fin (T*J) → A} {labels : Fin k → Law V} {ν : Fin (T*J) → Law V}
  {spec : (Fin k → V) → Fin (T*J) → Law A}
  {color : ↥(tails (T*J) ((T-R)*J)) × Fin Q → Bool}
  {bank : Control.Bank (↥(tails (T*J) ((T-R)*J)) × Fin Q) Y color g (f/2) E}
  {emb : Y × Control.Variant ↪ V} {base : Finset V} {W : Set V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cyclic_prepared (h : DirectScale.Choices L ρ τ C w k H J Q R T E f)
    (hl : ρ/2 ≤ p) (hu : p ≤ 1 - ρ/2)
    (hU : 0 ≤ u) (hU' : u ≤ DirectScale.score C k)
    (hnear : |(D : ℝ) - p * (k + (↑(T*J) : ℝ) * H)| ≤ 1)
    (hD : Even D) (hfull : (∑ i, Control.iv (full i = true)) + ↑(f/2) = D)
    (hsupp : Control.Supports G base bank emb pools)
    (hc : ∀ tag : ↥(tails (T*J) ((T-R)*J)) → (Fin H ↪ Fin Q),
      Control.Balanced color (Control.zipTags tag) g)
    (hW : (base : Set V) ⊆ W)
    (hx : ∀ i, x i ∈ pools (.inr (full i))) :
    let d := cyclic h G full initial D p pools record r data
    letI := d.populated
    ∀ (hg : TagBound.GoodOriginal G (TagBound.blocks d.block) ν p u η x)
      (hs : TagBound.Scheduled G d.block d.owner d.surj x full D (f/2) p u d.a
        (Schedule.tailSet T R) (fun s => d.R s (α s)) (fun s => d.record s (α s)))
      (enc : Spec.Encoded G labels ν d.block d.owner p F δ spec d.base d.R d.record)
      (hα : ∀ i, 0 < (spec x i).wt (α i))
      (ho : ∀ q : d.Check, ¬ d.failed q x (α q.1))
      (hsnd : ∀ s, d.Sound s (α s) c),
      Prepared (d.engine x) W (Fintype.card (Fin k)) (d.msg α) α d.base c := by
  intro d hg hs enc hα ho hsnd
  letI : Nonempty (Fin H) := ⟨⟨0,h.schedule.ready.group_size⟩⟩
  have hsch : DirectScale.Scheduled k (Fintype.card (Fin H)) J Q R T E (2*(f/2))
      (ρ/100) (ρ/10) C := by rw [Fintype.card_fin]; exact h.half_bank.2
  refine d.prepared (bank := bank) (emb := emb) h.schedule.ready.theta.le
    (h.owner_size hU hU') hs.1 hsnd (fun i => enc.recorded x i (α i) (hα i)) ho ?_
  exact TagBound.Cyclic.Event.profile (x := x) (G := G) (full := full) (D := D)
    (r := fun s => d.R s (α s)) (v := fun s => d.record s (α s)) hsch hs hg hl hu hU hU'
    (by rw [Fintype.card_fin]; exact hnear) hD (fun s => enc.bounded s (α s))
    W (PoolPrefix pools x) bank emb hsupp.graph (fun i => hW (hsupp.vertices i)) hfull
    (PoolPrefix.labels hsupp hc hx hg.distinct hW)
end
end Bounty.Regular82.RoundReplay.Program
end SourceRoundReplayCyclic
section SourceUpdatePhysical
namespace Bounty.Regular82.Control.Physical
open Selection RoundReplay Update DirectScale
open scoped Classical
noncomputable section
variable {V P A : Type} [Fintype V] [Fintype P] [Fintype A]
  {G : SimpleGraph V} {W : Set V} {n k H J Q R T E f : ℕ} {ρ τ C w F : ℝ}
  (a : Physical G W n k H J Q R T E f ρ τ P)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trial (h : Pretrial G W n k H J Q R T E f ρ τ C w F)
    (spec : (Fin k → V) → Fin (T*J) → Law A)
    (data : Fin (T*J) → A → Bundle (Fin H) V)
    (r : Fin (T*J) → A → Fin H → Fin J → ℤ)
    (v : Fin (T*J) → A → Fin k → ℤ)
    (enc : Spec.Encoded G a.orig a.send (Schedule.cyclic h.choices.schedule.ready.owners)
      (Schedule.cyclic h.choices.schedule.ready.owners) a.p F
      (tolerance (ρ/100) J * H) spec (fun s b => (data s b).kernel) r v)
    (ho : ∀ s b, a.Offers h.choices.schedule.ready.owners s (data s b)) :
    Trial G W k := by
  let _ : Nonempty (Fin H) := ⟨⟨0,a.hpos⟩⟩
  let initial := (a.orig ⟨0,h.choices.schedule.ready.original_pos⟩).atom
  let d := Program.cyclic h.choices G a.full initial a.D a.p a.pools v r data
  let L := Real.exp (τ/4096*Real.log n)
  let η := Real.exp (-((k:ℝ)^(1/3:ℝ)))
  have hU : 0 ≤ score C k := by
    have hc : 0 < C := lt_of_lt_of_le (by norm_num) h.score
    unfold score
    positivity
  have hsch : Scheduled k (Fintype.card (Fin H)) J Q R T E (2*(f/2))
      (ρ/100) (ρ/10) C := by rw [Fintype.card_fin]; exact h.choices.half_bank.2
  have win := TagBound.Cyclic.windows hsch hU le_rfl
  simp only [Fintype.card_fin] at win
  obtain ⟨t,ht,ht',hc,hcost⟩ := h.costs
  have hg := a.concentration d.block (C := C) ht ht' (Real.exp_pos _) hc
  have hcard := h.choices.cardinalities
  suffices hh : Trial d.G W (Fintype.card (Fin k)) by
    rw [Fintype.card_fin] at hh
    exact hh
  refine d.trial W a.orig a.send spec (score C k) η (rate (ρ/100) J H)
    (tolerance (ρ/100) J * H) F L (Schedule.tailSet T R) (T:=T) (J:=J)
    ?_ a.p_mem hU ?_ hg ?_ h.density ?_ ?_ ?_ ?_ enc ?_ ?_ ?_
  · change Windows (Fin H) d.block d.owner _ _ _ (f/2) (ρ/100*Fintype.card (Fin H)/8) _ _ _
    rw [Fintype.card_fin]
    exact win
  · rw [Fintype.card_fin, Fintype.card_fin]
    exact a.near
  · rw [Fintype.card_fin]
    exact h.replay
  · rw [Fintype.card_fin]
    exact hcard.1
  · rw [Fintype.card_fin,Fintype.card_fin]
    exact hcard.2
  · simp only [Fintype.card_fin]
    exact h.choices.messages
  · rw [Fintype.card_fin]
    exact hcost
  · intro j α _
    exact (ho j.1 α).2.1 j.2.val
  · intro i s hi his α _
    exact (ho s α).2.2 i hi his
  · intro x hx good α hα hs passed
    refine Program.cyclic_prepared (initial:=initial) (record:=v) (r:=r)
      (data:=data) (α:=α) (spec:=spec) h.choices a.sampler.lo a.sampler.hi hU le_rfl
      a.near a.even a.count a.supports a.balanced (by simp)
      (a.original_support x hx) good hs enc hα passed ?_
    intro s
    refine ⟨trivial, ?_⟩
    change (data s (α s)).Sound a.p (ρ/100) (budget (Fintype.card (Fin H)) (ρ/10))
      (2*L) (d.num s) (Fintype.card (Fin k)) a.pools s
    rw [Fintype.card_fin,Fintype.card_fin]
    exact (ho s (α s)).1
end
end Bounty.Regular82.Control.Physical
end SourceUpdatePhysical
section SourcePoolDirectSelect
namespace Bounty.Regular82.DirectScale
open Real Filter
open scoped Classical
noncomputable section
variable {A ρ σ C M : ℝ} {τ : ℕ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem direct_for_types (hρ : 0 < ρ) (hρ' : ρ < 1/4)
    (hσ : 0 < σ) (hσ' : σ < 1/4) (hA : 0 < A)
    (hτ : (∃ t : ℝ, 0 < t ∧ t ≤ σ ∧ ∀ n, τ n = t) ∨
      (∃ b : ℝ, 0 < b ∧ ∀ n, τ n = (log (log n)) ^ (-b)))
    (hC : 3 ≤ C) {d₀ : ℕ} {s : Residue.TypeChoice}
    (hh : Small s.H) (hw : Tiny s.W)
    (hm : ∀ᶠ L in atTop, 100 ≤ ρ/100 * s.H L)
    (hel : ∀ᶠ n : ℕ in atTop, s.Eligible A ρ σ M τ d₀ n) :
    ∀ᶠ n : ℕ in atTop,
      let L := log n
      let k := original A L
      s.Eligible A ρ σ M τ d₀ n ∧
      ∃ J Q R T E f : ℕ,
        let ε := tolerance (ρ/100) J
        SelectionWindow A L ε (s.H L) J Q ∧
        ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (W : Set V),
          W.ncard = n → Pool.Rich5 G W ρ σ →
          Pretrial G W n k (s.H L) J Q R T E f ρ (τ n) C (s.W L)
            (2 * densityCap (s.H L) ε ^ (s.H L)) := by
  obtain ⟨t,he,ht',ht⟩ := Residue.tau_extension hσ hτ
  let J := fun L => blockCount A (t L) (s.H L) (s.W L)
  let Q := fun L => tagNumber ρ (s.H L) (J L)
  let ε := fun L => tolerance (ρ/100) (J L)
  let D := fun L => 2 * densityCap (s.H L) (ε L) ^ (s.H L)
  have hj : Small J := blockCount_small hA ht' hh hw
  have hq : Small Q := tagNumber_small hρ hh hj
  have hε : Tiny (fun L => (ε L)⁻¹) := tolerance_tiny (by positivity) hj.tiny
  have hd : Tiny (fun L => log (D L)) := densityCap_tiny hh hε
  have hD : ∀ᶠ L in atTop, 0 ≤ D L := Eventually.of_forall fun L => by
    unfold D densityCap
    positivity
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsel := selection_window hA hh hj hq hε
  have hpre := pretrial_eventually hρ hρ' hσ hσ' hA hC ht ht' hh hm hw hd hD
  filter_upwards [hel,hpre,hlog.eventually hsel] with n h₁ h₂ h₃
  obtain ⟨R,T,E,f,p,hp⟩ := h₂
  obtain ⟨hl,hu⟩ := p.tolerance_bounds
  refine ⟨h₁,J (log n),Q (log n),R,T,E,f,h₃ hl hu,?_⟩
  intro V _ G W hW hr
  rw [he n]
  exact hp G W hW hr
end
end Bounty.Regular82.DirectScale
end SourcePoolDirectSelect
section SourceRScaleTypesFixed
namespace Bounty.Regular82.Residue
open Real Filter DirectScale Finset
open scoped Classical
noncomputable section
variable {A ρ σ M : ℝ} {Q d₀ : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FixedTest (A ρ σ M : ℝ) (Q q d : ℕ) (t : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ τ K : ℝ, 0 < τ → τ ≤ σ → TestAt A ρ σ M τ K n d q Q t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem untagged_test (A ρ σ M : ℝ) (Q d : ℕ) (t : ℝ) : FixedTest A ρ σ M Q 0 d t := by
  apply Eventually.of_forall
  intro n τ K _ _ V X Y _ _ _ G W i k _ _ _ _ _ _ h γ θ _ _ _ hq
  exact (Nat.not_prime_zero hq).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_prime_scale (hA : 0 < A) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hσ' : σ ≤ 1/4) (M : ℝ) (Q d₀ q : ℕ) (hq : 3 ≤ q) :
    ∃ d : ℕ, ∃ t : ℝ, ScaleOK A (ρ/10) d₀ d ∧ 0 < t ∧ FixedTest A ρ σ M Q q d t := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨d,hd,ht,htest⟩ := ((scale_ok_eventually hA (show 0 < ρ/10 by positivity) d₀).and
    (eventual_fixed_bound hq hA hρ hσ hσ')).exists
  refine ⟨d,_,hd,ht,?_⟩
  filter_upwards [htest] with n hn
  intro τ K hτ hτ' V X Y _ _ _ G W i k hW hr hi hk hX _ h γ θ hh hγ hθ
  exact hn G W i k hW hr hi hk τ hτ hτ' hX h Q γ θ hh hγ hθ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure FixedOK (A ρ σ M : ℝ) (d₀ Q : ℕ) (d : FixedKind Q → ℕ) (t : FixedKind Q → ℝ) :
    Prop where
  first : 2 * radius A (d none) + 1 ≤ Q
  scale : ∀ i, ScaleOK A (ρ/10) d₀ (d i)
  pos : ∀ i, 0 < t i
  test : ∀ᶠ n : ℕ in atTop, ∀ i, ∀ τ K : ℝ, 0 < τ → τ ≤ σ →
    TestAt A ρ σ M τ K n (d i) (kindTag (some i)) Q (t i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_fixed (hA : 0 < A) (hρ : 0 < ρ) (hσ : 0 < σ) (hσ' : σ ≤ 1/4)
    (M : ℝ) (d₀ : ℕ) :
    ∃ Q : ℕ, ∃ d : FixedKind Q → ℕ, ∃ t : FixedKind Q → ℝ, FixedOK A ρ σ M d₀ Q d t := by
  obtain ⟨d₁,hd₁⟩ := (scale_ok_eventually hA (show 0 < ρ/10 by positivity) d₀).exists
  let Q := 2 * radius A d₁ + 1
  let J := {q : Fin (Q+1) // 3 ≤ q.val ∧ q.val.Prime}
  choose a b hab using fun q : J => choose_prime_scale hA hρ hσ hσ' M Q d₀ q.val.val q.property.1
  let d : FixedKind Q → ℕ := fun i => i.elim d₁ a
  let t : FixedKind Q → ℝ := fun i => i.elim 1 b
  refine ⟨Q,d,t,le_rfl,?_,?_,?_⟩
  · rintro (_|i)
    · exact hd₁
    · exact (hab i).1
  · rintro (_|i)
    · exact one_pos
    · exact (hab i).2.1
  · apply eventually_all.mpr
    rintro (_|i)
    · exact untagged_test A ρ σ M Q d₁ 1
    · exact (hab i).2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def splice (d : FixedKind Q → ℕ) (b : ℕ) (i : Option (FixedKind Q)) := i.elim b d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def divisor (d : FixedKind Q → ℕ) := Packet.fixedUnit (splice d 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_eq (d : FixedKind Q → ℕ) (b : ℕ) :
    Packet.fixedUnit (splice d b) = divisor d := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_pos (d : FixedKind Q → ℕ) : 1 ≤ divisor d :=
  Packet.fixedUnit_pos _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem large_binary {d : FixedKind Q → ℕ} {t : FixedKind Q → ℝ}
    (h : FixedOK A ρ σ M d₀ Q d t) (hA : 0 < A) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∀ᶠ b : ℕ in atTop,
      let a := splice d b
      Packet.Parameters a none (divisor d) (priority ∘ a) (radius A ∘ a) kindTag Q (ρ/10) ∧
      (∀ i, ScaleOK A (ρ/10) d₀ (a i)) ∧
      100 ≤ ρ/100 * DirectScale.length (divisor d) (Fintype.card (FixedKind Q)) b := by
  have hβ : 0 < ρ/10 := by positivity
  have hθ : 0 < ρ/100 := by positivity
  have hdom : ∀ᶠ b : ℕ in atTop, ∀ i, d i ≤ b :=
    eventually_all.mpr fun i => eventually_ge_atTop (d i)
  filter_upwards [scale_ok_eventually hA hβ d₀, reserve_large Q hβ hθ, hdom] with b hb hlarge hmax
  have hall (i) : ScaleOK A (ρ/10) d₀ (splice d b i) := by
    cases i with
    | none => exact hb
    | some i => exact h.scale i
  have hlen := length_bounds (s := Fintype.card (FixedKind Q)) (divisor_pos d) hlarge.1
  refine ⟨?_,hall,hlarge.2.2.2 _ hlen.2.1⟩
  refine ⟨dvd_refl _, fun i => (hall i).priority_bounds.1.trans_le
    (hall i).priority_bounds.2, ?_, hβ, by linarith only [hρ'], hlarge.2.1,
    divisor_pos d,hlarge.2.2.1, fun i => (hall i).priority_bounds,
    fun i => (hall i).small,fun i => (hall i).errors,?_,rfl,kind_primes⟩
  · rintro (_|i)
    · exact le_rfl
    · exact hmax i
  · intro i hi
    rw [kind_zero i hi]
    exact h.first
end
end Bounty.Regular82.Residue
end SourceRScaleTypesFixed
section SourceRScaleTypesBinary
namespace Bounty.Regular82.Residue
open Real Filter DirectScale
open scoped Classical
noncomputable section
variable {A ρ σ M : ℝ} {τ : ℕ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure BinaryOK (A ρ σ M : ℝ) (τ : ℕ → ℝ) (Q : ℕ)
    (b : ℝ → ℕ) (t : ℝ → ℝ) (K : ℝ) : Prop where
  positive : 0 < K
  small : Small b
  cost : Tiny (fun L => -log (t L))
  test : ∀ᶠ n : ℕ in atTop, 0 < t (log n) ∧ 0 < τ n ∧ τ n ≤ σ ∧
    TestAt A ρ σ M (τ n) K n (b (log n)) 2 Q (t (log n))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_binary (hA : 0 < A) (ρ : ℝ)
    (hσ : 0 < σ) (hσ' : σ ≤ 1/4) (hM : 0 < M)
    (hτ : (∃ t : ℝ, 0 < t ∧ t ≤ σ ∧ ∀ n, τ n = t) ∨
      (∃ b : ℝ, 0 < b ∧ ∀ n, τ n = (log (log n)) ^ (-b)))
    (Q : ℕ) {P : ℕ → Prop} (hp : ∀ᶠ b : ℕ in atTop, P b) :
    ∃ (b : ℝ → ℕ) (t : ℝ → ℝ) (K : ℝ), BinaryOK A ρ σ M τ Q b t K ∧
      ∀ᶠ L : ℝ in atTop, P (b L) := by
  obtain ⟨f,he,hf,ht⟩ := tau_extension hσ hτ
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.1 hp
  have hu : σ ≤ 1 := by linarith
  have hft : ∀ᶠ L in atTop, 0 < f L ∧ f L ≤ 1 :=
    ht.mono fun _ h => ⟨h.1,h.2.trans hu⟩
  obtain ⟨D,⟨K,hK,hb⟩,hd,hD⟩ := ((eventual_binary_bound hA hσ hu M hτ).and
    ((eventually_ge_atTop (d₀:ℝ)).and (eventually_ge_atTop (1:ℝ)))).exists
  let C := entropyConstant 2
  let b := fun L => lengthScale D (f L) (Ent.alpha C)
  let t := fun L => cut 2 (f L) (exp (-(log L ^ M))) (rankRate C (packetB A (b L)))
  have hC : 1 ≤ C := entropyConstant_ge le_rfl
  have hα := Ent.alpha_pos hC
  refine ⟨b,t,K,⟨hK,lengthScale_tiny hD hα hf hft,cut_tiny hA hC hD hM hf hft,?_⟩,?_⟩
  · filter_upwards [hb,sample_growth hf ht] with n hh hg
    rw [he] at hh ⊢
    refine ⟨hh.1,hg.1,hg.2.1,?_⟩
    intro V X Y _ _ _ G W i k hW _ hi hk hX hno h γ θ hl hγ hθ
    exact hh.2 G W i k hW hi hk hX hno h Q γ θ hl hγ hθ
  · filter_upwards [hft] with L hL
    have hl := hd.trans (lengthScale_bounds hD hL.1 hL.2 hα).1
    exact hd₀ _ (Nat.cast_le.mp hl)
end
end Bounty.Regular82.Residue
end SourceRScaleTypesBinary
section SourceRScaleTypesChoose
namespace Bounty.Regular82.Residue
open Real Filter DirectScale
open scoped Classical
noncomputable section
variable {A ρ σ M : ℝ} {τ : ℕ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_types (hA : 0 < A) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hσ : 0 < σ) (hσ' : σ ≤ 1/4) (hM : 0 < M)
    (hτ : (∃ t : ℝ, 0 < t ∧ t ≤ σ ∧ ∀ n, τ n = t) ∨
      (∃ b : ℝ, 0 < b ∧ ∀ n, τ n = (log (log n)) ^ (-b))) (d₀ : ℕ) :
    ∃ s : TypeChoice, 0 < s.K ∧ Small s.H ∧ Small (fun L => s.d L none) ∧ Tiny s.W ∧
      (∀ᶠ L in atTop, 100 ≤ ρ/100 * s.H L) ∧
      ∀ᶠ n : ℕ in atTop, s.Eligible A ρ σ M τ d₀ n := by
  obtain ⟨Q,d,t,hfix⟩ := choose_fixed hA hρ hσ hσ' M d₀
  obtain ⟨b,u,K,hbin,hsize⟩ := choose_binary hA ρ hσ hσ' hM hτ Q
    (large_binary hfix hA hρ hρ')
  obtain ⟨B,hB,hcommon⟩ := Packet.common_cost t hfix.pos
  let C := fun L => B + -log (u L)
  let D := fun L => 2 * (b L : ℝ)
  let W := fun L => loss ρ (C L) (D L)
  let s : TypeChoice := ⟨Q,divisor d,fun L => splice d (b L),W,K⟩
  have hC : Tiny C := (Tiny.const hB).add hbin.cost
  have hD : Tiny D := (Tiny.const (by norm_num : (0:ℝ) ≤ 2)).mul hbin.small.tiny
  have hW : Tiny W := loss_tiny hρ hρ' hC hD
  have hH : Small s.H := length_tiny hbin.small.tiny (divisor d) (Fintype.card (FixedKind Q))
  refine ⟨s,hbin.positive,hH,hbin.small,hW,hsize.mono (fun _ h => h.2.2),?_⟩
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hprio := Packet.uniform_priority_cost (σ := fun _ => σ) hρ hρ' hD
    (Tiny.const (inv_pos.mpr hσ).le) (Eventually.of_forall fun _ => hσ)
  filter_upwards [hlog.eventually hsize,hlog.eventually hprio,
    hlog.eventually (hbin.cost 1 one_pos),hfix.test,hbin.test] with n hs hp hc hf hb
  have hcn : 0 ≤ C (log n) := add_nonneg hB hc.1
  have hdn : 0 ≤ D (log n) := by unfold D; positivity
  obtain ⟨hw,_,hγ⟩ := loss_bounds hρ hρ' hcn hdn
  have hu (h : ℕ) (hh : h ≤ 2 * s.d (log n) none) : (h : ℝ) ≤ D (log n) := by
    change h ≤ 2 * b (log n) at hh
    unfold D
    exact_mod_cast hh
  refine ⟨hs.1,hs.2.1,hw,?_,?_⟩
  · intro h hh
    exact ⟨(hγ h (hu h hh)).1,hp h (hu h hh)⟩
  · have hbase (h : ℕ) (hh : h ≤ 2 * s.d (log n) none) :
        2^h * s.γ (log n) ≤ exp (-(C (log n))) := (hγ h (hu h hh)).2
    obtain ⟨hu',ht'⟩ := hcommon _ hc.1
    rw [neg_neg,exp_log hb.1] at hu'
    intro i
    cases i with
    | none =>
      exact ⟨u (log n),fun h hh => (hbase h hh).trans hu',hb.2.2.2⟩
    | some j =>
      exact ⟨t j,fun h hh => (hbase h hh).trans (ht' j),hf j (τ n) K hb.2.1 hb.2.2.1⟩
end
end Bounty.Regular82.Residue
end SourceRScaleTypesChoose
section SourcePoolDirect
namespace Bounty.Regular82.DirectScale
open Real Filter
open scoped Classical
noncomputable section
variable {ρ σ A M C : ℝ} {τ : ℕ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem direct_strong (hρ : 0 < ρ) (hρ' : ρ < 1/4)
    (hσ : 0 < σ) (hσ' : σ < 1/4) (hA : 0 < A) (hM : 0 < M)
    (hτ : (∃ t : ℝ, 0 < t ∧ t ≤ σ ∧ ∀ n, τ n = t) ∨
      (∃ b : ℝ, 0 < b ∧ ∀ n, τ n = (log (log n)) ^ (-b)))
    (hC : 3 ≤ C) (d₀ : ℕ) :
    ∃ s : Residue.TypeChoice, 0 < s.K ∧ Small s.H ∧ ∀ᶠ n : ℕ in atTop,
      let L := log n
      let k := original A L
      τ n ≤ σ ∧
      (∀ a : ℕ, a ≤ s.H L →
        ((a:ℝ)+2) * log 2 ≤ 3 * L / 8 ∧ 2*(a:ℝ)*log 2 ≤ σ * L/24 ∧
        (a:ℝ)*(-log ρ) ≤ 5*σ*L/6) ∧
      s.Eligible A ρ σ M τ d₀ n ∧
      ∃ J Q R T E f : ℕ,
        let ε := tolerance (ρ/100) J
        SelectionWindow A L ε (s.H L) J Q ∧
        ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (W : Set V),
          W.ncard = n → Pool.Rich5 G W ρ σ →
          Pretrial G W n k (s.H L) J Q R T E f ρ (τ n) C (s.W L)
            (2 * densityCap (s.H L) ε ^ (s.H L)) := by
  obtain ⟨s,hK,hh,_,hw,hm,he⟩ :=
    Residue.choose_types hA hρ (by linarith) hσ hσ'.le hM hτ d₀
  have hs := direct_for_types hρ hρ' hσ hσ' hA hτ hC hh hw hm he
  have hp := Residue.type_priority_cost (s := s) hρ (by linarith) hσ hh
  obtain ⟨t,het,ht',ht⟩ := Residue.tau_extension hσ hτ
  refine ⟨s,hK,hh,?_⟩
  filter_upwards [hs,hp,Residue.sample_growth ht' ht] with n hs' hp' ht₁
  exact ⟨(het n).le.trans ht₁.2.1,hp',hs'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem direct (hρ : 0 < ρ) (hρ' : ρ < 1/4)
    (hσ : 0 < σ) (hσ' : σ < 1/4) (hA : 0 < A) (hM : 0 < M)
    (hτ : (∃ t : ℝ, 0 < t ∧ t ≤ σ ∧ ∀ n, τ n = t) ∨
      (∃ b : ℝ, 0 < b ∧ ∀ n, τ n = (log (log n)) ^ (-b)))
    (hC : 3 ≤ C) (d₀ : ℕ) :
    ∃ s : Residue.TypeChoice, 0 < s.K ∧ ∀ᶠ n : ℕ in atTop,
      let L := log n
      let k := original A L
      s.Eligible A ρ σ M τ d₀ n ∧
      ∃ J Q R T E f : ℕ,
        let ε := tolerance (ρ/100) J
        SelectionWindow A L ε (s.H L) J Q ∧
        ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (W : Set V),
          W.ncard = n → Pool.Rich5 G W ρ σ →
          Pretrial G W n k (s.H L) J Q R T E f ρ (τ n) C (s.W L)
            (2 * densityCap (s.H L) ε ^ (s.H L)) := by
  obtain ⟨s,hK,_,hs⟩ := direct_strong hρ hρ' hσ hσ' hA hM hτ hC d₀
  exact ⟨s,hK,hs.mono fun _ h => h.2.2⟩
end
end Bounty.Regular82.DirectScale
end SourcePoolDirect
section SourceUpdateDirect
namespace Bounty.Regular82.Update
open Control Selection DirectScale Real Filter
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trial_of_local {V : Type} [Fintype V] {G : SimpleGraph V} {W : Set V}
    {n k H J Q R T E f : ℕ} {ρ τ C w F : ℝ}
    (h : Pretrial G W n k H J Q R T E f ρ τ C w F)
    (build : ∀ {P : Type} [Fintype P] (a : Physical G W n k H J Q R T E f ρ τ P),
      ∀ s x, a.Local h.choices.schedule.ready.owners F s x) :
    Trial G W k := by
  obtain ⟨P,hP,⟨a⟩⟩ := physical h.choices h.ready (Nat.zero_lt_of_lt h.large) h.rho
  obtain ⟨A,hA,spec,data,r,v,enc,ho⟩ := a.encode (build a)
  exact a.trial h spec data r v enc ho
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def SingleLists (d₀ : ℕ) : Prop :=
  ∀ {ρ σ A M : ℝ} {τ : ℕ → ℝ} {s : Residue.TypeChoice} {n : ℕ},
    0 < σ → σ < 1/4 → 0 < A → 0 < M → τ n ≤ σ →
    s.Eligible A ρ σ M τ d₀ n →
    ∀ {J Q R T E f : ℕ},
      let L := log n
      let k := original A L
      let H := s.H L
      let ε := tolerance (ρ/100) J
      let F := 2 * densityCap H ε ^ H
      SelectionWindow A L ε H J Q →
      ∀ {V : Type} [Fintype V] {G : SimpleGraph V} {W : Set V},
        Pool.Rich5 G W ρ σ →
        ¬Pool.RefSplit G W ((n:ℝ)^(1-τ n/64)) ((n:ℝ)^(1-τ n/16))
          (s.K * (1 + log (1 / τ n)) * log n) (exp (-(log (log n) ^ M))) →
        ∀ h : Pretrial G W n k H J Q R T E f ρ (τ n) 4 (s.W L) F,
          ∀ {P : Type} [Fintype P] (a : Physical G W n k H J Q R T E f ρ (τ n) P),
            ∀ i x, a.Local h.choices.schedule.ready.owners F i x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trials_of_single {d₀ : ℕ} (build : SingleLists d₀) : Trials := by
  intro ρ σ A M hρ hρ' hσ hσ' hA hM τ hτ
  obtain ⟨s,hK,_,hs⟩ := direct_strong hρ hρ' hσ hσ' hA hM hτ (by norm_num : (3:ℝ) ≤ 4) d₀
  refine ⟨s.K,hK,?_⟩
  filter_upwards [hs] with n hn
  obtain ⟨ht,_,helig,J,Q,R,T,E,f,hsel,hpre⟩ := hn
  intro V _ G W hW hr hno
  exact trial_of_local (hpre G W hW hr)
    (fun a => build hσ hσ' hA hM ht helig hsel hr hno (hpre G W hW hr) a)
end
end Bounty.Regular82.Update
end SourceUpdateDirect
