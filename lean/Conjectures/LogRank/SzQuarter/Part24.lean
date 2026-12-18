import Conjectures.LogRank.SzQuarter.Part23

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.ScaleBundle.Direct
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Bundle

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {s : ℕ}
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {β : I → G → ℝ} {w : ∀ j, W j → ℝ} {p : Fin s → H → ℝ} {y : Fin s → G → ℝ}
  {F α Q R L h t b : ℝ}

lemma block_feasible {x : Space s H → ℝ} (hs : 0 < (s:ℝ)) (ha : 0 < α) (hf : gap ≤ F)
    (ht : firstTests N (tests s C β α F) x 1) (l : Fin s) :
    ∃ u, feasible N C β (α*F) u ∧
      part x l = max (vnorm (part x l)) (interval s) • u := by
  let a := max (vnorm (part x l)) (interval s)
  have hpos := gap_pos.trans_le hf
  have hv := interval_pos hs
  have hu : interval s ≤ a := le_max_right _ _
  have hp := hv.trans_le hu
  have hk : 0 < α*F*interval s := by positivity
  refine ⟨a⁻¹ • part x l,⟨?_,?_⟩,(smul_inv_smul₀ hp.ne' _).symm⟩
  · rw [vnorm_scale,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact le_max_left _ _
  intro i
  have h := ht (l,i)
  rw [tests_mul] at h
  have he := pass_scaled hk.le h
  rw [smul_inv_smul₀ hk.ne',mul_one] at he
  rw [Pass,scale_left,mulVec_smul]
  refine (pass_scaled (inv_pos.mpr hp).le he).mono ?_
  rw [inv_mul_le_iff₀ hp,mul_comm a]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

lemma direct_cap (hs : 0 < (s:ℝ)) (ha : 0 < α) (hf : gap ≤ F) (hq : 0 < Q)
    (hh : 0 < h) (hc : ceiling N Y C β (α*F) w ((F/gap)*h)) :
    Cap N (tests s C β α F) (gauge s Y) F (target (collect s C Q) w (Q/h)) := by
  intro x z hx ht hz
  have hp := gap_pos
  have h₁ := gap_pos.trans_le hf
  have he := combined hq hh (by norm_num : (0:ℝ) ≤ 2) (by positivity) hc
    (fun l => le_max_of_le_left (vnorm_nn (part x l)))
    (block_feasible hs ha hf ht) (max_bound hs hx) (gauge_parts hz)
  exact he.trans_eq (by field_simp)

lemma direct_choice (hs : 0 < (s:ℝ)) (ha : 0 < α) (hf : gap ≤ F) (hq : 0 < Q)
    (hno : ¬Hilbert N Y) (hc : Candidate N Y C β F α Q p y) :
    Chosen N (tests s C β α F) (gauge s Y) (collect s C Q) F (pad p) (pad y) := by
  obtain ⟨w,h,hw,hq',hs',hc',hor⟩ := hc.cert
  have hh := hq.trans_le hq'
  exact ⟨pad_unit hs (fun l => (hc.first l).1),pad_tests hs ha hf hc.first,
    gauge_pad hs hc.second,w,Q/h,hw,div_nonneg hq.le hh.le,(div_le_one hh).mpr hq',
    pad_score hq hh hs',direct_cap hs ha hf hq hh (hor.resolve_right hno),
    fixed_cap hs hq hh hc' hc.first⟩

lemma direct_maps (hs : 0 < (s:ℝ)) (ha : 0 < α) (hf : gap ≤ F) (hq : 0 < Q)
    (hr : 1 ≤ R) (hrl : R ≤ L) (ha' : (s:ℝ)*R/α ≤ L) (hq' : (s:ℝ)*R/Q ≤ L)
    (hc : Bound C R) (hy : ∀ j, Bound (Y.B j) R) (hb : ∀ i, Y.adm (β i)) :
    MapBounds (tests s C β α F) (gauge s Y) (collect s C Q) L :=
  ⟨fun i => (tests_bound hs ha hf (zero_le_one.trans hr) hc hb i).mono ha',
    fun j => (gauge_bound s hr hy j).mono hrl,
    (collect_bound s (zero_le_one.trans hr) hc hq).mono hq'⟩

end Bundle
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleBundle.Linear
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Bundle

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {s : ℕ}
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {β : I → G → ℝ} {w : ∀ j, W j → ℝ} {p : Fin s → H → ℝ} {y : Fin s → G → ℝ}
  {F α Q R L h t b : ℝ}

lemma hilbert_value (hl : Hilbert N Y) (x : G → ℝ) : gaugeValue Y x = vnorm x := by
  refine le_antisymm ?_ (norm_le_value _ _)
  rcases (vnorm_nn x).eq_or_lt with hx|hx
  · rw [vnorm_eq_zero.mp hx.symm,value_zero,vnorm_zero]
  have hh := adm_iff.mp (hl.1 (unitReal x) (unitReal_norm x))
  rwa [unitReal,value_scale,abs_of_pos (inv_pos.mpr hx),inv_mul_le_iff₀ hx,mul_one] at hh

variable [Fintype I]

def firstGauge (C : Matrix (∀ j, W j) (H × G) ℝ) (β : I → G → ℝ) (α : ℝ) :
    Gauge H where
  J := I
  E _ := (∀ j, W j)
  B i := α⁻¹ • insertMap C (β i)

lemma first_adm (hl : Hilbert N Y) (ha : 0 < α) (x : H → ℝ) :
    (firstGauge C β α).adm x ↔ feasible N C β α x := by
  apply and_congr_right
  intro _
  change (∀ i : I, vnorm ((α⁻¹ • insertMap C (β i)) *ᵥ x) ≤ 1) ↔ _
  refine forall_congr' fun i => ?_
  rw [smul_mulVec,insert_mul,vnorm_scale,abs_of_pos (inv_pos.mpr ha),
    inv_mul_le_iff₀ ha,mul_one,Pass,hl.2]

lemma first_bound (hs : 0 < (s:ℝ)) (ha : 0 < α) (hr : 0 ≤ R)
    (ha' : (s:ℝ)*R/α ≤ L) (hc : Bound C R) (hb : ∀ i, Y.adm (β i)) :
    ∀ i, Bound ((firstGauge C β α).B i) L := by
  intro (i : I)
  change Bound (α⁻¹ • insertMap C (β i)) L
  refine Bound.mono ((insert_bound hr hc (hb i).1).scale _) ?_
  rw [abs_of_pos (inv_pos.mpr ha),inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right (le_mul_of_one_le_left hr (card_pos_one hs)) ha.le).trans ha'

lemma hilbert_bound (hl : Hilbert N Y) (ha : 0 < α) (hq : 0 < Q) (hh : 0 < h)
    (hc : ceiling N Y C β α w h) {x : Space s H → ℝ} {z : Space s G → ℝ}
    (hz : vnorm z ≤ 1) (hx : (gauge s (firstGauge C β α)).adm x) :
    |prodVec z x ⬝ᵥ target (exchange (collect s C Q)) w (Q/h)| ≤ 1 := by
  let Y' := firstGauge C β α
  have h₁ : (∑ l, gaugeValue Y (part z l)^2) ≤ 1 := by
    simp only [hilbert_value hl]
    exact parts_le hz
  have h₂ : (∑ l, gaugeValue Y' (part x l)^2) ≤ (1:ℝ)^2 := by
    rw [one_pow]
    exact gauge_parts hx
  have hn (l) : feasible N C β α (normalize Y' (part x l)) :=
    (first_adm hl ha _).mp (normalize_adm _ _)
  rw [exchange_target]
  refine (combined hq hh zero_le_one hh.le hc (fun l => value_nn Y' (part x l))
    (fun l => ⟨_,hn l,(normalize_eq _ _).symm⟩) h₂ h₁).trans_eq ?_
  rw [one_mul,div_self hh.ne']

end Bundle
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleBundle.Reverse
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Bundle

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {s : ℕ}
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {β : I → G → ℝ} {w : ∀ j, W j → ℝ} {p : Fin s → H → ℝ} {y : Fin s → G → ℝ}
  {F α Q R L h t b : ℝ}

variable [Fintype I]

def vacuous (P V : Type) (i : Empty) : Matrix P V ℝ := i.elim

lemma reverse_choice (hl : Hilbert N Y) (hs : 0 < (s:ℝ)) (ha : 0 < α)
    (hf : gap ≤ F) (hq : 0 < Q) (hc : Candidate N Y C β F α Q p y) :
    Chosen N (vacuous _ _) (gauge s (firstGauge C β α)) (exchange (collect s C Q))
      F (pad y) (pad p) := by
  obtain ⟨w,h,hw,hq',hs',hc',_⟩ := hc.cert
  have hh := hq.trans_le hq'
  have hy := pad_unit hs (fun l => (hc.second l).1)
  have hp := gauge_pad hs (fun l => (first_adm hl ha _).mpr (hc.first l))
  refine ⟨hy,fun i => i.elim,hp,w,Q/h,hw,div_nonneg hq.le hh.le,
    (div_le_one hh).mpr hq',?_,?_,?_⟩
  · rw [exchange_target]
    exact pad_score hq hh hs'
  · intro z x hz _ hx
    refine (hilbert_bound hl ha hq hh hc' hz hx).trans ?_
    rw [le_div_iff₀ gap_pos]
    linarith only [gap_pos,hf]
  intro x hx
  exact hilbert_bound hl ha hq hh hc' hy.le hx

lemma reverse_maps (hs : 0 < (s:ℝ)) (ha : 0 < α) (hq : 0 < Q)
    (hr : 1 ≤ R) (hrl : R ≤ L) (ha' : (s:ℝ)*R/α ≤ L) (hq' : (s:ℝ)*R/Q ≤ L)
    (hc : Bound C R) (hb : ∀ i, Y.adm (β i)) :
    MapBounds (vacuous _ _) (gauge s (firstGauge C β α)) (exchange (collect s C Q)) L :=
  ⟨fun i => i.elim,gauge_bound s (hr.trans hrl)
    (first_bound hs ha (zero_le_one.trans hr) ha' hc hb),
    exchange_bound ((collect_bound s (zero_le_one.trans hr) hc hq).mono hq')⟩

lemma reverse_budget {T u v q r : ℕ} (hb : Budget T q u v r F L t)
    (hc : logCard (Fin s → Option I) ≤ T) :
    Budget T q (Fintype.card Empty) (Fintype.card (Fin s → Option I))
      r F L t := by
  refine ⟨hb.large,hb.slack,hb.slack_le,hb.op,hb.op_le,hb.rate,hb.rate_le,hb.tolerance,
    hb.factors,?_,hc,hb.output⟩
  have hh := logCard_le Empty
  have he : 2 + (Fintype.card Empty:ℝ) ≤ T := by
    rw [Fintype.card_empty,Nat.cast_zero]
    linarith only [hb.scale]
  exact hh.trans he

end Bundle
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleBundle.Principle
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Bundle

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {s : ℕ}
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {β : I → G → ℝ} {w : ∀ j, W j → ℝ} {p : Fin s → H → ℝ} {y : Fin s → G → ℝ}
  {F α Q R L h t b : ℝ}

variable {X : Type} [Fintype X] {μ : Law X}

lemma exchange_failure (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (μ : Law X) (b : ℝ) (x : X → H → ℝ) (z : X → G → ℝ) :
    failure μ N (exchange C) b z x = failure μ N C b x z := by
  simp only [failure,Law.prob_E,Pass,exchange_mul]
  exact μ.E_comm μ _

lemma violating {p : X → Fin s → H → ℝ} {y : X → Fin s → G → ℝ}
    (hs : 0 < (s:ℝ)) (hq : 0 < Q) (hm : 100*α ≤ Q*b)
    (hy : ∀ i, 0 < μ i → ∀ l, Y.adm (y i l))
    (hf : t < failure μ N (collect s C Q) b (fun x => pad (p x)) (fun i => pad (y i))) :
    ∃ z : Fin s → G → ℝ, (∀ l, Y.adm (z l)) ∧
      t < μ.prob (fun x => Violates N C α (p x) z) := by
  by_contra! h
  refine hf.not_ge (μ.E_le_of_forall_le fun i hi => ?_)
  exact (μ.prob_mono (fun x hx => pass_pad hq hs hm hx)).trans (h (y i) (hy i hi))

end Bundle

open Bundle

theorem bundle_principle : BundlePrinciple := by
  intro H G I J X _ _ _ _ _ W _ s T u μ N Y C β p y K D f F α Q R L
    hk hd hf hu ht hh hg hr hs hs' ha hq hm hrl ha' hq' hb hb' hc hy hn hβ hx
  have hH := card_space s hk hd hs' hh
  have hG := card_space s hk hd hs' hg
  have hN : ∀ j, Bound (N.B j) L := fun j => (hn j).mono hrl
  refine violating (y := y) hs hq hm (fun i hi => (hx i hi).second) ?_
  by_cases hl : Hilbert N Y
  · rw [← exchange_failure]
    exact selected_escape hk hd hf hu ht hG hH (reverse_budget hb hb')
      (reverse_maps hs ha hq hr hrl ha' hq' hc hβ) hN
      (fun x h => reverse_choice hl hs ha hb.slack hq (hx x h))
  exact selected_escape hk hd hf hu ht hH hG hb
    (direct_maps hs ha hb.slack hq hr hrl ha' hq' hc hy hβ) hN
    (fun x h => direct_choice hs ha hb.slack hq hl (hx x h))

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.BundleStep
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable {H G P X : Type} [Fintype H] [Fintype G] [Fintype P] [Fintype X]
  {W : P → Type} [∀ i, Fintype (W i)]
  {N : Gauge (∀ i, W i)} {Y : Gauge G} {C : Matrix (∀ i, W i) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ} {w : ∀ i, W i → ℝ}
variable {k : ℕ}

namespace Regime

variable (r : Regime K D R e τ F d S J u q selectionPower)

include r

lemma stack_growth : (stackBudget S:ℝ)^128 ≤ K^((e/8)/32) := by
  rw [stackBudget,Nat.cast_pow,← pow_mul]
  exact (pow_le_pow_right₀ r.one (by decide : 400000*128 ≤ selectionPower)).trans r.growth

lemma samples_le : (sampleCount S:ℝ) ≤ K := by
  have hk : 1 ≤ K := by linarith only [r.size]
  refine ((r.samples_fit.upper (by decide)).trans r.growth).trans ?_
  exact (rpow_le_rpow_of_exponent_le hk
    (by linarith only [r.prob_le] : (e/8)/32 ≤ 1)).trans_eq (rpow_one _)

lemma stack_fit (o : Operators N Y C K D R S)
    (hk : k ≤ rounds S) (hl : logCard l ≤ listCost S k) :
    Budget (stackBudget S) q (Fintype.card (Fin (sampleCount S) × l))
      (Fintype.card (Fin (sampleCount S) → Option Y.J)) (Fintype.card N.J)
      F (stackLimit S) (rate u D (e/8)) := by
  have hb : (10:ℝ)^100 ≤ stackBudget S := r.big.trans r.stack_big
  have h₁ : 1 ≤ R := by linarith only [r.op]
  have h₂ : 0 ≤ rate u D (e/8) := by
    have he := r.prob
    have hd : 0 < D := zero_lt_one.trans_le r.dim
    unfold rate
    positivity
  refine ⟨by exact_mod_cast hb,r.slack,r.slack_le.trans r.stack_big,
    h₁.trans r.stack_lower,r.stack_size,h₂,r.rate_le.trans r.stack_big,
    r.precision_inv.trans r.stack_big,r.factor.trans r.stack_big,?_,?_,
    o.output.trans r.stack_big⟩
  · rw [stackBudget,Nat.cast_pow]
    exact (r.samples_fit.finType.prodType (r.list_small hk hl)).upper (by decide)
  rw [stackBudget,Nat.cast_pow]
  have hy := Fits.small r.two (logCard_nn Y.J) o.second
  exact (r.samples_fit.finFun hy.optType r.four).upper (by decide)

omit r in
theorem bundle_at (r : Regime K D R e τ F d S J u (Fintype.card P) selectionPower)
    (o : Operators N Y C K D R S)
    (hk : k ≤ rounds S) (hl : logCard l ≤ listCost S k)
    (ha : ∀ i, Y.adm (family l i))
    (μ : Law X) {j : Fin (J+1)}
    {p : X → Fin (sampleCount S) → H → ℝ} {y : X → Fin (sampleCount S) → G → ℝ}
    (hp : ∀ x, 0 < μ x → Candidate N Y C (family l) F (d*F^j.val)
      (levelScore τ F j) (p x) (y x)) :
    ∃ b : Fin (sampleCount S) → G → ℝ, (∀ i, Y.adm (b i)) ∧
      exp (-(K^(e/8)/2)) < μ.prob (fun x => Violates N C (d*F^j.val) (p x) b) := by
  have hi : 1/(d*F^j.val) ≤ S :=
    (one_div_le_one_div_of_le r.tol (r.alpha_lower j)).trans r.tol_inv
  have ht : 1/levelScore τ F j ≤ S :=
    (one_div_le_one_div_of_le r.signal (r.level_lower j)).trans r.signal_inv
  exact bundle_principle r.size r.dim (by have := r.prob; positivity)
    r.power r.stack_growth o.left o.right (by linarith only [r.op]) r.samples_pos
    r.samples_le (r.alpha_pos j) (r.level_pos j) ((mul_assoc _ _ _).symm.le.trans (r.margin j (Nat.le_of_lt_succ j.isLt)))
    r.stack_lower (r.input_cost (r.alpha_pos j) hi) (r.input_cost (r.level_pos j) ht)
    (r.stack_fit o hk hl) (r.swapped_count hk hl) o.op o.ybound o.nbound ha hp

end Regime

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Events
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I : Type} [Fintype X] [Fintype I] {μ ν : Law X}
  {P Q : X → Prop} {a z : ℝ}

lemma union_prob (μ : Law X) (P : I → X → Prop) :
    μ.prob (fun x => ∃ i, P i x) ≤ ∑ i, μ.prob (P i) := by
  unfold Law.prob
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have hn (i : I) (_ : i ∈ univ) : 0 ≤ if P i x then μ x else 0 := by
    split <;> [exact μ.nn _; exact le_rfl]
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    exact (ite_eq_left hi : (if P i x then μ x else 0) = μ x).symm.le.trans
      (single_le_sum hn (mem_univ i))
  exact sum_nonneg hn

lemma union_cost [Nonempty I] (h : Change μ ν a)
    {P : I → X → Prop} (hp : ∀ i, μ.prob (P i) ≤ exp (-z)) :
    ν.prob (fun x => ∃ i, P i x) ≤ exp (a + logCard I - z) := by
  refine (h.prob _).trans (le_trans (mul_le_mul_of_nonneg_left
    ((union_prob _ _).trans (sum_le_sum (s := univ) (fun i _ => hp i))) (exp_pos _).le) ?_)
  have hi : (Fintype.card I:ℝ) ≤ exp (logCard I) := (log_le_iff_le_exp (by positivity)).mp card_log
  rw [sum_const,card_univ,nsmul_eq_mul,sub_eq_add_neg,exp_add,exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (exp_pos _).le) (exp_pos _).le

lemma keep_good (ha : 2 ≤ a) (hp : exp (-(a/2)) < μ.prob P)
    (hq : μ.prob Q ≤ exp (-a)) :
    ∃ ν, Change μ ν a ∧ ∀ x, 0 < ν x → P x ∧ ¬Q x := by
  let U := fun x => P x ∧ ¬ Q x
  have h₁ := (μ.prob_mono (P := P) (Q := fun x => U x ∨ Q x)
    (fun x hx => or_iff_not_imp_right.mpr fun hn => ⟨hx,hn⟩)).trans (prob_union μ U Q)
  have h₂ : 2*exp (-a) ≤ exp (-(a/2)) := by
    have he : 2 ≤ exp (a/2) := by linarith only [ha,add_one_le_exp (a/2)]
    refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  have hU : exp (-a) ≤ μ.prob U := by linarith only [hp,hq,h₁,h₂]
  have h₃ := (exp_pos _).trans_le hU
  refine ⟨μ.condition U,(change_condition _ h₃).mono ?_,
    fun x hx => ((μ.condition_pos_iff _ h₃ x).mp hx).2⟩
  have hh := log_le_log (exp_pos _) hU
  rw [log_exp] at hh
  linarith only [hh]

def cost (K e : ℝ) (k : ℕ) := (k:ℝ)*(4*K^(e/8))

namespace Regime

variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable {k : ℕ} (r : Regime K D R e τ F d S J u q selectionPower)

include r

lemma margin_cost : (S:ℝ)^129 ≤ K^(e/8) := by
  have he : (e/8)/32 ≤ e/8 := by linarith only [r.prob]
  exact ((pow_le_pow_right₀ r.one (by decide : 129 ≤ selectionPower)).trans r.growth).trans
    (rpow_le_rpow_of_exponent_le (by linarith only [r.size]) he)

lemma experiment_big : 100 ≤ K^(e/8) :=
  r.hundred.trans ((r.major (by decide)).trans r.margin_cost)

lemma level_cost : log (Fintype.card (Fin (J+1))) ≤ K^(e/8) := by
  have hh : Fits (S:ℝ) (J+1:ℕ) 2 := by
    rw [Nat.cast_succ]
    exact (Fits.small r.two (Nat.cast_nonneg _ ) r.layers).add (Fits.one r.two)
  exact card_log.trans ((hh.finType.upper (by decide)).trans r.margin_cost)

lemma charge (hk : k ≤ rounds S) :
    cost K e k + K^(e/8) + logCard (Signs (signCount S)) - K^(e/3) ≤ -(K^(e/8)) := by
  let a := K^(e/8)
  have hbig : 100 ≤ a := r.experiment_big
  have hp : 0 ≤ a := by linarith only [hbig]
  have hb : 100*(k:ℝ) ≤ a := by
    have hh : (k:ℝ) ≤ (S:ℝ)^128 := by exact_mod_cast hk
    refine (mul_le_mul r.hundred hh (by positivity) r.positive.le).trans ?_
    rw [← pow_succ']
    exact r.margin_cost
  have hs : logCard (Signs (signCount S)) ≤ a := r.signs_cost.trans
    ((pow_le_pow_right₀ r.one (by decide)).trans r.margin_cost)
  have hh : a^2 ≤ K^(e/3) := by
    unfold a
    rw [← rpow_mul_natCast (by linarith only [r.size] : 0 ≤ K)]
    apply rpow_le_rpow_of_exponent_le (by linarith only [r.size])
    push_cast
    linarith only [r.prob]
  change (k:ℝ)*(4*a)+a+logCard (Signs (signCount S))-K^(e/3) ≤ -a
  linarith only [mul_le_mul_of_nonneg_right hb hp,hs,hh,
    mul_le_mul_of_nonneg_right hbig hp,hp]

lemma charge_next (k : ℕ) : cost K e k + K^(e/8) + K^(e/8) ≤ cost K e (k+1) := by
  unfold cost
  rw [Nat.cast_succ]
  linarith only [r.experiment_big]

end Regime

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Restriction
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable {H G P X : Type} [Fintype H] [Fintype G] [Fintype P] [Fintype X]
  {W : P → Type} [∀ i, Fintype (W i)]
  {N : Gauge (∀ i, W i)} {Y : Gauge G} {C : Matrix (∀ i, W i) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ}
variable {μ ν : Law X} {v : X → H → ℝ} {y : X → G → ℝ}
  {w : X → ∀ i, W i → ℝ} {k : ℕ}
  {c : ∀ x, Cover (Cᵀ *ᵥ product (w x)) τ S}

def Rare (μ : Law X) (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (v : X → H → ℝ) (K e d : ℝ) : Prop :=
  ∀ b, Y.adm b → μ.prob (fun x => ¬ Pass N C d (v x) b) ≤ exp (-(K^(e/3)))

lemma feasible_add {x : H → ℝ} {A : Directions G (signCount S)}
    (hx : feasible N C (family l) d x)
    (h : ¬ ∃ i, ¬ Pass N C d x (direction Y A i)) :
    feasible N C (family (addList l Y A)) d x := by
  refine ⟨hx.1,?_⟩
  rintro ⟨b,hb⟩
  rcases mem_union.mp hb with hi|hi
  · exact hx.2 ⟨_,hi⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  exact by_contra fun he => h ⟨i,he⟩

namespace Regime

variable (r : Regime K D R e τ F d S J u (Fintype.card P) selectionPower)

structure Stage (μ ν : Law X) (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (v : X → H → ℝ)
    {w : X → ∀ i, W i → ℝ} (c : ∀ x, Cover (Cᵀ *ᵥ product (w x)) τ S)
    (k : ℕ) (l : Family G) : Prop where
  likelihood : Change μ ν (cost K e k)
  count : logCard l ≤ listCost S k
  adm : ∀ i, Y.adm (family l i)
  valid : ∀ x, 0 < ν x → feasible N C (family l) d (v x)
  spent : ∀ x, 0 < ν x → r.aggregate N Y C l (c x) + k*mesh S ≤ (S:ℝ)^110

include r in
lemma good_list (h : Rare μ N Y C v K e d)
    (hk : k ≤ rounds S) (hν : Change μ ν (cost K e k + K^(e/8)))
    (A : Directions G (signCount S)) :
    ν.prob (fun x => ∃ i, ¬Pass N C d (v x) (direction Y A i)) ≤ exp (-(K^(e/8))) := by
  have hh := union_cost hν (P := fun i x => ¬Pass N C d (v x) (direction Y A i))
    (fun i => h _ (direction_adm _ _ i))
  exact hh.trans (exp_le_exp.mpr (r.charge hk))

lemma start (o : Operators N Y C K D R S)
    (hv : ∀ x, 0 < μ x → vnorm (v x) ≤ 1)
    (hw : ∀ x, 0 < μ x → N.adm (product (w x)))
    (c : ∀ x, Cover (Cᵀ *ᵥ product (w x)) τ S) :
    r.Stage μ μ N Y C v c 0 ∅ := by
  refine ⟨fun x => ?_,?_,fun i => False.elim (notMem_empty _ i.property),?_,?_⟩
  · simp [cost]
  · simp only [logCard,Fintype.card_coe,card_empty,Nat.cast_zero,add_zero,listCost,
      zero_mul]
    exact (log_le_self (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)
  · exact fun x hx => ⟨hv x hx,fun i => False.elim (notMem_empty _ i.property)⟩
  intro x hx
  rw [Nat.cast_zero,zero_mul,add_zero]
  exact r.aggregate_upper N Y C _ _ (o.witness r.radius.le (hw x hx))

lemma restrict (o : Operators N Y C K D R S)
    (hcase : R < levelScore τ F (J+1) ∨ Hilbert N Y)
    (hy : ∀ x, 0 < μ x → Y.adm (y x))
    (hw : ∀ x, 0 < μ x → N.adm (product (w x)))
    (hs : ∀ x, 0 < μ x → τ ≤ |product (w x) ⬝ᵥ (C *ᵥ prodVec (v x) (y x))|)
    (h : Rare μ N Y C v K e d)
    (hk : k ≤ rounds S) (st : r.Stage μ ν N Y C v c k l) :
    ∃ ν' l', r.Stage μ ν' N Y C v c (k+1) l' := by
  let L := fun (j : Fin (J+1)) x =>
    selectedLevel N Y C l (Cᵀ *ᵥ product (w x)) τ F d j
  have hlev (x) (hx : 0 < ν x) : ∃ j, L j x := by
    have hm := st.likelihood.ac x hx
    exact r.selection_ready o hcase (st.valid x hx) (hy x hm) (hw x hm) (hs x hm)
  obtain ⟨j,ρ,hρ,hj⟩ := common_event hlev
  have hρ' := st.likelihood.trans (hρ.mono r.level_cost)
  have hch (x) : ∃ p y', 0 < ρ x →
      Candidate N Y C (family l) F (d*F^j.val) (levelScore τ F j) p y' ∧
        r.improves N Y C l (c x) j p := by
    by_cases hx : 0 < ρ x
    · obtain ⟨p,y',hp⟩ := r.pick o (hw x (hρ'.ac x hx)) (c x) (j := j) (hj x hx)
      exact ⟨p,y',fun _ => hp⟩
    exact ⟨0,0,fun he => (hx he).elim⟩
  choose p y' hp using hch
  obtain ⟨b,hb,hb'⟩ := r.bundle_at o hk st.count st.adm ρ (j := j)
    (p := p) (y := y') (fun x hx => (hp x hx).1)
  obtain ⟨A,a,he⟩ := canonical_list hb r.mesh_pos r.mesh_le r.samples_pos r.signs_large
  obtain ⟨ν',hν',hgood⟩ := keep_good (by linarith only [r.experiment_big] : 2 ≤ K^(e/8))
    hb' (r.good_list h hk hρ' A)
  refine ⟨ν',addList l Y A,(hρ'.trans hν').mono (r.charge_next k),
    r.next_count st.count Y A,family_adm st.adm A,?_,?_⟩
  · exact fun x hx => feasible_add (st.valid x (hρ.ac x (hν'.ac x hx))) (hgood x hx).2
  intro x hx
  have hh := (hp x (hν'.ac x hx)).2 b A a he (hgood x hx).1
  have hprev := st.spent x (hρ.ac x (hν'.ac x hx))
  rw [Nat.cast_succ]
  linarith only [hh,hprev]

end Regime

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Fixed
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

def Fixed : Prop :=
  ∀ {X H G P : Type} [Fintype X] [Fintype H] [Fintype G] [Fintype P]
    {W : P → Type} [∀ i, Fintype (W i)] {S J u : ℕ}
    {K D R e τ F d : ℝ} {μ : Law X} {Y : Gauge G} {N : Gauge (∀ i, W i)}
    {C : Matrix (∀ i, W i) (H × G) ℝ}
    {v : X → H → ℝ} {y : X → G → ℝ} {w : X → ∀ i, W i → ℝ},
    Regime K D R e τ F d S J u (Fintype.card P) selectionPower →
    Operators N Y C K D R S →
    (R < levelScore τ F (J+1) ∨ Hilbert N Y) →
    (∀ x, 0 < μ x → vnorm (v x) ≤ 1 ∧ Y.adm (y x) ∧ N.adm (product (w x)) ∧
        τ ≤ |product (w x) ⬝ᵥ (C *ᵥ prodVec (v x) (y x))|) →
      ∃ b, Y.adm b ∧ exp (-(K^(e/3))) < μ.prob (fun x => ¬ Pass N C d (v x) b)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Selection
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable {H G P X : Type} [Fintype H] [Fintype G] [Fintype P] [Fintype X]
  {W : P → Type} [∀ i, Fintype (W i)]
  {N : Gauge (∀ i, W i)} {Y : Gauge G} {C : Matrix (∀ i, W i) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ}
variable {μ ν : Law X} {v : X → H → ℝ} {y : X → G → ℝ}
  {w : X → ∀ i, W i → ℝ} {k : ℕ}
  {c : ∀ x, Cover (Cᵀ *ᵥ product (w x)) τ S}

set_option maxRecDepth 4096 in
theorem Regime.stop (r : Regime K D R e τ F d S J u (Fintype.card P) selectionPower)
    (o : Operators N Y C K D R S)
    (hcase : R < levelScore τ F (J+1) ∨ Hilbert N Y)
    (hv : ∀ x, 0 < μ x → vnorm (v x) ≤ 1)
    (hy : ∀ x, 0 < μ x → Y.adm (y x))
    (hw : ∀ x, N.adm (product (w x)))
    (hs : ∀ x, 0 < μ x → τ ≤ |product (w x) ⬝ᵥ (C *ᵥ prodVec (v x) (y x))|) :
    ¬ Rare μ N Y C v K e d := by
  intro h
  have hh (x) := r.cover_exists o.left o.right (o.witness r.radius.le (hw x))
  let c : ∀ x, Cover (Cᵀ *ᵥ product (w x)) τ S := fun x => Classical.choice (hh x)
  have hi (m : ℕ) (hm : m ≤ rounds S) :
      ∃ ν l, r.Stage μ ν N Y C v c m l := by
    induction m with
    | zero => exact ⟨μ,∅,r.start o hv (fun x _ => hw x) c⟩
    | succ m ih =>
      have hm' : m ≤ rounds S := (Nat.le_succ m).trans hm
      obtain ⟨ν,l,st⟩ := ih hm'
      exact r.restrict o hcase hy (fun x _ => hw x) hs h hm' st
  obtain ⟨ν,l,st⟩ := hi (rounds S) le_rfl
  obtain ⟨x,hx⟩ := ν.exists_pos
  exact r.enough_rounds.not_ge
    ((le_add_of_nonneg_left (r.aggregate_nn N Y C l (c x))).trans (st.spent x hx))

theorem fixed : Fixed := by
  intro X H G P _ _ _ _ W _ S J u K D R e τ F d μ Y N C v y w r o hcase hdata
  obtain ⟨x₀,hx₀⟩ := μ.exists_pos
  let w' := fun x => if 0 < μ x then w x else w x₀
  have hw (x) : N.adm (product (w' x)) := by
    unfold w'
    split
    next hx => exact (hdata x hx).2.2.1
    exact (hdata x₀ hx₀).2.2.1
  have hs (x) (hx : 0 < μ x) :
      τ ≤ |product (w' x) ⬝ᵥ (C *ᵥ prodVec (v x) (y x))| := by
    rw [show w' x = w x from ite_eq_left hx]
    exact (hdata x hx).2.2.2
  have h := r.stop o hcase (fun x hx => (hdata x hx).1)
    (fun x hx => (hdata x hx).2.1) hw hs
  unfold Rare at h
  push Not at h
  exact h

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleSample.Window
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace TransferSize

variable {K e m y c : ℝ} {n a : ℕ}

def cap (m : ℝ) : ℝ := 10^100*m^3

lemma cap_large (h : 2 ≤ m) : 10^100 ≤ cap m :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith : 1 ≤ m))

lemma cap_self (h : 2 ≤ m) : m ≤ cap m := by
  have hh : 1 ≤ m := by linarith
  exact (le_self_pow₀ hh (by decide : 3 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

lemma cap_three (h : 2 ≤ m) : 3 ≤ cap m :=
  (by norm_num : (3:ℝ) ≤ 10^100).trans (cap_large h)

lemma large_log (hc : 0 < c) (ha : 10^100 ≤ c*2^a) (hm : 2 ≤ m)
    (he : 0 < e) (hinv : 1/e ≤ m) (hy : m^((a+4)*2) ≤ y) :
    cap m ≤ y*(c*e) ∧ log y ≤ y*(c*e) := by
  have hp : 0 < m := by linarith
  have h₁ : 1 ≤ m := by linarith
  have hy' : 0 < y := (by positivity : 0 < m^((a+4)*2)).trans_le hy
  have hsq : m^(a+4) ≤ √y := by
    rwa [le_sqrt (by positivity) hy'.le,← pow_mul]
  have hs : 1 ≤ √y := (one_le_pow₀ h₁).trans hsq
  have h₂ := ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hm a) hc.le)
  have h₃ := (div_le_iff₀ he).mp hinv
  have hb : cap m ≤ c*e*√y := by
    calc
      cap m ≤ c*m^a*m^3 := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ ≤ c*m^a*m^3*(m*e) := le_mul_of_one_le_right (by positivity) h₃
      _ = c*e*m^(a+4) := by rw [pow_add]; ring
      _ ≤ c*e*√y := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hh := mul_le_mul_of_nonneg_right hb (sqrt_nonneg y)
  rw [mul_assoc (c*e),mul_self_sqrt hy'.le,mul_comm (c*e)] at hh
  refine ⟨(le_mul_of_one_le_right (by linarith [cap_three hm] : 0 ≤ cap m) hs).trans hh,?_⟩
  have hl := log_le_rpow_div hy'.le (by norm_num : (0:ℝ)<1/2)
  rw [← sqrt_eq_rpow] at hl
  exact (show log y ≤ 2 * √y by linarith only [hl]).trans
    ((mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 3).trans (cap_three hm))
      (sqrt_nonneg y)).trans hh)

structure Window (n : ℕ) (K e m c : ℝ) (S : ℕ) : Prop where
  big : (10:ℝ)^100 ≤ S
  base : m ≤ S
  count : K^(c*e) ≤ S
  log_le : log K ≤ S
  growth : (S:ℝ)^n ≤ K^((e/8)/32)
  pay : ∀ z : ℝ, 0 < z → log z ≤ cap m → z ≤ S

lemma range_window (hK : 2 ≤ K) (hm : 2 ≤ m) (he : 0 < e) (hinv : 1/e ≤ m)
    (hc : 0 < c) (ha : 10^100 ≤ c*2^a) (hn : c*(2*n:ℝ) ≤ 1/256)
    (hg : m^((a+4)*2) ≤ log K) : ∃ S : ℕ, Window n K e m c S := by
  have hk : 1 ≤ K := by linarith
  have hp : 0 < K := by linarith
  obtain ⟨hu,hl⟩ := large_log hc ha hm he hinv hg
  let Q := K^(c*e)
  have hq : cap m ≤ Q := hu.trans ((le_add_of_nonneg_right zero_le_one).trans
    ((add_one_le_exp _).trans_eq (rpow_def_of_pos hp _).symm))
  have h₂ : 3 ≤ Q := (cap_three hm).trans hq
  have h₁ : 0 < log K := (by positivity : 0 < m^((a+4)*2)).trans_le hg
  have hh := Nat.le_ceil Q
  refine ⟨⌈Q⌉₊,(cap_large hm).trans (hq.trans hh),(cap_self hm).trans (hq.trans hh),hh,
    ?_,?_,?_⟩
  · exact (((log_le_iff_le_exp h₁).mp hl).trans_eq (rpow_def_of_pos hp _).symm).trans hh
  · have hs : (⌈Q⌉₊:ℝ) ≤ Q^2 := by
      have hh' := Nat.ceil_lt_add_one (by linarith : 0 ≤ Q)
      nlinarith only [h₂,hh']
    refine (pow_le_pow_left₀ (by positivity) hs n).trans ?_
    unfold Q
    rw [← pow_mul,← rpow_mul_natCast hp.le]
    apply rpow_le_rpow_of_exponent_le hk
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hn he.le]
  intro z hz hz'
  exact (((log_le_iff_le_exp hz).mp (hz'.trans hu)).trans_eq (rpow_def_of_pos hp _).symm).trans hh

end TransferSize
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleSample.Sizes
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace TransferSize

structure Sizes (D R e ξ τ m : ℝ) : Prop where
  dim : 1 ≤ D
  op : 4 ≤ R
  prob : 0 < e
  prob_le : e ≤ 1
  expo : 0 ≤ ξ
  expo_le : ξ ≤ 1
  signal : 0 < τ
  signal_le : τ ≤ 1
  base : 2 ≤ m
  dim_le : D + 1 ≤ m
  inv : 1/e ≤ m
  exponent : 1 + 1/ξ ≤ m
  ratio : log (R/τ) ≤ m

variable {D R e ξ τ m q : ℝ}

lemma sizes (hd : 1 ≤ D) (hr : 4 ≤ R) (he : 0 < e) (he' : e ≤ 1)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ 1) (ht : 0 < τ) (ht' : τ ≤ 1) (hq : 0 ≤ q) :
    let m := 2 + D + q + 1/e + 1/ξ + log (2*R/τ)
    Sizes D R e ξ τ m ∧ q ≤ m := by
  have hp : 0 < R := by linarith
  have hh := log_nonneg ((one_le_div ht).mpr (by linarith : τ ≤ R))
  have hl : log (R/τ) ≤ log (2*R/τ) := log_le_log (by positivity)
    (div_le_div_of_nonneg_right (by linarith) ht.le)
  have hi : 0 ≤ 1/e := by positivity
  have hy : 0 ≤ 1/ξ := by positivity
  dsimp only
  refine ⟨⟨hd,hr,he,he',hx,hx',ht,ht',?_,?_,?_,?_,?_⟩,?_⟩ <;> linarith

namespace Sizes

lemma rp (h : Sizes D R e ξ τ m) : 0 < R := by linarith only [h.op]
lemma mp (h : Sizes D R e ξ τ m) : 0 < m := by linarith only [h.base]

lemma tr (h : Sizes D R e ξ τ m) : τ ≤ R := by linarith only [h.op,h.signal_le]

lemma log_ratio (h : Sizes D R e ξ τ m) : 0 ≤ log (R/τ) :=
  log_nonneg ((one_le_div h.signal).mpr h.tr)

lemma log_R (h : Sizes D R e ξ τ m) : log R ≤ m := by
  refine (log_le_log h.rp ?_).trans h.ratio
  exact (le_div_iff₀ h.signal).mpr (mul_le_of_le_one_right h.rp.le h.signal_le)

lemma log_signal (h : Sizes D R e ξ τ m) : log (1/τ) ≤ m := by
  have ht := h.signal
  exact (log_le_log (by positivity)
    (div_le_div_of_nonneg_right (by linarith only [h.op] : 1 ≤ R) ht.le)).trans h.ratio

lemma exponent_lb (h : Sizes D R e ξ τ m) : 1 ≤ 1 + 1/ξ :=
  le_add_of_nonneg_right (div_nonneg zero_le_one h.expo)

end Sizes

set_option maxRecDepth 4096 in
lemma window_choice (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c < 1/1000 ∧ ∃ L : ℕ,
      ∀ {K e m : ℝ}, 2 ≤ K → 2 ≤ m → 0 < e → 1/e ≤ m →
      m^L ≤ log K → ∃ S : ℕ, Window n K e m c S := by
  let c : ℝ := 1/(2000*(n+1:ℝ))
  have hc : 0 < c := by unfold c; positivity
  have hn : c*(2*n:ℝ) ≤ 1/256 := by
    dsimp [c]
    field_simp
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (10^100/c) (by norm_num : (1:ℝ)<2)
  have ha' : 10^100 ≤ c*2^a := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp ha |>.le
  refine ⟨c,hc,?_,(a+4)*2,fun hk hm he hi => range_window hk hm he hi hc ha' hn⟩
  dsimp [c]
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) n]

end TransferSize
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleSample.Levels
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace TransferSize

def step (ξ : ℝ) := gap * exp (1000/ξ)

def bits (ξ : ℝ) := ⌈5000 * (1 + 1/ξ)⌉₊

def layers (R ξ τ : ℝ) := ⌊ξ*log (R/τ)/1000⌋₊

lemma step_pos (ξ : ℝ) : 0 < step ξ := mul_pos gap_pos (exp_pos _)

lemma step_gap {ξ : ℝ} (hx : 0 ≤ ξ) : gap ≤ step ξ :=
  le_mul_of_one_le_right gap_pos.le (one_le_exp_iff.mpr (by positivity))

lemma log_gap : log gap ≤ 300 := by
  rw [gap,log_pow]
  push_cast
  linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 10)]

lemma log_step (ξ : ℝ) : log (step ξ) ≤ 1000*(1 + 1/ξ) := by
  rw [step,log_mul gap_pos.ne' (exp_pos _).ne',log_exp]
  simp only [div_eq_mul_inv]
  linarith only [log_gap]

lemma step_power {ξ : ℝ} (hx : 0 ≤ ξ) : step ξ ^ 2 ≤ (2:ℝ)^bits ξ := by
  have hp := step_pos ξ
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  have hh := mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg (α := ℝ) (bits ξ))
  have hb : 5000*(1+1/ξ) ≤ (bits ξ : ℝ) := Nat.le_ceil _
  have ht : 0 ≤ 1/ξ := by positivity
  push_cast
  linarith only [hh,hb,ht,log_step ξ]

lemma bits_upper {ξ : ℝ} (hx : 0 ≤ ξ) : (bits ξ : ℝ) ≤ 5001*(1+1/ξ) := by
  have ht : 0 ≤ 1/ξ := by positivity
  have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 5000*(1+1/ξ))
  unfold bits
  linarith only [ht,hh]

namespace Sizes

variable {D R e ξ τ m : ℝ}

lemma layers_bound (h : Sizes D R e ξ τ m) :
    (layers R ξ τ : ℝ) ≤ ξ*log (R/τ)/1000 :=
  Nat.floor_le (div_nonneg (mul_nonneg h.expo h.log_ratio) (by norm_num))

lemma layers_le (h : Sizes D R e ξ τ m) : (layers R ξ τ : ℝ) ≤ m := by
  have he := mul_le_of_le_one_left h.log_ratio h.expo_le
  linarith only [h.layers_bound,he,h.log_ratio,h.ratio]

lemma terminal (h : Sizes D R e ξ τ m) (hx : 0 < ξ) :
    R < levelScore τ (step ξ) (layers R ξ τ + 1) := by
  have ht := h.signal
  have hr := h.rp
  rw [levelScore,mul_comm τ,← div_lt_iff₀ ht,step,mul_div_cancel_left₀ _ gap_pos.ne',
    ← log_lt_log_iff (by positivity) (by positivity),log_pow,log_exp]
  rw [← mul_div_assoc,lt_div_iff₀ hx]
  push_cast
  unfold layers
  linarith only [Nat.lt_floor_add_one (ξ*log (R/τ)/1000)]

lemma loss (h : Sizes D R e ξ τ m) {j : ℕ} (hj : j ≤ layers R ξ τ) :
    (τ/R)^ξ * gap^j ≤ 1 := by
  have ht := h.signal
  have hr := h.rp
  have hp := gap_pos
  have hh : (j:ℝ) ≤ ξ*log (R/τ)/1000 := (Nat.cast_le.mpr hj).trans h.layers_bound
  have hl := mul_le_mul_of_nonneg_left log_gap (Nat.cast_nonneg (α := ℝ) j)
  rw [← log_le_log_iff (by positivity) zero_lt_one,log_mul (by positivity) (by positivity),
    log_rpow (by positivity),log_pow,log_one,← inv_div,log_inv]
  linarith only [hh,hl,Nat.cast_nonneg (α := ℝ) j]

lemma step_cap (h : Sizes D R e ξ τ m) :
    log (step ξ) ≤ cap m ∧ log (step ξ ^ layers R ξ τ) ≤ cap m := by
  have hm : 1 ≤ m := by linarith only [h.base]
  have h₁ : 0 < m := h.mp
  have hh := (log_step ξ).trans (mul_le_mul_of_nonneg_left h.exponent (by norm_num))
  have hu : 1000*m*m ≤ cap m := by
    unfold cap
    rw [mul_assoc,← sq,pow_succ m 2,mul_comm (m^2),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hm]) (sq_nonneg m)
  refine ⟨hh.trans ((le_mul_of_one_le_right (by positivity) hm).trans hu),?_⟩
  rw [log_pow,mul_comm]
  exact (mul_le_mul hh h.layers_le (by positivity) (by positivity)).trans hu

end Sizes
end TransferSize
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleSample.Tolerance
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace TransferSize

def cost : ℝ := 10^92

def penalty (D e ξ : ℝ) := (D+1)*(1+1/ξ)/e

def tolerance (D R e ξ τ : ℝ) :=
  τ*(τ/R)^ξ*exp (-cost * penalty D e ξ)

lemma cost_pos : 0 < cost := by norm_num [cost]

namespace Sizes

variable {D R e ξ τ m : ℝ}

lemma penalty_lb (h : Sizes D R e ξ τ m) : 1 ≤ penalty D e ξ := by
  rw [penalty,one_le_div h.prob]
  exact h.prob_le.trans (one_le_mul_of_one_le_of_one_le (by linarith only [h.dim])
    h.exponent_lb)

lemma penalty_ub (h : Sizes D R e ξ τ m) : penalty D e ξ ≤ m^3 := by
  have hp : 0 ≤ D + 1 := by linarith only [h.dim]
  have h₁ := zero_le_one.trans h.exponent_lb
  have h₂ := h.mp
  have h₃ := h.prob
  rw [penalty,div_eq_mul_one_div,pow_succ,sq]
  exact mul_le_mul (mul_le_mul h.dim_le h.exponent h₁ h₂.le) h.inv (by positivity) (by positivity)

lemma rate_nn (h : Sizes D R e ξ τ m) : 0 ≤ rate (bits ξ) D (e/8) := by
  have h₁ : 0 ≤ D := by linarith only [h.dim]
  have h₂ := h.prob
  unfold rate
  positivity

lemma rate_ub (h : Sizes D R e ξ τ m) :
    rate (bits ξ) D (e/8) ≤ 10^12*penalty D e ξ := by
  have he := h.prob
  have hh : 8*10^6*(2+(bits ξ : ℝ)) ≤ 10^12*(1+1/ξ) := by
    linarith only [bits_upper h.expo,h.exponent_lb]
  have hd : 0 ≤ D+1 := by linarith only [h.dim]
  rw [rate,penalty,← mul_div_assoc,div_le_div_iff₀ (by positivity) he]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hd) he.le]

lemma margin_base (h : Sizes D R e ξ τ m) :
    100 * exp (-cost * penalty D e ξ) ≤ precision (rate (bits ξ) D (e/8)) := by
  refine (mul_le_mul_of_nonneg_right
    (by linarith only [add_one_le_exp 100] : (100:ℝ) ≤ exp 100) (exp_pos _).le).trans ?_
  rw [← exp_add,precision,exp_le_exp,cost]
  linarith only [h.penalty_lb,h.rate_ub]

lemma tol_pos (h : Sizes D R e ξ τ m) : 0 < tolerance D R e ξ τ := by
  have hr := h.rp
  have ht := h.signal
  unfold tolerance
  positivity

lemma margin (h : Sizes D R e ξ τ m) (j : ℕ) (hj : j ≤ layers R ξ τ) :
    100 * tolerance D R e ξ τ * step ξ ^ j ≤
      levelScore τ (step ξ) j * precision (rate (bits ξ) D (e/8)) := by
  have ht := h.signal
  have hp := gap_pos
  have hs := step_pos ξ
  have hh := (mul_le_of_le_one_right (mul_pos (by norm_num : (0:ℝ) < 100)
    (exp_pos (-cost * penalty D e ξ))).le (h.loss hj)).trans h.margin_base
  rw [levelScore,div_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ τ * (step ξ ^ j / gap ^ j)))
  unfold tolerance
  field_simp

lemma tol_bound (h : Sizes D R e ξ τ m) :
    tolerance D R e ξ τ ≤ precision (rate (bits ξ) D (e/8)) ∧
    tolerance D R e ξ τ ≤ τ/100 := by
  have hm := h.margin 0 (Nat.zero_le _)
  rw [pow_zero,mul_one,levelScore,pow_zero,mul_one] at hm
  have h₁ := hm.trans (mul_le_of_le_one_left (precision_pos _).le h.signal_le)
  have h₂ := hm.trans (mul_le_of_le_one_right h.signal.le (precision_le h.rate_nn))
  constructor <;> linarith only [h₁,h₂,h.tol_pos]

end Sizes
end TransferSize
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleSample.Regime
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace TransferSize

variable {D R e ξ τ m K c : ℝ} {q n S : ℕ}

namespace Sizes

lemma tol_cap (h : Sizes D R e ξ τ m) : log (1/tolerance D R e ξ τ) ≤ cap m := by
  have hr := h.rp
  have ht := h.signal
  have hm : 1 ≤ m := by linarith only [h.base]
  have hl : log (1/τ) ≤ m := h.log_signal
  rw [one_div,log_inv] at hl
  have hh := mul_le_of_le_one_left h.log_ratio h.expo_le
  rw [one_div,log_inv,tolerance,log_mul (by positivity) (exp_pos _).ne',
    log_mul ht.ne' (by positivity),log_rpow (by positivity),← inv_div,log_inv,log_exp]
  unfold cap cost
  linarith only [hl,hh,h.ratio,h.penalty_ub,le_self_pow₀ hm (by decide : 3 ≠ 0),hm]

lemma rate_inv (h : Sizes D R e ξ τ m) :
    rate (bits ξ) D (e/8) ≤ 1/precision (rate (bits ξ) D (e/8)) := by
  rw [one_div,precision,exp_neg,inv_inv]
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [h.rate_nn]

lemma regime (h : Sizes D R e ξ τ m) (hk : 2 ≤ K) (hq : (q:ℝ) ≤ m)
    (hw : Window n K e m c S) :
    Regime K D R e τ (step ξ) (tolerance D R e ξ τ) S (layers R ξ τ) (bits ξ) q n := by
  have ht := h.signal
  have hs := step_pos ξ
  have hd := h.tol_pos
  have hu : 1/tolerance D R e ξ τ ≤ S := hw.pay _ (by positivity) h.tol_cap
  have hp := (one_div_le_one_div_of_le hd h.tol_bound.1).trans hu
  exact {
    big := hw.big
    size := hk
    dim := h.dim
    op := h.op
    prob := h.prob
    prob_le := h.prob_le
    signal := ht
    signal_le := h.signal_le
    slack := step_gap h.expo
    power := step_power h.expo
    tol := hd
    tol_le := h.tol_bound.2
    factor := hq.trans hw.base
    dim_le := (show D ≤ m by linarith only [h.dim_le]).trans hw.base
    op_le := hw.pay _ h.rp (h.log_R.trans (cap_self h.base))
    log_le := hw.log_le
    slack_le := hw.pay _ hs h.step_cap.1
    layers := h.layers_le.trans hw.base
    last := hw.pay _ (by positivity) h.step_cap.2
    signal_inv := hw.pay _ (by positivity) (h.log_signal.trans (cap_self h.base))
    tol_inv := hu
    rate_le := h.rate_inv.trans hp
    precision_inv := hp
    margin := h.margin
    growth := hw.growth }

end Sizes

lemma tolerance_eq (D R e ξ τ : ℝ) :
    τ * (τ/R)^ξ * exp (-cost*(D+1)*(1+1/ξ)/e) = tolerance D R e ξ τ := by
  unfold tolerance penalty
  ring_nf

lemma tolerance_zero (D R e τ : ℝ) :
    τ * exp (-cost*(D+1)/e) = tolerance D R e 0 τ := by
  rw [← tolerance_eq]
  simp

end TransferSize
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleSample.Parameters
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open TransferSize

set_option maxRecDepth 4096 in
theorem parameter_choice (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c < 1/1000 ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ L : ℕ, ParameterChoice n c C L := by
  obtain ⟨c,hc,hc',L,hL⟩ := window_choice n
  refine ⟨c,hc,hc',TransferSize.cost,by norm_num [TransferSize.cost],L,?_,?_⟩
  · intro K D R e ξ τ q hk hd hr he he' hx hx' ht ht' hg
    obtain ⟨h,hq⟩ := sizes hd hr he he' hx.le hx' ht ht' (Nat.cast_nonneg (α := ℝ) q)
    obtain ⟨S,hS⟩ := hL hk h.base he h.inv hg
    exact ⟨step ξ,tolerance D R e ξ τ,S,layers R ξ τ,bits ξ,h.regime hk hq hS,
      hS.count,h.terminal hx,(tolerance_eq D R e ξ τ).le⟩
  intro K D R e τ hk hd hr he he' ht ht' hg
  obtain ⟨h,_⟩ := sizes hd hr he he' (le_refl (0:ℝ)) zero_le_one ht ht' (le_refl (0:ℝ))
  obtain ⟨S,hS⟩ := hL hk h.base he h.inv (by simpa using hg)
  refine ⟨tolerance D R e 0 τ,S,bits 0,?_,(tolerance_zero D R e τ).le⟩
  have hq : ((1:ℕ):ℝ) ≤ 2+D+0+1/e+1/(0:ℝ)+log (2*R/τ) := by
    rw [Nat.cast_one]
    exact (by norm_num : (1:ℝ) ≤ 2).trans h.base
  simpa [step,layers] using h.regime hk hq hS

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleBundle.Specialize
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

local instance (priority := high) singleDecidable : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)

namespace Single

variable {U W V : Type} [Fintype U] [Fintype W] [Fintype V] {R : ℝ}

def plain (U : Type) : Gauge U where
  J := Empty
  E := fun _ => Empty
  B := fun i => i.elim

lemma plain_adm {u : U → ℝ} (hu : vnorm u ≤ 1) : (plain U).adm u :=
  ⟨hu,fun j => Empty.elim j⟩

lemma plain_size (U : Type) : logCard (plain U).J ≤ 2 := by
  change Real.log (2+(Fintype.card Empty:ℝ)) ≤ 2
  simp only [Fintype.card_empty,Nat.cast_zero,add_zero]
  exact (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

omit [Fintype W] in
lemma only_product {𝕜 : Type} [CommMonoid 𝕜] (z : (Unit → W) → 𝕜) :
    product (W := fun _ : Unit => W) (fun _ w => z (fun _ => w)) = z := by
  funext x
  have hx : (fun _ : Unit => x ()) = x := by funext i; cases i; rfl
  simp [product,hx]

lemma single_test (z : (Unit → W) → ℝ) (r : ℝ) :
    Tests (W := fun _ : Unit => W) (plain _) (lift z) r ↔ vnorm z ≤ r := by
  rw [← cnorm_lift]
  constructor
  · intro h
    apply cnorm_dual_bound
    intro u hu
    rw [dotProduct_comm]
    have hu' : (plain _).admC u := ⟨hu,fun j => Empty.elim j⟩
    rw [← only_product u] at hu' ⊢
    exact h _ hu'
  intro h _ hw
  exact (cs _ _).trans ((mul_le_of_le_one_left (cnorm_nn _) hw.1).trans h)

lemma space : Hilbert (W := fun _ : Unit => W) (plain _) (plain U) :=
  ⟨fun _ => plain_adm,single_test⟩

lemma rows (A : Matrix W V ℝ) (z : V → ℝ) :
    vnorm (A.submatrix (Equiv.funUnique Unit W) id *ᵥ z) = vnorm (A *ᵥ z) := by
  rw [← cnorm_lift,← cnorm_lift (A *ᵥ z)]
  exact cnorm_comp (lift (A *ᵥ z)) (Equiv.funUnique Unit W)

end Single

open Single

theorem specialize_linear {c C : ℝ} {L : ℕ}
    (p : ParameterChoice selectionPower c C L) (h : Fixed) : LinearTransfer C L := by
  intro X V U W _ _ _ _ K D R e τ hk hd hr he he' ht ht' hl hv hu _ μ A v y hA hs
  obtain ⟨d,S,u,r,hd'⟩ := p.2 hk hd hr he he' ht ht' hl
  let B := A.submatrix (Equiv.funUnique Unit W) id
  have hb : Bound B R := fun z => (rows A z).trans_le (hA z)
  have ho : Operators (W := fun _ : Unit => W) (plain _) (plain U) B K D R S :=
    ⟨hv,hu,(plain_size _).trans r.two,(plain_size _).trans r.two,hb,
      fun j => Empty.elim j,fun j => Empty.elim j⟩
  let z := fun x => B *ᵥ prodVec (v x) (y x)
  let w := fun (x : X) (_ : Unit) (i : W) => unitReal (z x) (fun _ => i)
  obtain ⟨b,hb',hm⟩ := h (μ := μ) (v := v) (y := y) (w := w) r ho (.inr space)
    (fun x hx => by
      obtain ⟨hx₁,hx₂,hx₃⟩ := hs x hx
      refine ⟨hx₁,plain_adm hx₂,?_⟩
      unfold w
      rw [only_product]
      refine ⟨plain_adm (unitReal_norm _),?_⟩
      change τ ≤ |unitReal (z x) ⬝ᵥ z x|
      rw [dotProduct_comm,unitReal_pair,abs_of_nonneg (vnorm_nn _)]
      exact hx₃.trans_eq (rows A _).symm)
  refine ⟨b,hb'.1,hm.trans_le (μ.prob_mono fun x hx => ?_)⟩
  rw [Pass,single_test,not_le] at hx
  exact hd'.trans_lt (hx.trans_eq (rows A _))

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Transfer
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

namespace Coord

theorem specialize_product {c C : ℝ} {L : ℕ}
    (p : ParameterChoice selectionPower c C L) (h : Fixed) : Transfer c C L := by
  intro X V U I _ _ _ _ W _ K D R e ξ τ hk hd hr he he' hx hx' ht ht' hl
    hv hu _ μ A N M v y w hA hN hM hs
  obtain ⟨F,d,S,J,u,r,hS,hend,hd'⟩ := p.1 hk hd hr he he' hx hx' ht ht' hl
  have ho : Operators M N A K D R S :=
    ⟨hv,hu,hN.1.trans hS,hM.1.trans hS,hA,hN.2,hM.2⟩
  obtain ⟨b,hb,hm⟩ := h (μ := μ) (v := v) (y := y) (w := w) r ho (Or.inl hend) hs
  refine ⟨b,hb,hm.trans_le (μ.prob_mono fun x htest => ?_)⟩
  unfold Pass Tests at htest
  push Not at htest
  obtain ⟨z,hz,hz'⟩ := htest
  exact ⟨z,hz,hd'.trans_lt hz'⟩

end Coord

theorem transfer :
    ∃ c : ℝ, 0 < c ∧ c < 1/1000 ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∃ L : ℕ, Transfer c C L ∧ LinearTransfer C L := by
  obtain ⟨c,hc,hc',C,hC,L,hL⟩ := Coord.parameter_choice Coord.selectionPower
  exact ⟨c,hc,hc',C,hC,L,Coord.specialize_product hL Coord.fixed,
    Coord.specialize_linear hL Coord.fixed⟩

end LogRank.ScaleTransfer
end

-- LogRank.TangentBalance.Main
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

theorem rectangles (h : ∀ C : ℝ, 1 ≤ C → ∀ L : ℕ, 1 ≤ L → ∃ N, Exclude C L N) :
    ∃ N, Rectangles N := by
  obtain ⟨_,_,_,C,hC,L,_,hl⟩ := ScaleTransfer.transfer
  obtain ⟨c,J,hc,hJ,hp⟩ := ScaleCuts.pencils hl (by linarith)
  obtain ⟨G,hg⟩ := ScaleTransfer.regularization
  obtain ⟨N,hx⟩ := h (32*c) (by linarith) (3*J) (by omega)
  exact ⟨N+3*G+6,reduction hg (hp le_rfl le_rfl).2.2.1 hc hx⟩

end LogRank.TangentBalance
end

-- LogRank.TangentRun.Main
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open TangentCoarse (Search)
open TangentBalance (Exclude Rectangles)

def SearchTheorem : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∃ L B H : ℕ, Search C L B H

theorem exclusion (h : SearchTheorem) {C₀ : ℝ} (hc : 1 ≤ C₀) (L₀ : ℕ) :
    ∃ N, Exclude C₀ L₀ N := by
  obtain ⟨C,hC,L,B,H,hs⟩ := h
  obtain ⟨J,hreg⟩ := ScaleTransfer.regularization
  obtain ⟨N,hn⟩ := TangentBudget.choices hc hC L₀ L B H J
  refine ⟨N,?_⟩
  intro X Y V _ _ _ _ μ v ν t P K D hk hd hN hi
  obtain ⟨p,hp⟩ := hn hk hd hN
  exact impossible hp hk hreg hi hs

theorem rectangles (h : SearchTheorem) : ∃ N, Rectangles N :=
  TangentBalance.rectangles fun _ hc L _ => exclusion h hc L

end LogRank.TangentRun
end

-- LogRank.TangentShift.Nuclear
noncomputable section
namespace LogRank.TangentShift
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleTransfer ScaleAlgebra ScaleNuclear CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U : Type} [Fintype X] [Fintype V] [Fintype U] {μ ν : Law X}
  {K a σ : ℝ} {v : X → V → ℝ}

lemma bounded_quad {A : Mat V} {x : V → ℝ} (h : Small A) (hx : vnorm x ≤ 1) :
    |quad A x| ≤ 1 := by
  apply (dot_bound _ _).trans
  exact (mul_le_of_le_one_right (vnorm_nn _) ((vnorm_small h _).trans hx)).trans hx

theorem nuclear_change : NuclearChange := by
  intro X V _ _ μ ν K a σ v hK hσ ha _ hs hc hv hn
  obtain ⟨T,ht,he⟩ := ScaleNuclear.polar (second ν v - second μ v)
  have hh := (hc _ ht.transpose).stable
    (fun x hx => (bounded_quad ht.transpose (hv x hx)).trans (by norm_num : (1:ℝ) ≤ 4))
    hK hσ ha ((div_le_div_of_nonneg_right (by norm_num : (192:ℝ) ≤ 10^6) hσ.le).trans hs) hn
  rw [← he,ip_comm,ip,Matrix.mul_sub,trace_sub,← trace_second,← trace_second]
  exact (le_abs_self _).trans hh

end LogRank.TangentShift
end

-- LogRank.TangentShift.Normalize
noncomputable section
namespace LogRank.TangentShift
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleTransfer ScaleAlgebra ScaleNuclear CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U : Type} [Fintype X] [Fintype V] [Fintype U] {μ ν : Law X}
  {K a σ : ℝ} {v : X → V → ℝ}

variable {g f h : X → ℝ} {L r t : ℝ}

lemma ratio_lipschitz (hL : 0 < L) (hl : ∀ x, 0 < ν x → L⁻¹ ≤ h x)
    (hf : ∀ x, 0 < ν x → |f x| ≤ 1)
    (he : ∀ x, 0 < ν x → f x * h x = g x) : Differences ν g h f L := by
  intro x y hx hy
  rw [← inv_mul_le_iff₀ hL]
  refine (mul_le_mul_of_nonneg_right (hl x hx) (abs_nonneg _)).trans ?_
  have hp := (inv_pos.mpr hL).le.trans (hl x hx)
  have hh : h x * (f x-f y) = g x - g y - f y * (h x - h y) := by
    rw [← he x hx,← he y hy]
    ring
  rw [← abs_of_nonneg hp,← abs_mul,hh,abs_of_nonneg hp]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf y hy)

lemma normalize_threshold (hk : 2 ≤ K) (hσ : 0 < σ) (hs : 10^6/σ ≤ log K) :
    10^4 * (K^(σ/10))^2 * K^(a-σ) ≤ K^a := by
  have hp : 0 < K := by linarith
  have h₁ : (10:ℝ)^4 ≤ K^(4*σ/5) := by
    rw [rpow_def_of_pos hp]
    refine le_trans ?_ (add_one_le_exp _)
    linarith only [(div_le_iff₀ hσ).mp hs]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
    (rpow_nonneg hp.le _)).trans_eq ?_
  rw [← rpow_mul_natCast hp.le,← rpow_add hp,← rpow_add hp]
  congr 1
  push_cast
  ring

theorem normalized_scalar : NormalizedScalar := by
  intro X V U _ _ _ μ ν K a σ v A z hk hσ _ _ hs hc _ hn hA hu he
  have hp : 0 < K := by linarith
  let y := fun x => A *ᵥ v x
  have hy : Scalar μ K a y := hA.scalar hc
  have hpos (x) (hx : 0 < ν x) : 0 < vnorm (y x) :=
    lt_of_lt_of_le (by positivity) (hu x hx)
  have hv (x) (hx : 0 < ν x) : vnorm (z x) = 1 := by
    have hh := hpos x hx
    rw [he x hx,vnorm_scale,abs_of_pos (inv_pos.mpr hh),inv_mul_cancel₀ hh.ne']
  have hq : Tails μ K a (fun x => vnorm (y x)^2) := by
    simpa only [vnorm_sq,quad_one] using hy _ (Op.one U).small
  intro B hB
  refine recenter hp (rpow_pos_of_pos hp _) (normalize_threshold hk hσ hs) (hy _ hB) hq hn
    (ratio_lipschitz (by positivity) ?_ ?_ ?_)
  · intro x hx
    have h := pow_le_pow_left₀ (rpow_nonneg hp.le _) (hu x hx) 2
    rw [← rpow_mul_natCast hp.le,show -σ/20*((2:ℕ):ℝ) = -(σ/10) by push_cast; ring,
      rpow_neg hp.le] at h
    exact h
  · exact fun x hx => bounded_quad hB (hv x hx).le
  · intro x hx
    have hh := hpos x hx
    change quad B (z x) * vnorm (y x)^2 = _
    rw [show z x = (vnorm (y x))⁻¹ • y x from he x hx,quad_scale,inv_pow]
    field_simp

end LogRank.TangentShift
end

-- LogRank.TangentShift.Cross
noncomputable section
namespace LogRank.TangentShift
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleTransfer ScaleAlgebra ScaleNuclear CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {ρ η : State I} {t : ℝ}

lemma card_one (η : State I) : (1:ℝ) ≤ Fintype.card I := by
  obtain ⟨i,_⟩ := η.spectrum.exists_pos
  exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩

def regular (η : State I) (i : I) := max (η.eigen i) (Fintype.card I : ℝ)⁻¹

def boundedLog (η : State I) : Mat I :=
  (frame η.psd.isHermitian).op (fun i => log (regular η i))

lemma regular_pos (η : State I) (i : I) : 0 < regular η i :=
  lt_of_lt_of_le (inv_pos.mpr (zero_lt_one.trans_le (card_one η))) (le_max_right _ _)

lemma regular_sum (η : State I) : ∑ i, regular η i ≤ 2 := by
  have hh := zero_lt_one.trans_le (card_one η)
  calc
    _ ≤ ∑ i, (η.eigen i + (Fintype.card I : ℝ)⁻¹) :=
      sum_le_sum fun i _ => max_le
        (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (η.eigen_nonneg i))
    _ = _ := by
      rw [sum_add_distrib,η.eigen_sum,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hh.ne']
      norm_num

lemma cross_point {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * log y - x * log x ≤ y-x := by
  rcases hx.eq_or_lt with hh|hh
  · simp [← hh,hy.le]
  have h := log_le_sub_one_of_pos (div_pos hy hh)
  rw [log_div hy.ne' hh.ne'] at h
  have ht := mul_le_mul_of_nonneg_left h hx
  rw [mul_sub x (y/x) 1,mul_div_cancel₀ _ hh.ne'] at ht
  linarith

lemma cross (ρ η : State I) : ρ.H + (ρ.A * boundedLog η).trace ≤ 1 := by
  have he : (-ρ.H) = ∑ i, ∑ j, DPI.weight ρ η i j * log (ρ.eigen i) :=
    (DPI.weighted_log_left ρ η).symm
  have hn : (ρ.A * boundedLog η).trace =
      ∑ i, ∑ j, DPI.weight ρ η i j * log (regular η j) :=
    (DPI.weighted_right ρ η _).symm
  rw [add_comm,← sub_neg_eq_add,hn,he,← sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ j, ((regular η j * DPI.overlap ρ η j i ^ 2) - DPI.weight ρ η i j) := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_sub_distrib]
      refine sum_le_sum fun j _ => ?_
      unfold DPI.weight
      linarith only [mul_le_mul_of_nonneg_right
        (cross_point (ρ.eigen_nonneg i) (regular_pos η j)) (sq_nonneg (DPI.overlap ρ η j i))]
    _ ≤ 1 := by
      simp only [sum_sub_distrib,DPI.weight_sum]
      rw [sum_comm]
      have hh (j : I) : ∑ i, DPI.overlap ρ η j i ^ 2 = 1 := by
        have hh := DPI.overlap_norm η ρ j
        have ho : DPI.overlap ρ η = (DPI.overlap η ρ)ᵀ := by
          rw [DPI.overlap,DPI.overlap,transpose_mul,transpose_transpose]
        rw [ho]
        exact hh
      simp only [← mul_sum,hh,mul_one]
      linarith [regular_sum η]

end LogRank.TangentShift
end

-- LogRank.TangentShift.Log
noncomputable section
namespace LogRank.TangentShift
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleTransfer ScaleAlgebra ScaleNuclear CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {ρ η : State I} {t : ℝ}

lemma cost_self (η : State I) : -η.H ≤ (η.A * boundedLog η).trace := by
  let e := frame η.psd.isHermitian
  have he : e.op η.eigen = η.A := η.spectral
  rw [← he,show boundedLog η = e.op (fun i => log (regular η i)) by rfl,
    e.op_mul,e.op_trace,State.H,neg_neg]
  refine sum_le_sum fun i _ => ?_
  rcases (η.eigen_nonneg i).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (log_le_log h (le_max_left _ _)) h.le

lemma log_bound (η : State I) (i : I) :
    |log (regular η i)| ≤ log (Fintype.card I:ℝ) := by
  have hh := card_one η
  have ht : regular η i ≤ 1 := max_le (η.spectrum.le_one i) (inv_le_one_of_one_le₀ hh)
  have hd := log_le_log (inv_pos.mpr (zero_lt_one.trans_le hh))
    (show (Fintype.card I:ℝ)⁻¹ ≤ regular η i from le_max_right _ _)
  rw [log_inv] at hd
  exact abs_le.mpr ⟨hd,(log_nonpos (regular_pos η i).le ht).trans (log_nonneg hh)⟩

lemma boundedLog_op (η : State I) : Op (boundedLog η) (log (Fintype.card I:ℝ)) := by
  let e := frame η.psd.isHermitian
  let r := log (Fintype.card I:ℝ)
  have hr : 0 ≤ r := log_nonneg (card_one η)
  have hu : Dom ((boundedLog η)ᵀ * boundedLog η) (r^2 • (1 : Mat I)) := by
    rw [show boundedLog η = e.op (fun i => log (regular η i)) by rfl,
      e.op_symm,e.op_mul,← e.op_one,e.op_scale]
    apply e.op_dom
    intro i
    rw [mul_one,← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (log_bound η i) _
  refine ⟨hr,fun v => le_of_sq_le_sq ?_ (mul_nonneg hr (vnorm_nn _))⟩
  have hh := hu v
  rw [quad_gram,quad_smul,quad_one] at hh
  rw [vnorm_sq,mul_pow,vnorm_sq]
  exact hh

lemma log_test (η : State I) (A : Mat I) :
    (A * boundedLog η).trace ≤ log (Fintype.card I:ℝ) * nuclear A := by
  let r := log (Fintype.card I:ℝ)
  have h : Op (boundedLog η)ᵀ r := (boundedLog_op η).transpose
  rcases h.nn.eq_or_lt with he|hp
  · have hz : boundedLog η = 0 := by
      have hh := boundedLog_op η
      ext i j
      have hv := hh.apply (Pi.single j 1)
      rw [← show (0:ℝ) = log (Fintype.card I:ℝ) from he,zero_mul] at hv
      have ht := vnorm_eq_zero.mp (hv.antisymm (vnorm_nn _))
      simpa using congrFun ht i
    rw [hz,Matrix.mul_zero,trace_zero,← show (0:ℝ) = log (Fintype.card I:ℝ) from he,zero_mul]
  · have hh := h.scale (inv_nonneg.mpr hp.le)
    rw [inv_mul_cancel₀ hp.ne'] at hh
    have hu := (le_abs_self _).trans (ScaleNuclear.dual A hh.small)
    rw [ip_comm,ip_scale,ip_comm,ip_flip,transpose_transpose,inv_mul_le_iff₀ hp] at hu
    exact hu

lemma entropy_diff (h : nuclear (ρ.A - η.A) ≤ t) :
    ρ.H - η.H ≤ 1 + t * log (Fintype.card I:ℝ) := by
  rw [ScaleNuclear.sub_comm] at h
  have hh := (log_test η (η.A - ρ.A)).trans
    (mul_le_mul_of_nonneg_left h (log_nonneg (card_one η)))
  rw [Matrix.sub_mul,trace_sub] at hh
  linarith only [cross ρ η,cost_self η,hh]

theorem entropy_abs (h : nuclear (ρ.A - η.A) ≤ t) :
    |ρ.H - η.H| ≤ 1 + t * log (Fintype.card I:ℝ) := by
  refine abs_sub_le_iff.mpr ⟨entropy_diff h, entropy_diff ?_⟩
  rwa [ScaleNuclear.sub_comm]

theorem entropy : EntropyChange := by
  intro I _ _ ρ η t h ht _
  refine (entropy_abs h).trans ?_
  linarith only [mul_nonneg ht (log_nonneg (card_one η))]

end LogRank.TangentShift
end

-- LogRank.TangentShift.Main
noncomputable section

end

-- LogRank.TangentCoarse.Spectrum
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
    {μ : Law X} {v : X → V → ℝ} {a b t : ℝ}

omit [Fintype U] in
lemma cov_map (μ : Law X) (v : X → V → ℝ) (A : Matrix U V ℝ) :
    second μ (fun x => A *ᵥ v x) = A * second μ v * Aᵀ := by
  simp only [second, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    projector, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

lemma eigenvalues (S : Spectrum μ v) (s : Finset V) :
    (S.basis s)ᵀ * second μ v * S.basis s = diagonal (fun i : s => S.mass i) := by
  rw [Spectrum.basis,transpose_mul,← S.eq,Matrix.mul_assoc _ S.e.Uᵀ (S.e.op S.mass),
    S.e.act_op]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S.e.Uᵀ,
    S.e.left,Matrix.one_mul]
  ext i j
  rw [← Matrix.mul_assoc,mul_push_apply,Matrix.mul_diagonal,transpose_apply,diagonal_apply]
  by_cases h : i = j <;> simp [push,h,eq_comm]

lemma flatten_on (S : Spectrum μ v) (s : Finset V) (hb : 0 < b)
    (hs : ∀ i ∈ s, b ≤ S.mass i) :
    ∃ A : Matrix s V ℝ, Op A 1 ∧ second μ (fun x => A *ᵥ v x) = b • (1 : Mat s) := by
  let r (i : s) := √(b / S.mass i)
  have he (i : s) : 0 < S.mass i := hb.trans_le (hs i i.2)
  have hD : Op (diagonal r) 1 := by
    apply Op.of_small
    intro z
    rw [dot_sq,dot_sq]
    apply sum_le_sum
    intro i _
    rw [mulVec_diagonal,mul_pow,show r i ^ 2 = b / S.mass i by
      exact sq_sqrt (div_nonneg hb.le (he _).le)]
    exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (he i)).mpr (hs _ i.2))
  refine ⟨diagonal r * (S.basis s)ᵀ,hD.on_right (S.basis_op s).transpose,?_⟩
  rw [cov_map,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc (diagonal r) _ (second μ v),
    ← Matrix.mul_assoc _ (S.basis s),Matrix.mul_assoc (diagonal r),eigenvalues,diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
      mul_right_comm,← sq,show r i ^ 2 = b/S.mass i by exact sq_sqrt (div_nonneg hb.le (he i).le),
      div_mul_cancel₀ _ (he i).ne']
  simp [h]

omit [Fintype V] in

private lemma rectangle_sum {f : V → ℝ} (s : Finset V) (ht : 0 ≤ t)
    (hh : ∀ p ⊆ s, ∀ b, (∀ i ∈ p, b ≤ f i) → (p.card:ℝ)*b ≤ t) :
    ∑ i ∈ s, f i ≤ 2*t*log ((s.card:ℝ)+1) := by
  induction s using Finset.strongInductionOn
  · rename_i s ih
    rcases s.eq_empty_or_nonempty with he|he
    · simp [he]
    obtain ⟨i,hi,hm⟩ := exists_min_image s f he
    have hn : 1 ≤ (s.card:ℝ) := by exact_mod_cast card_pos.mpr he
    have hn' : 0 < (s.card:ℝ) := zero_lt_one.trans_le hn
    have hg := ih _ (erase_ssubset hi) fun p h => hh _ (h.trans (erase_subset _ _))
    rw [card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr he),Nat.cast_one,sub_add_cancel] at hg
    have hf : f i ≤ t/(s.card:ℝ) := (le_div_iff₀ hn').mpr ((mul_comm _ _).trans_le
      (hh _ (Subset.refl _) _ hm))
    have hlog : 1/(2*(s.card:ℝ)) ≤ log ((s.card:ℝ)+1) - log (s.card:ℝ) := by
      have hl := log_le_sub_one_of_pos (div_pos hn' (by positivity : 0 < (s.card:ℝ)+1))
      rw [log_div hn'.ne' (by positivity)] at hl
      have hu := one_div_le_one_div_of_le (by positivity : 0 < (s.card:ℝ)+1)
        (by linarith only [hn] : (s.card:ℝ)+1 ≤ 2*(s.card:ℝ))
      refine hu.trans ?_
      have ha : (s.card:ℝ)/((s.card:ℝ)+1) + 1/((s.card:ℝ)+1) = 1 := by
        rw [← add_div,div_self (by positivity)]
      linarith only [hl,ha]
    have hl := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*t)
    rw [show 2*t*(1/(2*(s.card:ℝ))) = t/(s.card:ℝ) by field_simp] at hl
    rw [← add_sum_erase _ _ hi]
    linarith only [hf,hg,hl]

lemma spectral_rectangle (S : Spectrum μ v) (s : Finset V) (ht : 0 ≤ t)
    (hh : 2*t*log ((s.card:ℝ)+1) < ∑ i ∈ s, S.mass i) :
    ∃ p ⊆ s, ∃ b : ℝ, 0 < b ∧ (∀ i ∈ p, b ≤ S.mass i) ∧ t < (p.card:ℝ)*b := by
  by_contra! h
  refine hh.not_ge (rectangle_sum s ht ?_)
  intro p hp b hb
  rcases le_or_gt b 0 with h₀|h₀
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h₀).trans ht
  exact h p hp b h₀ hb

lemma variance_eq (μ : Law X) (v : X → V → ℝ) :
    μ.E (fun x => vnorm (v x - mean μ v)^2) =
      μ.E (fun x => vnorm (v x)^2) - vnorm (mean μ v)^2 := by
  simp only [vnorm_sq,dot_sub_sq,Law.E_sub,Law.E_add,Law.E_const,Law.E_mul_left,← mean_dot]
  ring

lemma small_spectrum_mass (S : Spectrum μ v) (s : Finset V)
    (ha : 0 ≤ a) (hv : Spread μ (fun x => v x - mean μ v) a) :
    μ.E (fun x => vnorm (v x - mean μ v)^2) ≤ a*(Fintype.card s:ℝ) + ∑ i ∈ sᶜ, S.mass i := by
  let f x := S.proj s *ᵥ v x
  have hq : μ.E (fun x => vnorm (f x - mean μ f)^2) ≤ a*(Fintype.card s:ℝ) := by
    have h := hv.rank_bound ha (S.basis_op s).transpose
    rw [one_pow,mul_one] at h
    refine le_trans (μ.E_mono ?_) h
    intro x _
    unfold f
    rw [mean_matrix,← Matrix.mulVec_sub,S.proj_apply]
    exact pow_le_pow_left₀ (vnorm_nn _) (vnorm_small (S.basis_op s).small _) _
  have hm : vnorm (mean μ f)^2 ≤ vnorm (mean μ v)^2 := by
    unfold f
    rw [mean_matrix]
    exact pow_le_pow_left₀ (vnorm_nn _) (vnorm_small (S.proj_op s).small _) _
  have he : μ.E (fun x => vnorm (v x)^2) = ∑ i, S.mass i := by
    simpa only [S.proj_univ,one_mulVec] using S.proj_energy univ
  rw [variance_eq] at hq ⊢
  rw [he,← sum_add_sum_compl s]
  rw [show μ.E (fun x => vnorm (f x)^2) = ∑ i ∈ s, S.mass i from S.proj_energy s] at hq
  linarith only [hm,hq]

theorem input_flatten {B : ℝ} (hb : 0 < B) (ha : 0 ≤ a) (ht : 0 < t)
    (h : Bdd μ v 1) (hv : Spread μ (fun x => v x - mean μ v) a)
    (hvar : a*B + 2*t*log ((Fintype.card V:ℝ)+1) <
      μ.E (fun x => vnorm (v x - mean μ v)^2)) :
    ∃ (U : Type) (_ : Fintype U) (b : ℝ) (A : Matrix U V ℝ),
      0 < b ∧ Op A 1 ∧ second μ (fun x => A *ᵥ v x) = b • (1 : Mat U) ∧
      t < (Fintype.card U:ℝ)*b ∧ (Fintype.card U:ℝ)*b ≤ 1 ∧
      t*B ≤ (Fintype.card U:ℝ) ∧ Fintype.card U ≤ Fintype.card V := by
  let S := Spectrum.make μ v
  let s := univ.filter fun i => B⁻¹ ≤ S.mass i
  have hc := S.card_le s hb (fun i hi => (mem_filter.mp hi).2) h
  have hc' : ((sᶜ : Finset V).card:ℝ) ≤ Fintype.card V :=
    Nat.cast_le.mpr (card_le_univ _)
  have hsum : 2*t*log (((sᶜ : Finset V).card:ℝ)+1) < ∑ i ∈ sᶜ, S.mass i := by
    have hl := log_le_log (by positivity) (add_le_add_left hc' 1)
    linarith only [small_spectrum_mass S s ha hv,hvar,
      mul_le_mul_of_nonneg_left hc ha,mul_le_mul_of_nonneg_left hl ht.le]
  obtain ⟨p,hp,b,hb',hp',ht'⟩ := spectral_rectangle S sᶜ ht.le hsum
  obtain ⟨A,hA,hE⟩ := flatten_on S p hb' hp'
  refine ⟨p,inferInstance,b,A,hb',hA,?_,?_,?_,?_,Fintype.card_le_of_injective _
    Subtype.val_injective⟩
  · rw [hE]
    ext i j
    simp only [Matrix.smul_apply,Matrix.one_apply]
    split_ifs <;> rfl
  · rwa [Fintype.card_coe]
  · rw [Fintype.card_coe]
    exact (S.card_mul _ hp').trans (h.trace_second.trans (by norm_num))
  have hn : p.Nonempty := card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_left (ht.trans ht') hb'.le))
  obtain ⟨i,hi⟩ := hn
  have hu : b ≤ B⁻¹ := (hp' i hi).trans (le_of_not_ge fun he =>
    mem_compl.mp (hp hi) (mem_filter.mpr ⟨mem_univ _,he⟩))
  rw [Fintype.card_coe,← le_div_iff₀ hb,div_eq_mul_inv]
  exact ht'.le.trans (mul_le_mul_of_nonneg_left hu (by positivity))

end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Flat
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
    {μ ν : Law X} {u v : X → V → ℝ} {a b t t' : ℝ}

def uniformGram (V : Type) [Fintype V] : Mat V :=
  (Fintype.card V : ℝ)⁻¹ • (1 : Mat V)

def Flat (μ : Law X) (u : X → V → ℝ) (t : ℝ) : Prop :=
  nuclear (second μ u - uniformGram V) ≤ t

lemma trace_second_norm (μ : Law X) (v : X → V → ℝ) :
    (second μ v).trace = μ.E (fun x => vnorm (v x)^2) := by
  simp only [← moment_self,moment_trace,vnorm_sq]

omit [Fintype V] in
lemma cov_scale (μ : Law X) (v : X → V → ℝ) (c : ℝ) :
    second μ (fun x => c • v x) = c^2 • second μ v := by
  ext i j
  simp only [second, projector, vecMulVec_apply, Pi.smul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum_congr rfl fun x _ => by ring

lemma cov_dist (hu : Bdd μ u a) (hv : Bdd μ v b) (he : Bdd μ (u-v) t) :
    nuclear (second μ u - second μ v) ≤ t*(a+b) := by
  have hd : second μ u - second μ v = moment μ (u-v) u + moment μ v (u-v) := by
    ext i j
    simp only [second,projector,moment,Matrix.sub_apply,Matrix.add_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,Pi.sub_apply,
      ← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [hd,mul_add,mul_comm t b]
  exact (ScaleNuclear.triangle _ _).trans (add_le_add (he.nuclear hu) (hv.nuclear he))

lemma Flat.transfer (h : Flat μ u a) (he : nuclear (second ν v - second μ u) ≤ b) :
    Flat ν v (b+a) := by
  have hd := ScaleNuclear.triangle (second ν v - second μ u) (second μ u - uniformGram V)
  rw [sub_add_sub_cancel] at hd
  exact hd.trans (add_le_add he h)

lemma Flat.mono (h : Flat μ u a) (he : a ≤ b) : Flat μ u b :=
  le_trans (show nuclear (second μ u - uniformGram V) ≤ a from h) he

lemma Flat.test (h : Flat μ u a) {A : Matrix U V ℝ} (hA : Op A 1) :
    |μ.E (fun x => vnorm (A *ᵥ u x)^2) - (Fintype.card V:ℝ)⁻¹ * hs2 A| ≤ a := by
  have ht := (dual (second μ u - uniformGram V) (hA.transpose.on_left hA).small).trans h
  rw [ip_flip,transpose_mul,transpose_transpose,Matrix.sub_mul,trace_sub,trace_mul_comm,
    uniformGram,Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul,← hs2_tr,
    ← trace_second] at ht
  simpa only [vnorm_sq,← quad_gram] using ht

lemma Flat.mass (h : Flat μ u a) (S : Spectrum μ u) (s : Finset V) :
    |(∑ i ∈ s, S.mass i) - (s.card:ℝ) * (Fintype.card V:ℝ)⁻¹| ≤ a := by
  have ht := (dual (second μ u - uniformGram V) (S.proj_op s).small).trans h
  rw [ip_flip,S.proj_symm,Matrix.sub_mul,trace_sub,
    uniformGram,Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul,← S.eq,
    S.proj_op_eq,S.e.op_mul,S.e.op_trace,S.e.op_trace] at ht
  simpa [mul_ite,← sum_filter,mul_comm] using ht

lemma Flat.residual (h : Flat μ u (1/16)) (hd : 0 < (Fintype.card V:ℝ)) :
    ∃ (U : Type) (_ : Fintype U) (A : Matrix U V ℝ), Op A 1 ∧
      second μ (fun x => A *ᵥ u x) = (1/(2*Fintype.card V:ℝ)) • (1 : Mat U) ∧
      (3/4:ℝ)*Fintype.card V ≤ (Fintype.card U:ℝ) ∧ Fintype.card U ≤ Fintype.card V := by
  let S := Spectrum.make μ u
  let s := univ.filter fun i => 1/(2*Fintype.card V:ℝ) ≤ S.mass i
  obtain ⟨A,hA,hE⟩ := flatten_on S s (by positivity : 0 < 1/(2*Fintype.card V:ℝ))
    (fun _ hi => (mem_filter.mp hi).2)
  refine ⟨s,inferInstance,A,hA,?_,?_,Fintype.card_le_of_injective _ Subtype.val_injective⟩
  · rw [hE]
    ext i j
    simp only [Matrix.smul_apply,Matrix.one_apply]
    split_ifs <;> rfl
  rw [Fintype.card_coe]
  have hmass := (abs_le.mp (h.mass S sᶜ)).1
  have hsum : ∑ i ∈ sᶜ, S.mass i ≤ ((sᶜ : Finset V).card:ℝ) * (1/(2*Fintype.card V:ℝ)) :=
    (sum_le_sum (fun i hi => le_of_not_ge (fun h => mem_compl.mp hi
      (mem_filter.mpr ⟨mem_univ i,h⟩)) : ∀ i ∈ sᶜ, S.mass i ≤ 1/(2*Fintype.card V:ℝ))).trans_eq
      (by simp)
  have hc : ((sᶜ : Finset V).card:ℝ)+(s.card:ℝ) = Fintype.card V := by
    exact_mod_cast card_compl_add_card s
  field_simp at hmass hsum
  linarith

lemma Flat.trim (h : Flat μ u t) :
    ∃ A : Mat V, Op A 1 ∧
      Spread μ (fun x => A *ᵥ u x) ((3/2)*(Fintype.card V:ℝ)⁻¹) ∧
      μ.E (fun x => vnorm (u x - A *ᵥ u x)^2) ≤ 3*t := by
  let S := Spectrum.make μ u
  let d := (Fintype.card V:ℝ)⁻¹
  let s := univ.filter fun i => (3/2)*d < S.mass i
  refine ⟨S.proj sᶜ,S.proj_op _,S.proj_spread _ (by positivity) ?_,?_⟩
  · exact fun i hi => le_of_not_gt fun he => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i,he⟩)
  simp only [S.proj_compl,sub_mulVec,one_mulVec,sub_sub_cancel,S.proj_energy]
  have hm : (s.card:ℝ)*((3/2)*d) ≤ ∑ i ∈ s, S.mass i := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum fun i hi => (mem_filter.mp hi).2.le :
        ∑ _i ∈ s, (3/2)*d ≤ ∑ i ∈ s, S.mass i)
  have ht := (abs_le.mp (h.mass S s)).2
  change (∑ i ∈ s, S.mass i) - (s.card:ℝ)*d ≤ t at ht
  linarith only [hm,ht]

lemma small_event {g : X → ℝ} (ht : 0 < t) (hg : ∀ x, 0 ≤ g x)
    (he : μ.E g ≤ t/100) :
    ∃ ν, Shift μ ν (log (21/20)) ∧ ∀ x, 0 < ν x → g x ≤ t := by
  apply Shift.on_weight (by norm_num)
  have h := Stretched.prob_markov μ hg (fun x => ¬ g x ≤ t) (t := t)
    (fun _ _ hx => le_of_not_ge hx)
  rw [Stretched.prob_not] at h
  apply le_of_mul_le_mul_left _ ht
  linarith only [he,h,ht]

lemma event_cost : log (21/20) ≤ 1 :=
  (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Slack
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

def tiny (K σ : ℝ) := K^(-σ/10^5)

structure Slack (K σ : ℝ) : Prop where
  two : 2 ≤ K
  pos : 0 < σ
  le : σ ≤ 1/10^4
  gap : 10^15/σ ≤ log K

namespace Slack

variable {K σ a b c : ℝ} {m n : ℕ} (q : Slack K σ)
include q

lemma k1 : 1 ≤ K := by linarith [q.two]
lemma k0 : 0 < K := zero_lt_one.trans_le q.k1
lemma log_small : 10^6/σ ≤ log K :=
  (div_le_div_of_nonneg_right (by norm_num) q.pos.le).trans q.gap

lemma log_linear (ha : σ ≤ a) : 192/a ≤ log K :=
  (div_le_div_of_nonneg_left (by norm_num) q.pos ha).trans
    ((div_le_div_of_nonneg_right (by norm_num) q.pos.le).trans q.log_small)

lemma lpos : 0 < tiny K σ := rpow_pos_of_pos q.k0 _

lemma lle : tiny K σ ≤ 1/10^6 := by
  rw [tiny,neg_div,rpow_neg q.k0.le,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  rw [rpow_def_of_pos q.k0]
  exact le_trans (by linarith only [(div_le_iff₀ q.pos).mp q.gap]) (add_one_le_exp _)

lemma lone : tiny K σ ≤ 1 := q.lle.trans (by norm_num)

lemma lpow (h : n ≤ m) : tiny K σ ^ m ≤ tiny K σ ^ n :=
  pow_le_pow_of_le_one q.lpos.le q.lone h

lemma lpow_one (n : ℕ) : tiny K σ ^ n ≤ 1 :=
  pow_le_one₀ q.lpos.le q.lone

lemma absorb (h : c ≤ 10^6) (h' : n < m) : c*tiny K σ^m ≤ tiny K σ^n := by
  rcases le_total c 0 with hc|hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg q.lpos.le _)).trans
      (pow_nonneg q.lpos.le _)
  have hl : c*tiny K σ ≤ 1 := (mul_le_mul h q.lle q.lpos.le (by norm_num)).trans
    (by norm_num)
  calc
    _ ≤ c*tiny K σ^(n+1) := mul_le_mul_of_nonneg_left (q.lpow h') hc
    _ = (c*tiny K σ)*tiny K σ^n := by rw [pow_succ']; ring
    _ ≤ _ := mul_le_of_le_one_left (pow_nonneg q.lpos.le _) hl

lemma cover (h : c ≤ -σ/1000) : K^c ≤ tiny K σ^100 := by
  rw [tiny,← rpow_mul_natCast q.k0.le]
  exact rpow_le_rpow_of_exponent_le q.k1 (by push_cast; linarith only [h])

lemma cost (h : b*tiny K σ ≤ 1) : b*K^a ≤ K^(a+σ) := by
  rw [rpow_add q.k0,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg q.k0.le _)
  rw [tiny,neg_div,rpow_neg q.k0.le,← div_eq_mul_inv,div_le_one (rpow_pos_of_pos q.k0 _)] at h
  exact h.trans (rpow_le_rpow_of_exponent_le q.k1 (by linarith only [q.pos]))

lemma pay (h : b*tiny K σ ≤ 1) (hc : a+σ ≤ c) : b*K^a ≤ K^c :=
  (q.cost h).trans (rpow_le_rpow_of_exponent_le q.k1 hc)

lemma stable_loss : 2*K^(-σ/3) ≤ tiny K σ ^ 50 :=
  (mul_le_mul_of_nonneg_left (q.cover (by linarith only [q.pos])) (by norm_num)).trans
    (q.absorb (by norm_num) (by decide))

lemma outerAux_loss : K^(-rate/10^5) ≤ tiny K σ := by
  exact rpow_le_rpow_of_exponent_le q.k1 (by unfold rate; linarith only [q.le])

variable {X V : Type} [Fintype X] [Fintype V] {μ ν : Law X} {v : X → V → ℝ}

lemma stable (ha : σ ≤ a) (ha' : a ≤ 1) (hv : Bdd μ v 1) (hc : Scalar μ K a v)
    (h : Shift μ ν (K^(a-σ))) :
    nuclear (second ν v - second μ v) ≤ tiny K σ^50 :=
  (nuclear_change q.two q.pos ha ha' q.log_small hc hv h).trans q.stable_loss

lemma shift_one (ha : σ ≤ a) (h : Shift μ ν 1) : Shift μ ν (K^(a-σ)) :=
  h.mono (one_le_rpow q.k1 (sub_nonneg.mpr ha))

lemma denominator : K^(-σ/20) ≤ tiny K σ :=
  rpow_le_rpow_of_exponent_le q.k1 (by linarith only [q.pos])

end Slack
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Normalize
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
    {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {a b t w K σ : ℝ}

def direction (v : V → ℝ) := (vnorm v)⁻¹ • v

lemma direction_unit {v : V → ℝ} (h : 0 < vnorm v) : direction v ⬝ᵥ direction v = 1 := by
  rw [direction,dot_scale,← vnorm_sq,inv_pow,inv_mul_cancel₀ (by positivity)]

lemma direction_dist {v : V → ℝ} (h : 0 < vnorm v) (hw : 0 < w) :
    vnorm (direction v - w⁻¹ • v) = |w - vnorm v| / w := by
  rw [direction,← sub_smul,vnorm_scale,← abs_of_pos h,← abs_mul]
  rw [show |vnorm v| = vnorm v from abs_of_pos h,sub_mul,inv_mul_cancel₀ h.ne',
    ← abs_of_pos hw,← abs_div,abs_of_pos hw]
  congr 1
  field_simp

lemma direction_gap (q : Slack K σ) (hw : tiny K σ ≤ w^2) (hp : 0 < w)
    {v : V → ℝ} (hv : |vnorm v^2 - w^2| ≤ tiny K σ^20) :
    tiny K σ ≤ vnorm v ∧ vnorm (direction v - w⁻¹ • v) ≤ tiny K σ^18 := by
  have hl := q.lpos
  have hw' : tiny K σ ≤ w := by
    apply le_of_sq_le_sq _ hp.le
    exact (pow_le_of_le_one hl.le q.lone (by decide : 2 ≠ 0)).trans hw
  have hu : tiny K σ ≤ vnorm v := by
    apply le_of_sq_le_sq _ (vnorm_nn _)
    linarith only [hw,(abs_le.mp hv).1,q.lpow (by decide : 2 ≤ 20),
      q.absorb (by norm_num : (2:ℝ) ≤ 10^6) (by decide : 1 < 2)]
  refine ⟨hu,?_⟩
  rw [direction_dist (hl.trans_le hu) hp,div_le_iff₀ hp]
  apply le_of_mul_le_mul_right _ (add_pos hp (hl.trans_le hu))
  rw [← abs_of_pos (add_pos hp (hl.trans_le hu)),← abs_mul,
    abs_of_pos (add_pos hp (hl.trans_le hu)),mul_comm (w-vnorm v),← sq_sub_sq,abs_sub_comm]
  refine hv.trans ?_
  calc
    _ = tiny K σ^18 * tiny K σ * tiny K σ := by ring
    _ ≤ _ := by
      have : tiny K σ ≤ w + vnorm v := hw'.trans (le_add_of_nonneg_right (vnorm_nn _))
      gcongr

lemma norm_event (q : Slack K σ) (ha : σ ≤ a) (hc : Scalar μ K a u) (hu : Bdd μ u 1)
    (hw : μ.E (fun x => vnorm (u x)^2) = w^2) :
    ∃ ν, Shift μ ν 1 ∧ ∀ x, 0 < ν x → |vnorm (u x)^2 - w^2| ≤ tiny K σ^20 := by
  have ht : Tails μ K a (fun x => vnorm (u x)^2) := by
    simpa only [vnorm_sq,quad_one] using hc _ (Op.one U).small
  have he := ht.stable_abs (fun x hx => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (vnorm_nn _) (hu x hx) 2).trans (by norm_num))
      q.two q.pos ha (q.log_linear le_rfl) (shift_zero μ (rpow_nonneg q.k0.le _))
  rw [hw] at he
  have hl := q.lpos
  obtain ⟨ν,hν,hv⟩ := small_event (by positivity : 0 < tiny K σ^20) (fun _ => abs_nonneg _)
    ((he.trans q.stable_loss).trans (by
      rw [le_div_iff₀ (by norm_num),mul_comm]
      exact q.absorb (by norm_num) (by decide)))
  exact ⟨ν,hν.mono event_cost,hv⟩

lemma raw_flat (q : Slack K σ) (ha : σ ≤ a) (ha' : a ≤ 1)
    (hc : Scalar μ K a u) (hu : Bdd μ u 1)
    (he : second μ u = b • (1 : Mat U)) (hw : w^2 = (Fintype.card U:ℝ)*b)
    (hs : tiny K σ ≤ w^2) (hn : Shift μ ν 1) :
    Flat ν (fun x => w⁻¹ • u x) (tiny K σ^49) := by
  have hd : 0 < (Fintype.card U:ℝ)*b := hw ▸ q.lpos.trans_le hs
  have hd' : 0 < (Fintype.card U:ℝ) := by
    by_contra! h
    rw [le_antisymm h (by positivity),zero_mul] at hd
    exact lt_irrefl _ hd
  have hb : 0 < b := pos_of_mul_pos_right hd hd'.le
  have hf : (w^2)⁻¹ • second μ u = uniformGram U := by
    rw [he,smul_smul,hw,show ((Fintype.card U:ℝ)*b)⁻¹*b = (Fintype.card U:ℝ)⁻¹
      by field_simp,uniformGram]
  rw [Flat,cov_scale,inv_pow,← hf,← smul_sub,ScaleNuclear.scale,abs_of_nonneg
    (inv_nonneg.mpr (sq_nonneg _)),inv_mul_le_iff₀ (q.lpos.trans_le hs)]
  refine (q.stable ha ha' hu hc (q.shift_one ha hn)).trans ?_
  rw [show tiny K σ^50 = tiny K σ*tiny K σ^49 by ring]
  exact mul_le_mul_of_nonneg_right hs (by have := q.lpos; positivity)

theorem normalize_flat (q : Slack K σ) (ha : σ ≤ a) (ha' : a ≤ 1)
    (hc : Scalar μ K a u) (hu : Bdd μ u 1)
    (he : second μ u = b • (1 : Mat U)) (hw : w^2 = (Fintype.card U:ℝ)*b)
    (hp : 0 < w) (hs : tiny K σ ≤ w^2) :
    ∃ (ν : Law X) (d : Signal ν U),
      Shift μ ν 1 ∧ Scalar ν K (a-σ) d.v ∧ Flat ν d.v (tiny K σ^16) ∧
      Bdd ν (fun x => d.v x - w⁻¹ • u x) (tiny K σ^18) := by
  have hv : μ.E (fun x => vnorm (u x)^2) = w^2 := by
    rw [← trace_second_norm,he,trace_smul,trace_one,smul_eq_mul,hw,mul_comm]
  obtain ⟨ν,hν,hv⟩ := norm_event q ha hc hu hv
  have hg (x) (hx : 0 < ν x) := direction_gap q hs hp (hv x hx)
  let d : Signal ν U := ⟨fun x => direction (u x),
    fun x hx => direction_unit (q.lpos.trans_le (hg x hx).1)⟩
  let r x := w⁻¹ • u x
  have he' : Bdd ν (d.v - r) (tiny K σ^18) := fun x hx => (hg x hx).2
  refine ⟨ν,d,hν,?_,?_,he'⟩
  · refine normalized_scalar q.two q.pos ha ha' q.log_small hc hu hν (Op.one U) ?_ ?_
    · intro x hx
      rw [one_mulVec]
      exact q.denominator.trans (hg x hx).1
    · intro x _
      rw [one_mulVec]
      rfl
  have hr : Bdd ν r 2 := by
    have h := (signal_bdd d).sub he'
    rw [sub_sub_cancel] at h
    exact h.mono (by linarith only [q.lpow_one 18])
  have ht := raw_flat q ha ha' hc hu he hw hs hν
  refine (ht.transfer (cov_dist (signal_bdd d) hr he')).mono ?_
  linarith only [q.lpow (by decide : 18 ≤ 49),
    q.absorb (by norm_num : (4:ℝ) ≤ 10^6) (by decide : 16 < 18)]

end LogRank.TangentCoarse
end
