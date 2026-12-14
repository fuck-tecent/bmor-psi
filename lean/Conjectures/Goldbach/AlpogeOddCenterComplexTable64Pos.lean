import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset

namespace Conjectures.Goldbach.OddTableCertificate

private abbrev Terms := List (ℕ × ℤ)

-- Multiply integer combinations of residues in the multiplicative monoid modulo d.
-- Evaluation at every character respects this multiplication.
private def bump : ℕ → ℤ → List ℤ → List ℤ
  | 0, w, [] => [w]
  | 0, w, x :: xs => (w+x) :: xs
  | n+1, w, [] => 0 :: bump n w []
  | n+1, w, x :: xs => x :: bump n w xs

private def ev {d} (χ : DirichletCharacter ℂ d) : ℕ → List ℤ → ℂ
  | _, [] => 0
  | i, x :: xs => χ (i : ZMod d) * x + ev χ (i+1) xs

private def dot {d} (χ : DirichletCharacter ℂ d) : Terms → ℂ
  | [] => 0
  | (a,x) :: xs => χ (a : ZMod d) * x + dot χ xs

private def mass : List ℤ → ℕ
  | [] => 0
  | x :: xs => x.natAbs + mass xs

private def size : Terms → ℕ
  | [] => 0
  | (_,x) :: xs => x.natAbs + size xs

private theorem ev_bump {d} (χ : DirichletCharacter ℂ d) (n : ℕ) (w : ℤ)
    (xs : List ℤ) (i : ℕ) :
    ev χ i (bump n w xs) = χ ((i+n : ℕ) : ZMod d) * w + ev χ i xs := by
  induction n generalizing i xs with
  | zero => cases xs <;> simp [bump,ev,mul_add,add_assoc]
  | succ n ih =>
    cases xs <;> simp [bump,ev,ih,add_assoc,add_left_comm,add_comm]

private theorem term_norm {d} (χ : DirichletCharacter ℂ d) (a : ℕ) (x : ℤ) :
    ‖χ (a : ZMod d) * (x : ℂ)‖ ≤ (x.natAbs : ℝ) := by
  rw [norm_mul]
  simpa using mul_le_mul_of_nonneg_right (χ.norm_le_one (a : ZMod d)) (norm_nonneg (x : ℂ))

private theorem ev_norm {d} (χ : DirichletCharacter ℂ d) (xs : List ℤ) (i : ℕ) :
    ‖ev χ i xs‖ ≤ mass xs := by
  induction xs generalizing i with
  | nil => simp [ev,mass]
  | cons x xs ih =>
    simpa [ev,mass] using (norm_add_le _ _).trans (add_le_add (term_norm χ i x) (ih (i+1)))

private theorem dot_norm {d} (χ : DirichletCharacter ℂ d) (xs : Terms) :
    ‖dot χ xs‖ ≤ size xs := by
  induction xs with
  | nil => simp [dot,size]
  | cons x xs ih =>
    rcases x with ⟨a,w⟩
    simpa [dot,size] using (norm_add_le _ _).trans (add_le_add (term_norm χ a w) ih)

private def row (d a : ℕ) (w : ℤ) : Terms → List ℤ → List ℤ
  | [], acc => acc
  | (b,t) :: vs, acc => row d a w vs (bump (Nat.mod (a*b) d) (w*t) acc)

private def conv (d : ℕ) (vs : Terms) : Terms → List ℤ → List ℤ
  | [], acc => acc
  | (a,w) :: ps, acc => conv d vs ps (row d a w vs acc)

private theorem ev_row {d} (χ : DirichletCharacter ℂ d) (a : ℕ) (w : ℤ)
    (vs : Terms) (acc : List ℤ) : ev χ 0 (row d a w vs acc) =
      χ (a : ZMod d) * w * dot χ vs + ev χ 0 acc := by
  induction vs generalizing acc with
  | nil => simp [row,dot]
  | cons x vs ih =>
    rcases x with ⟨b,t⟩
    have hm : ((Nat.mod (a*b) d : ℕ) : ZMod d) = (a*b : ℕ) := ZMod.natCast_mod _ _
    simp only [row,ih,ev_bump,Nat.zero_add,hm,Nat.cast_mul,map_mul,Int.cast_mul,dot]
    ring

private theorem ev_conv {d} (χ : DirichletCharacter ℂ d) (vs ps : Terms) (acc : List ℤ) :
    ev χ 0 (conv d vs ps acc) = dot χ ps * dot χ vs + ev χ 0 acc := by
  induction ps generalizing acc with
  | nil => simp [conv,dot]
  | cons x ps ih =>
    rcases x with ⟨a,w⟩
    simp only [conv,ih,ev_row,dot]
    ring

-- Round the scaled square root and reciprocal square root down to integers.
private abbrev S : ℕ := 100000000
private def q (n : ℕ) : ℕ := Nat.sqrt (S^2 / n)
private def t (n : ℕ) : ℕ := Nat.sqrt (S^2 * n)

private theorem q_spec (n : ℕ) (hn : 0 < n) :
    |(S : ℝ) * (Real.sqrt (n : ℝ))⁻¹ - q n| ≤ 1 := by
  have h₁ : q n ^ 2 * n ≤ S^2 := (Nat.le_div_iff_mul_le hn).mp (Nat.sqrt_le' _)
  have h₂ : S^2 < (q n + 1)^2 * n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_sqrt' _)
  have h₃ : (q n : ℝ)^2 * n ≤ (S : ℝ)^2 := by exact_mod_cast h₁
  have h₄ : (S : ℝ)^2 < ((q n : ℝ)+1)^2 * n := by exact_mod_cast h₂
  have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  rw [← hs] at h₃ h₄
  have h₅ : (q n : ℝ) * Real.sqrt n ≤ S := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [h₃]
  have h₆ : (S : ℝ) ≤ ((q n : ℝ)+1) * Real.sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [h₄]
  rw [← div_eq_mul_inv]
  have hl := (le_div_iff₀ hp).mpr h₅
  have hu := (div_le_iff₀ hp).mpr h₆
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem t_spec (n : ℕ) : |(S : ℝ) * Real.sqrt (n : ℝ) - t n| ≤ 1 := by
  have h₁ : (t n : ℝ)^2 ≤ (S : ℝ)^2 * n := by exact_mod_cast Nat.sqrt_le' (S^2*n)
  have h₂ : (S : ℝ)^2 * n < ((t n : ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' (S^2*n)
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  rw [← hs] at h₁ h₂
  have hl : (t n : ℝ) ≤ S * Real.sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [h₁]
  have hu : (S : ℝ) * Real.sqrt n ≤ (t n : ℝ)+1 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [h₂]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private def rs (d : ℕ) := ((List.range d).filter (fun a => decide (1 ≤ a ∧ 2*a < d)))
private def residues (d : ℕ) := (Finset.Ico 1 d).filter (fun a => 2*a < d)

private theorem rs_fin (d : ℕ) : (rs d).toFinset = residues d := by
  ext a
  simp [rs,residues,and_comm,and_assoc]

private theorem rs_sum {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ → M) :
    ((rs d).map f).sum = ∑ a ∈ residues d, f a := by
  rw [← rs_fin]
  exact (List.sum_toFinset f (show (rs d).Nodup from List.nodup_range.filter _)).symm

private def ds (d k a : ℕ) : ℤ := (q (k*d+a) : ℤ) - q (k*d+(d-a))
private def wt (d K a : ℕ) : ℤ :=
  (d : ℤ) * (((List.range K).map (fun k => ds d k a)).sum) +
    2 * ((t (K*d+(d-a)) : ℤ) - t (K*d+a))

private noncomputable def delta (d k a : ℕ) : ℝ :=
  (Real.sqrt ((k*d+a : ℕ) : ℝ))⁻¹ - (Real.sqrt ((k*d+(d-a) : ℕ) : ℝ))⁻¹
private noncomputable def corr (d K a : ℕ) : ℝ := (2/(d : ℝ)) *
  (Real.sqrt ((K*d+(d-a) : ℕ) : ℝ) - Real.sqrt ((K*d+a : ℕ) : ℝ))
private noncomputable def weight (d K a : ℕ) : ℝ :=
  (∑ k ∈ range K, delta d k a) + corr d K a
private noncomputable def rad (d K : ℕ) := ∑ a ∈ residues d, delta d K a
private noncomputable def app {d : ℕ} (K : ℕ) (χ : DirichletCharacter ℂ d) :=
  ∑ a ∈ residues d, χ (a : ZMod d) * ((weight d K a : ℝ) : ℂ)

private theorem diff_bound {x y p r : ℝ} (hx : |x-p| ≤ 1) (hy : |y-r| ≤ 1) :
    |(x-y)-(p-r)| ≤ 2 := by
  rw [abs_le] at *
  constructor <;> linarith

private theorem ds_bound (d k a : ℕ) (ha : a ∈ residues d) :
    |(S : ℝ)*delta d k a - ds d k a| ≤ 2 := by
  obtain ⟨⟨h₁,h₂⟩,_⟩ := (show (1 ≤ a ∧ a < d) ∧ 2*a < d by simpa [residues] using ha)
  have hp : 0 < k*d+a := by omega
  have hq : 0 < k*d+(d-a) := by omega
  simpa [delta,ds,mul_sub] using diff_bound (q_spec _ hp) (q_spec _ hq)

private theorem wt_bound (d K a : ℕ) (ha : a ∈ residues d) :
    |((d : ℝ)*S)*weight d K a - wt d K a| ≤ d*(2*(K : ℝ))+4 := by
  have had : a < d := (mem_Ico.mp (mem_filter.mp ha).1).2
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hs : |∑ k ∈ range K, ((S : ℝ)*delta d k a - ds d k a)| ≤ K*2 := by
    calc
      _ ≤ ∑ k ∈ range K, |(S : ℝ)*delta d k a - ds d k a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ range K, (2:ℝ) := sum_le_sum (fun k _ => ds_bound d k a ha)
      _ = _ := by simp
  have ht := diff_bound (t_spec (K*d+(d-a))) (t_spec (K*d+a))
  have hlist : ((List.range K).map (fun k => ds d k a)).sum = ∑ k ∈ range K, ds d k a := by
    clear hs ht
    induction K with
    | zero => simp
    | succ K ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]
  have he : (d : ℝ)*S*weight d K a - wt d K a =
      d * (∑ k ∈ range K, ((S : ℝ)*delta d k a - ds d k a)) +
      2 * (((S : ℝ)*Real.sqrt (K*d+(d-a) : ℕ) - S*Real.sqrt (K*d+a : ℕ)) -
      ((t (K*d+(d-a)) : ℝ) - t (K*d+a))) := by
    unfold weight corr wt
    rw [hlist, Finset.sum_sub_distrib, ← Finset.mul_sum]
    push_cast
    field_simp
    ring
  rw [he]
  calc
    _ ≤ |(d : ℝ) * _| + |2 * _| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) d)]

private def inputs (d K : ℕ) : Terms := (rs d).map (fun a => (a,wt d K a))
private def radInt (d K : ℕ) : ℤ := ((rs d).map (ds d K)).sum + 2*d
private def err (d K : ℕ) : ℕ := d*(d*(2*K)+4)
private def base (d : ℕ) : ℕ := 1000*d*S
private def budget (d K : ℕ) : ℤ := d * radInt d K + err d K

private theorem card_le (d : ℕ) : (residues d).card ≤ d := by
  simpa using Finset.card_le_card (show residues d ⊆ range d from
    fun _ ha => mem_range.mpr (mem_Ico.mp (mem_filter.mp ha).1).2)

private theorem rad_bound (d K : ℕ) : (S : ℝ)*rad d K ≤ radInt d K := by
  unfold rad radInt
  rw [rs_sum,Finset.mul_sum]
  push_cast
  calc
    _ ≤ ∑ a ∈ residues d, ((ds d K a : ℝ) + 2) := by
      apply sum_le_sum
      intro a ha
      exact sub_le_iff_le_add'.mp (abs_le.mp (ds_bound d K a ha)).2
    _ ≤ _ := by
      simp [sum_add_distrib]
      linarith [show ((residues d).card : ℝ) ≤ d by exact_mod_cast card_le d]

private theorem dot_map {d} (χ : DirichletCharacter ℂ d) (l : List ℕ) (f : ℕ → ℤ) :
    dot χ (l.map (fun a => (a,f a))) = (l.map (fun (a : ℕ) => χ (a : ZMod d) * (f a : ℂ))).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [dot,ih]

-- Finite sum norm estimate adapted from RegularizedLSeriesMellinKit,
-- goldbach-grh-circle-toolkit, ElixirTradingSystem and OpenAI, Apache 2.0.
private theorem app_bound {d} (χ : DirichletCharacter ℂ d) (K : ℕ) :
    ‖((d : ℂ)*S)*app K χ - dot χ (inputs d K)‖ ≤ err d K := by
  unfold app inputs
  rw [dot_map,rs_sum,Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ residues d, ‖(d*S : ℂ) * (χ (a : ZMod d) * (weight d K a : ℂ)) -
        χ (a : ZMod d) * (wt d K a : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ residues d, ((d : ℝ)*(2*K)+4) := by
      apply sum_le_sum
      intro a ha
      have he : (d*S : ℂ) * (χ (a : ZMod d) * (weight d K a : ℂ)) -
          χ (a : ZMod d) * (wt d K a : ℂ) =
          χ (a : ZMod d) * (((d*S : ℝ)*weight d K a - wt d K a : ℝ) : ℂ) := by
        push_cast
        ring
      rw [he,norm_mul]
      exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
        (by rw [one_mul,Complex.norm_real,Real.norm_eq_abs]; exact wt_bound d K a ha)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,err,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le d) (by positivity)

private def residual (d : ℕ) (vs ps : Terms) :=
  mass (conv d vs ps [0, -(base d : ℤ)])

-- An approximate inverse makes the convolution close to a multiple of the unit.
-- Its residual norm and the two rounding budgets leave a strict positive margin.
private theorem certified {d K : ℕ} (χ : DirichletCharacter ℂ d) (vs : Terms)
    (hc : (residual d vs (inputs d K) : ℤ) + budget d K * size vs < base d) :
    rad d K < ‖app K χ‖ := by
  by_contra! h
  let P := dot χ (inputs d K)
  let V := dot χ vs
  have hab := app_bound χ K
  have hp : ‖P‖ ≤ budget d K := by
    have ht := norm_add_le (dot χ (inputs d K) - ((d : ℂ)*S)*app K χ) (((d : ℂ)*S)*app K χ)
    rw [sub_add_cancel,norm_sub_rev] at ht
    have he : ‖((d : ℂ)*S)*app K χ‖ = (d : ℝ)*S*‖app K χ‖ := by
      rw [norm_mul,norm_mul]
      simp
    rw [he] at ht
    have hrad := mul_le_mul_of_nonneg_left (rad_bound d K) (Nat.cast_nonneg (α := ℝ) d)
    have happ := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ d*S by positivity)
    unfold budget
    push_cast
    dsimp [P]
    linarith
  have hv : ‖V‖ ≤ size vs := dot_norm χ vs
  have hx : ‖P*V - (base d : ℂ)‖ ≤ residual d vs (inputs d K) := by
    simpa [residual,ev_conv,ev,sub_eq_add_neg,P,V] using
      ev_norm χ (conv d vs (inputs d K) [0, -(base d : ℤ)]) 0
  have hbase := norm_add_le ((base d : ℂ) - P*V) (P*V)
  rw [sub_add_cancel,norm_sub_rev,norm_mul] at hbase
  have hb : ‖(base d : ℂ)‖ = (base d : ℝ) := by simp
  rw [hb] at hbase
  have hh := mul_le_mul hp hv (norm_nonneg _) ((norm_nonneg _).trans hp)
  have hc' : (residual d vs (inputs d K) : ℝ) + (budget d K : ℝ) * size vs < base d := by exact_mod_cast hc
  linarith

private def Pass (d _K : ℕ) (vs ps : Terms) (b : ℤ) : Prop :=
  (residual d vs ps : ℤ) + b * size vs < base d
private instance (d K : ℕ) (vs ps : Terms) (b : ℤ) : Decidable (Pass d K vs ps b) :=
  inferInstanceAs (Decidable ((_ : ℤ) < _))

private theorem entry {d K : ℕ} {vs ps : Terms} {b : ℤ}
    (hk : 0 < K) (hp : inputs d K = ps) (hb : budget d K = b)
    (hv : Pass d K vs ps b) (χ : DirichletCharacter ℂ d) :
    ∃ k : ℕ, 0 < k ∧ rad d k < ‖app k χ‖ := by
  apply Exists.intro K
  refine ⟨hk, certified χ vs ?_⟩
  simpa only [hp,hb,Pass] using hv



private def v3 : Terms := [(1,2221)]
private def p3 : Terms := [(1,135081560)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r3 (χ : DirichletCharacter ℂ 3) :
    ∃ k : ℕ, 0 < k ∧ rad 3 k < ‖app k χ‖ :=
  entry (K := 1) (vs := v3) (ps := p3) (b := 15835971)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v4 : Terms := [(1,1594)]
private def p4 : Terms := [(1,250996564)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r4 (χ : DirichletCharacter ℂ 4) :
    ∃ k : ℕ, 0 < k ∧ rad 4 k < ‖app k χ‖ :=
  entry (K := 1) (vs := v4) (ps := p4) (b := 27699728)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v5 : Terms := [(1,1397),(2,-394),(3,-31),(4,111)]
private def p5 : Terms := [(1,360102052),(2,101413422)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r5 (χ : DirichletCharacter ℂ 5) :
    ∃ k : ℕ, 0 < k ∧ rad 5 k < ‖app k χ‖ :=
  entry (K := 1) (vs := v5) (ps := p5) (b := 49663140)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v6 : Terms := [(1,1288),(2,-635),(4,260)]
private def p6 : Terms := [(1,465846542),(2,191034176)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r6 (χ : DirichletCharacter ℂ 6) :
    ∃ k : ℕ, 0 < k ∧ rad 6 k < ‖app k χ‖ :=
  entry (K := 1) (vs := v6) (ps := p6) (b := 68267424)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v7 : Terms := [(1,1131),(2,-528),(3,-120),(4,234),(5,-101),(6,137)]
private def p7 : Terms := [(1,569651027),(2,274745555),(3,85014608)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r7 (χ : DirichletCharacter ℂ 7) :
    ∃ k : ℕ, 0 < k ∧ rad 7 k < ‖app k χ‖ :=
  entry (K := 1) (vs := v7) (ps := p7) (b := 94904768)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v8 : Terms := [(0,-52),(1,1263),(2,-749),(3,-304),(4,174),(6,341)]
private def p8 : Terms := [(1,672225092),(2,354962736),(3,161894632)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r8 (χ : DirichletCharacter ℂ 8) :
    ∃ k : ℕ, 0 < k ∧ rad 8 k < ‖app k χ‖ :=
  entry (K := 1) (vs := v8) (ps := p8) (b := 118610064)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v9 : Terms := [(0,20),(1,1163),(2,-650),(3,-673),(4,251),(5,-3),(6,545),(7,19),(8,-78)]
private def p9 : Terms := [(1,773967541),(2,432903121),(3,233968119),(4,74728991)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r9 (χ : DirichletCharacter ℂ 9) :
    ∃ k : ℕ, 0 < k ∧ rad 9 k < ‖app k χ‖ :=
  entry (K := 1) (vs := v9) (ps := p9) (b := 149192082)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v10 : Terms := [(1,1159),(2,-1205),(3,-401),(4,576),(6,822),(7,-48),(8,-495),(9,139)]
private def p10 : Terms := [(1,875121500),(2,509261204),(3,302896660),(4,143420234)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r10 (χ : DirichletCharacter ℂ 10) :
    ∃ k : ℕ, 0 < k ∧ rad 10 k < ‖app k χ‖ :=
  entry (K := 1) (vs := v10) (ps := p10) (b := 177144630)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v11 : Terms := [(1,879),(2,-567),(3,-228),(4,188),(5,-54),(6,377),(7,-167),(8,-75),(9,-5),(10,151)]
private def p11 : Terms := [(1,975844280),(2,584467731),(3,369624869),(4,208170551),(5,67482954)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r11 (χ : DirichletCharacter ℂ 11) :
    ∃ k : ℕ, 0 < k ∧ rad 11 k < ‖app k χ‖ :=
  entry (K := 1) (vs := v11) (ps := p11) (b := 211208283)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v12 : Terms := [(0,-81),(1,1132),(2,-713),(3,-412),(4,56),(5,-137),(6,250),(8,55),(9,148),(10,170)]
private def p12 : Terms := [(1,1076242442),(2,658806498),(3,434738786),(4,270163122),(5,130257608)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r12 (χ : DirichletCharacter ℂ 12) :
    ∃ k : ℕ, 0 < k ∧ rad 12 k < ‖app k χ‖ :=
  entry (K := 1) (vs := v12) (ps := p12) (b := 242868984)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v13 : Terms := [(1,889),(2,-380),(3,-395),(4,-112),(5,-346),(6,286),(7,87),(8,122),(9,248),(10,168),(11,-188),(12,56)]
private def p13 : Terms := [(1,1176390855),(2,732473300),(3,498625554),(4,330128697),(5,189745262),(6,62016368)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r13 (χ : DirichletCharacter ℂ 13) :
    ∃ k : ℕ, 0 < k ∧ rad 13 k < ‖app k χ‖ :=
  entry (K := 1) (vs := v13) (ps := p13) (b := 280085455)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v14 : Terms := [(1,1346),(2,-1246),(3,-663),(4,-245),(5,-327),(6,883),(8,318),(9,329),(10,215),(11,141),(12,-178),(13,-174)]
private def p14 : Terms := [(1,1307350080),(2,830707678),(3,581171082),(4,403002456),(5,256334190),(6,124950994)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r14 (χ : DirichletCharacter ℂ 14) :
    ∃ k : ℕ, 0 < k ∧ rad 14 k < ‖app k χ‖ :=
  entry (K := 2) (vs := v14) (ps := p14) (b := 143536064)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v15 : Terms := [(0,20),(1,940),(2,-650),(3,-684),(4,110),(5,-348),(6,629),(7,-28),(8,140),(9,176),(10,296),(11,-5),(12,-240),(13,-26),(14,47)]
private def p15 : Terms := [(1,1408662189),(2,905081976),(3,645126575),(4,462116858),(5,313584038),(6,182512663),(7,59976364)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r15 (χ : DirichletCharacter ℂ 15) :
    ∃ k : ℕ, 0 < k ∧ rad 15 k < ‖app k χ‖ :=
  entry (K := 2) (vs := v15) (ps := p15) (b := 161791290)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v16 : Terms := [(0,-20),(1,1186),(2,-1480),(3,-544),(4,4),(5,-263),(6,1023),(7,33),(8,49),(9,302),(10,813),(11,-186),(12,2),(13,-169),(14,-622),(15,233)]
private def p16 : Terms := [(1,1509788696),(2,979033410),(3,708377742),(4,520169004),(5,369287294),(6,237833514),(7,116658128)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r16 (χ : DirichletCharacter ℂ 16) :
    ∃ k : ℕ, 0 < k ∧ rad 16 k < ‖app k χ‖ :=
  entry (K := 2) (vs := v16) (ps := p16) (b := 179062112)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v17 : Terms := [(1,618),(2,-547),(3,-476),(4,312),(5,128),(6,555),(7,10),(8,-200),(9,511),(10,-50),(11,-322),(12,-351),(13,-259),(14,160),(15,42),(16,214)]
private def p17 : Terms := [(1,1610759443),(2,1052629798),(3,771042007),(4,577347274),(5,423740926),(6,291387243),(7,170823379),(8,56316247)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r17 (χ : DirichletCharacter ℂ 17) :
    ∃ k : ℕ, 0 < k ∧ rad 17 k < ‖app k χ‖ :=
  entry (K := 2) (vs := v17) (ps := p17) (b := 198542456)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v18 : Terms := [(0,-41),(1,1054),(2,-977),(3,-482),(4,24),(5,-293),(6,320),(7,-56),(8,320),(9,66),(10,521),(11,-5),(12,-178),(13,-8),(14,59),(15,224),(16,-273),(17,54)]
private def p18 : Terms := [(1,1711598138),(2,1125924692),(3,833211002),(4,633795502),(5,477165852),(6,343514124),(7,223007256),(8,109843234)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r18 (χ : DirichletCharacter ℂ 18) :
    ∃ k : ℕ, 0 < k ∧ rad 18 k < ‖app k χ‖ :=
  entry (K := 2) (vs := v18) (ps := p18) (b := 217094940)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v19 : Terms := [(1,2821),(2,4547),(3,-5354),(4,-3728),(5,-167),(6,-1716),(7,-5890),(8,-3752),(9,5838),(10,-5475),(11,3584),(12,5656),(13,1994),(14,140),(15,3844),(16,5076),(17,-5040),(18,-2068)]
private def p19 : Terms := [(1,1837771036),(2,1221291208),(3,914217509),(4,705856791),(5,542965488),(6,404732705),(7,280911230),(8,165563083),(9,54716106)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r19 (χ : DirichletCharacter ℂ 19) :
    ∃ k : ℕ, 0 < k ∧ rad 19 k < ‖app k χ‖ :=
  entry (K := 12) (vs := v19) (ps := p19) (b := 21042728)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v20 : Terms := [(0,-26),(1,1317),(2,-1187),(3,-699),(4,-306),(5,-646),(6,807),(7,-355),(8,329),(9,339),(10,87),(12,328),(14,565),(15,556),(16,-307),(18,-498)]
private def p20 : Terms := [(1,1924906668),(2,1282312038),(3,965492910),(4,752724636),(5,588029418),(6,449584952),(7,326712674),(8,213306664),(9,105387502)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r20 (χ : DirichletCharacter ℂ 20) :
    ∃ k : ℕ, 0 < k ∧ rad 20 k < ‖app k χ‖ :=
  entry (K := 3) (vs := v20) (ps := p20) (b := 154566140)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v21 : Terms := [(0,12),(1,1065),(2,-715),(3,-706),(4,176),(5,-361),(6,538),(7,-635),(8,-93),(9,-204),(10,420),(11,-77),(12,-43),(13,59),(14,607),(15,395),(16,131),(17,-38),(18,-80),(19,26),(20,-182)]
private def p21 : Terms := [(1,2013496206),(2,1344392336),(3,1017404931),(4,799773368),(5,632778254),(6,493575183),(7,371037635),(8,258866239),(9,153033093),(10,50646029)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r21 (χ : DirichletCharacter ℂ 21) :
    ∃ k : ℕ, 0 < k ∧ rad 21 k < ‖app k χ‖ :=
  entry (K := 2) (vs := v21) (ps := p21) (b := 279203085)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v22 : Terms := [(1,922),(2,-870),(3,-423),(4,-95),(5,-274),(6,366),(7,-115),(8,-197),(9,76),(10,472),(12,372),(13,92),(14,56),(15,245),(16,86),(17,-134),(18,-84),(19,-25),(20,-310),(21,125)]
private def p22 : Terms := [(1,2113966252),(2,1416839742),(3,1078193560),(4,854220906),(5,683449714),(6,541999796),(7,418279732),(8,305773384),(9,200371828),(10,99196738)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r22 (χ : DirichletCharacter ℂ 22) :
    ∃ k : ℕ, 0 < k ∧ rad 22 k < ‖app k χ‖ :=
  entry (K := 2) (vs := v22) (ps := p22) (b := 300087480)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v23 : Terms := [(1,656),(2,-523),(3,-172),(4,24),(5,-215),(6,219),(7,-296),(8,140),(9,-53),(10,224),(11,17),(12,221),(13,-190),(14,205),(15,94),(16,60),(17,-38),(18,-37),(19,-95),(20,-148),(21,90),(22,93)]
private def p23 : Terms := [(1,2214371482),(2,1489136314),(3,1138738049),(4,908319309),(5,733649856),(6,589806752),(7,464723748),(8,351654387),(9,246388182),(10,146030112),(11,48386796)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r23 (χ : DirichletCharacter ℂ 23) :
    ∃ k : ℕ, 0 < k ∧ rad 23 k < ‖app k χ‖ :=
  entry (K := 2) (vs := v23) (ps := p23) (b := 322849275)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v24 : Terms := [(0,-27),(1,1249),(2,-1123),(3,-761),(4,-11),(5,-443),(6,241),(7,-308),(8,17),(9,53),(10,631),(11,151),(12,35),(14,536),(15,392),(16,17),(18,-147),(20,-12),(21,130),(22,-351)]
private def p24 : Terms := [(1,2314719394),(2,1561299090),(3,1199066112),(4,962109188),(5,783435666),(6,637074324),(7,510476788),(8,396655926),(9,291285380),(10,191431786),(11,94924274)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r24 (χ : DirichletCharacter ℂ 24) :
    ∃ k : ℕ, 0 < k ∧ rad 24 k < ‖app k χ‖ :=
  entry (K := 2) (vs := v24) (ps := p24) (b := 344808024)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v25 : Terms := [(0,4),(1,975),(2,-464),(3,-425),(4,-129),(5,-1157),(6,183),(7,-441),(8,81),(9,-19),(10,945),(11,-117),(12,137),(13,-180),(14,274),(15,792),(16,194),(17,-188),(18,107),(19,261),(20,-616),(21,401),(22,-98),(23,-290),(24,31)]
private def p25 : Terms := [(1,2428703348),(2,1645753085),(3,1270359938),(4,1025553137),(5,841571738),(6,691389342),(7,561967501),(8,446068569),(9,339237051),(10,238484106),(11,141636228),(12,46976917)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r25 (χ : DirichletCharacter ℂ 25) :
    ∃ k : ℕ, 0 < k ∧ rad 25 k < ‖app k χ‖ :=
  entry (K := 3) (vs := v25) (ps := p25) (b := 221223825)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v26 : Terms := [(1,898),(2,-833),(3,-396),(4,-216),(5,-238),(6,357),(7,-177),(8,-80),(9,172),(10,162),(11,-118),(12,367),(14,367),(15,263),(16,-116),(17,84),(18,-142),(19,-177),(20,167),(21,158),(22,52),(23,-126),(24,-272),(25,99)]
private def p26 : Terms := [(1,2515268308),(2,1705278884),(3,1319163614),(4,1068895464),(5,881947488),(6,730239878),(7,600244326),(8,484471218),(9,378332812),(10,278777484),(11,183617736),(12,91163398)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r26 (χ : DirichletCharacter ℂ 26) :
    ∃ k : ℕ, 0 < k ∧ rad 26 k < ‖app k χ‖ :=
  entry (K := 2) (vs := v26) (ps := p26) (b := 391546142)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v27 : Terms := [(0,1),(1,821),(2,-724),(3,-1017),(4,207),(5,-211),(6,666),(7,-37),(8,94),(9,5),(10,419),(11,44),(12,77),(13,-89),(14,278),(15,221),(16,-222),(17,-143),(18,3),(19,101),(20,-197),(21,293),(22,-23),(23,-221),(24,-332),(25,31),(26,197)]
private def p27 : Terms := [(1,2629802784),(2,1790211344),(3,1390854017),(4,1132640494),(5,940271010),(6,784604852),(7,651616199),(8,533554732),(9,425689890),(10,324895267),(11,228953314),(12,136179732),(13,45199546)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r27 (χ : DirichletCharacter ℂ 27) :
    ∃ k : ℕ, 0 < k ∧ rad 27 k < ‖app k χ‖ :=
  entry (K := 3) (vs := v27) (ps := p27) (b := 249839883)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v28 : Terms := [(0,-14),(1,1174),(2,-1363),(3,-603),(4,-179),(5,-347),(6,682),(7,-229),(8,-110),(9,138),(10,546),(11,-39),(12,303),(13,-11),(14,47),(15,394),(16,305),(17,-208),(18,80),(19,-153),(20,-111),(21,181),(22,112),(23,21),(24,-181),(25,35),(26,-295),(27,66)]
private def p28 : Terms := [(1,2730285788),(2,1862293542),(3,1450869330),(4,1185860634),(5,989195208),(6,830671676),(7,695765786),(8,576465148),(9,467893716),(10,366845768),(11,271067000),(12,178868262),(13,88898766)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r28 (χ : DirichletCharacter ℂ 28) :
    ∃ k : ℕ, 0 < k ∧ rad 28 k < ‖app k χ‖ :=
  entry (K := 3) (vs := v28) (ps := p28) (b := 264217044)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v29 : Terms := [(1,483),(2,-408),(3,-372),(4,79),(5,-301),(6,470),(7,102),(8,-47),(9,206),(10,473),(11,110),(12,-278),(13,-145),(14,1),(15,355),(16,-36),(17,38),(18,-278),(19,-162),(20,-316),(21,-31),(22,-12),(23,-182),(24,167),(25,109),(26,165),(27,-79),(28,124)]
private def p29 : Terms := [(1,2815796838),(2,1920546554),(3,1498175807),(4,1227470321),(5,1027585903),(6,867260101),(7,731469850),(8,611939279),(9,503644996),(10,403298224),(11,308602917),(12,217857582),(13,129723594),(14,43079728)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r29 (χ : DirichletCharacter ℂ 29) :
    ∃ k : ℕ, 0 < k ∧ rad 29 k < ‖app k χ‖ :=
  entry (K := 2) (vs := v29) (ps := p29) (b := 465843820)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v30 : Terms := [(0,-49),(1,1083),(2,-929),(3,-564),(4,-51),(5,-261),(6,343),(7,-304),(8,-33),(9,145),(10,177),(11,-142),(12,-131),(13,-91),(14,423),(15,76),(16,189),(17,77),(18,-64),(19,91),(20,-89),(21,239),(22,132),(23,28),(24,-15),(25,116),(26,66),(27,-56),(28,-142),(29,-33)]
private def p30 : Terms := [(1,2931138470),(2,2006207230),(3,1570505112),(4,1291751160),(5,1086324130),(6,921895656),(7,782938612),(8,660908112),(9,550626866),(10,448716606),(11,352830976),(12,261246222),(13,172623634),(14,85862414)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r30 (χ : DirichletCharacter ℂ 30) :
    ∃ k : ℕ, 0 < k ∧ rad 30 k < ‖app k χ‖ :=
  entry (K := 3) (vs := v30) (ps := p30) (b := 294537660)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v31 : Terms := [(1,1205),(2,3962),(3,-8278),(4,-7427),(5,6454),(6,7365),(7,1029),(8,7856),(9,-2052),(10,-7960),(11,-6511),(12,-3780),(13,2634),(14,-5659),(15,5432),(16,-5112),(17,5589),(18,-2836),(19,3615),(20,6328),(21,8240),(22,2180),(23,-7792),(24,-1096),(25,-7062),(26,-6554),(27,7452),(28,7996),(29,-4400),(30,-598)]
private def p31 : Terms := [(1,3051982182),(2,2097076085),(3,1647733802),(4,1360608437),(5,1149301866),(6,980419449),(7,837929749),(8,713018119),(9,600352276),(10,496461725),(11,398947244),(12,306058625),(13,216450241),(14,129032806),(15,42874080)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r31 (χ : DirichletCharacter ℂ 31) :
    ∃ k : ℕ, 0 < k ∧ rad 31 k < ‖app k χ‖ :=
  entry (K := 24) (vs := v31) (ps := p31) (b := 16711976)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v32 : Terms := [(0,-7),(1,1059),(2,-1117),(3,-258),(4,-319),(5,-405),(6,414),(7,-393),(8,1),(9,-186),(10,162),(11,-219),(12,320),(13,92),(14,371),(15,179),(16,15),(17,256),(18,182),(19,-311),(20,320),(21,156),(22,108),(23,202),(24,1),(25,263),(26,151),(27,46),(28,-319),(29,-288),(30,-452),(31,194)]
private def p32 : Terms := [(1,3131861492),(2,2149832822),(3,1689687310),(4,1397011664),(5,1182631216),(6,1012085648),(7,868838552),(8,743804954),(9,631496590),(10,528350038),(11,431910806),(12,340398202),(13,252456142),(14,167000386),(15,83118540)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r32 (χ : DirichletCharacter ℂ 32) :
    ∃ k : ℕ, 0 < k ∧ rad 32 k < ‖app k χ‖ :=
  entry (K := 3) (vs := v32) (ps := p32) (b := 325934400)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v33 : Terms := [(0,6),(1,906),(2,-463),(3,-706),(4,-48),(5,-314),(6,412),(7,-303),(8,-59),(9,-273),(10,111),(11,-246),(12,108),(13,-178),(14,120),(15,165),(16,203),(17,-129),(18,172),(19,64),(20,170),(21,313),(22,234),(23,73),(24,-60),(25,255),(26,37),(27,-20),(28,5),(29,-63),(30,-192),(31,-60),(32,-27)]
private def p33 : Terms := [(1,3232181083),(2,2221551975),(3,1749130973),(4,1449437634),(5,1230519163),(6,1056847817),(7,911380873),(8,784761229),(9,671342662),(10,567465856),(11,470617919),(12,378984476),(13,291193717),(14,206159915),(15,122982669),(16,40877416)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r33 (χ : DirichletCharacter ℂ 33) :
    ∃ k : ℕ, 0 < k ∧ rad 33 k < ‖app k χ‖ :=
  entry (K := 3) (vs := v33) (ps := p33) (b := 342357510)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v34 : Terms := [(1,-6113),(2,6240),(3,6437),(4,6995),(5,6926),(6,-6610),(7,6877),(8,6855),(9,-6776),(10,-6978),(11,6714),(12,-7158),(13,-7195),(14,-6977),(15,-6822),(16,7332),(18,7070),(19,-6935),(20,-7006),(21,-6716),(22,-6839),(23,7167),(24,-6861),(25,-7147),(26,7193),(27,6919),(28,-7026),(29,6760),(30,6915),(31,7024),(32,6692),(33,-6752)]
private def p34 : Terms := [(1,3354441444),(2,2313775772),(3,1827648690),(4,1519510810),(5,1294630718),(6,1116411520),(7,967303504),(8,837675314),(9,721720938),(10,615683780),(11,516989424),(12,423787210),(13,334685146),(14,248591652),(15,164611880),(16,81978450)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r34 (χ : DirichletCharacter ℂ 34) :
    ∃ k : ℕ, 0 < k ∧ rad 34 k < ‖app k χ‖ :=
  entry (K := 32) (vs := v34) (ps := p34) (b := 12665850)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v35 : Terms := [(0,6),(1,792),(2,-558),(3,-368),(4,110),(5,-607),(6,284),(7,-676),(8,-71),(9,-36),(10,262),(11,-83),(12,74),(13,-157),(14,425),(15,481),(16,114),(17,-95),(18,94),(19,-119),(20,192),(21,461),(22,177),(23,-47),(24,-78),(25,-48),(26,203),(27,78),(28,-233),(29,54),(30,-316),(31,-104),(32,-114),(33,14),(34,94)]
private def p35 : Terms := [(1,3432747351),(2,2364826723),(3,1867760804),(4,1553932936),(5,1325832445),(6,1145794430),(7,995761095),(8,865827871),(9,750028498),(10,644507537),(11,546629721),(12,454505674),(13,366722094),(14,282178165),(15,199980786),(16,119374494),(17,39690688)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r35 (χ : DirichletCharacter ℂ 35) :
    ∃ k : ℕ, 0 < k ∧ rad 35 k < ‖app k χ‖ :=
  entry (K := 3) (vs := v35) (ps := p35) (b := 375293485)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v36 : Terms := [(0,-13),(1,1073),(2,-1032),(3,-722),(4,-142),(5,-336),(6,283),(7,-272),(8,-74),(9,3),(10,367),(11,-120),(12,5),(13,-14),(14,307),(15,368),(16,223),(17,-3),(18,16),(19,133),(20,222),(21,290),(22,272),(23,-71),(24,5),(25,58),(26,166),(27,3),(28,-74),(29,-43),(30,-215),(31,-108),(32,-142),(33,-95),(34,-333),(35,218)]
private def p36 : Terms := [(1,3532997740),(2,2436390276),(3,1926959522),(4,1606019912),(5,1373280998),(6,1190008450),(7,1037635940),(8,905983626),(9,788924274),(10,682502310),(11,584018856),(12,491544356),(13,403641308),(14,319196608),(15,237314698),(16,157246762),(17,78339964)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r36 (χ : DirichletCharacter ℂ 36) :
    ∃ k : ℕ, 0 < k ∧ rad 36 k < ‖app k χ‖ :=
  entry (K := 3) (vs := v36) (ps := p36) (b := 391817916)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v37 : Terms := [(1,878),(2,-211),(3,-423),(4,-481),(5,-112),(6,-51),(7,-369),(8,430),(9,-282),(10,-323),(11,-216),(12,365),(13,14),(14,71),(15,-83),(16,-137),(17,-494),(18,542),(19,-356),(20,414),(21,286),(22,332),(23,-16),(24,-180),(25,-158),(26,132),(27,424),(28,399),(29,-526),(30,103),(31,163),(32,-158),(33,491),(34,129),(35,-152),(36,-249)]
private def p37 : Terms := [(1,3641025611),(2,2515241961),(3,1992959716),(4,1664423710),(5,1426563020),(6,1239573352),(7,1084378702),(8,950523626),(9,831718290),(10,723906252),(11,624323482),(12,530998755),(13,442468223),(14,357603854),(15,275504866),(16,195424919),(17,116721606),(18,38819529)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r37 (χ : DirichletCharacter ℂ 37) :
    ∃ k : ℕ, 0 < k ∧ rad 37 k < ‖app k χ‖ :=
  entry (K := 4) (vs := v37) (ps := p37) (b := 280031910)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v38 : Terms := [(1,-71),(2,-104),(3,-2384),(4,-3238),(5,2035),(6,1696),(7,-3391),(8,227),(9,3970),(10,-1401),(11,4182),(12,2525),(13,3532),(14,2407),(15,700),(16,2830),(17,-4353),(18,-2612),(20,3118),(21,4542),(22,-3011),(23,-391),(24,-2144),(25,-3514),(26,-2485),(27,-4062),(28,1814),(29,-4161),(30,-498),(31,3093),(32,-1411),(33,-2457),(34,3047),(35,2071),(36,-912),(37,1007)]
private def p38 : Terms := [(1,3755401298),(2,2600096352),(3,2064615062),(4,1728132908),(5,1484798220),(6,1293736088),(7,1135360726),(8,998940506),(9,878022590),(10,768448474),(11,667388850),(12,572829020),(13,483277584),(14,397590342),(15,314858250),(16,234334700),(17,155383978),(18,77444698)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r38 (χ : DirichletCharacter ℂ 38) :
    ∃ k : ℕ, 0 < k ∧ rad 38 k < ‖app k χ‖ :=
  entry (K := 16) (vs := v38) (ps := p38) (b := 41448728)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v39 : Terms := [(0,4),(1,1698),(2,-1472),(3,-2254),(4,843),(5,-1125),(6,1942),(7,-863),(8,-763),(9,-1611),(10,1058),(11,-1001),(12,-1382),(13,-403),(14,977),(15,1753),(16,963),(17,622),(18,1627),(19,-774),(20,-775),(21,1580),(22,977),(23,684),(24,1464),(25,858),(26,394),(27,-1599),(28,-783),(29,815),(30,-1590),(31,-876),(32,-946),(33,1674),(34,-737),(35,863),(36,-1677),(37,-790),(38,816)]
private def p39 : Terms := [(1,3854739492),(2,2670757570),(3,2122919422),(4,1779330050),(5,1531356915),(6,1337054631),(7,1176327092),(8,1038166052),(9,915955326),(10,805434136),(11,703706550),(12,608714036),(13,518936469),(14,433211652),(15,350621074),(16,270415511),(17,191962673),(18,114710713),(19,38160134)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r39 (χ : DirichletCharacter ℂ 39) :
    ∃ k : ℕ, 0 < k ∧ rad 39 k < ‖app k χ‖ :=
  entry (K := 12) (vs := v39) (ps := p39) (b := 65471055)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v40 : Terms := [(0,-9),(1,1082),(2,-1165),(3,-575),(4,-201),(5,-652),(6,533),(7,-275),(8,-204),(9,156),(10,445),(11,-105),(12,197),(13,-53),(14,231),(15,478),(16,211),(17,-10),(18,94),(19,-28),(20,13),(21,348),(22,334),(23,-157),(24,211),(25,15),(26,-21),(27,-68),(28,197),(29,-10),(30,-410),(31,-89),(32,-204),(33,66),(34,38),(35,91),(36,-202),(37,-22),(38,-237),(39,145)]
private def p40 : Terms := [(1,3941959806),(2,2729925362),(3,2170351822),(4,1820274346),(5,1568279094),(6,1371349950),(7,1208880360),(8,1069585014),(9,946683992),(10,835813668),(11,734010970),(12,639172912),(13,549749740),(14,464559868),(15,382673870),(16,303337960),(17,225921072),(18,149878220),(19,74721776)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r40 (χ : DirichletCharacter ℂ 40) :
    ∃ k : ℕ, 0 < k ∧ rad 40 k < ‖app k χ‖ :=
  entry (K := 4) (vs := v40) (ps := p40) (b := 315882640)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v41 : Terms := [(1,724),(2,-141),(3,-326),(4,-165),(5,-426),(6,-61),(7,-59),(8,-307),(9,-315),(10,505),(11,-76),(12,-112),(13,85),(14,-127),(15,602),(16,236),(17,-432),(18,224),(19,-433),(20,227),(21,45),(22,421),(23,-401),(24,318),(25,-353),(26,-519),(27,404),(28,-193),(29,-27),(30,-142),(31,-328),(32,344),(33,542),(34,-37),(35,373),(36,371),(37,156),(38,70),(39,-297),(40,-185)]
private def p41 : Terms := [(1,4042237083),(2,2801412319),(3,2229367033),(4,1872066311),(5,1615314813),(6,1415024698),(7,1250078912),(8,1108914795),(9,984587638),(10,872630733),(11,770013237),(12,674586545),(13,584770234),(14,499362588),(15,417421554),(16,338187119),(17,261027352),(18,185400971),(19,110829430),(20,36875343)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r41 (χ : DirichletCharacter ℂ 41) :
    ∃ k : ℕ, 0 < k ∧ rad 41 k < ‖app k χ‖ :=
  entry (K := 4) (vs := v41) (ps := p41) (b := 328428901)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v42 : Terms := [(0,-27),(1,1074),(2,-899),(3,-672),(4,-49),(5,-444),(6,411),(7,-407),(8,-129),(9,88),(10,344),(11,-169),(12,29),(13,-16),(14,284),(15,361),(16,8),(17,-78),(18,-60),(19,-27),(20,193),(21,42),(22,289),(23,41),(24,-7),(25,186),(26,29),(27,24),(28,-236),(29,15),(30,-209),(31,-34),(32,-20),(33,12),(34,58),(35,327),(36,-67),(37,71),(38,-1),(39,6),(40,-91),(41,-70)]
private def p42 : Terms := [(1,4134132958),(2,2864936160),(3,2280834392),(4,1916722194),(5,1655622738),(6,1452376684),(7,1285356076),(8,1142720516),(9,1017360828),(10,904706608),(11,801658636),(12,706022668),(13,616186914),(14,530928638),(15,449292472),(16,370510752),(17,293948952),(18,219068018),(19,145395716),(20,72505674)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r42 (χ : DirichletCharacter ℂ 42) :
    ∃ k : ℕ, 0 < k ∧ rad 42 k < ‖app k χ‖ :=
  entry (K := 3) (vs := v42) (ps := p42) (b := 497922726)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v43 : Terms := [(1,375),(2,-580),(3,-45),(4,325),(5,-273),(6,405),(7,1),(8,20),(9,-212),(10,193),(11,181),(12,-149),(13,141),(14,35),(15,194),(16,-111),(17,-149),(18,-305),(19,46),(20,112),(21,20),(22,309),(23,-420),(24,-79),(25,52),(26,486),(27,-19),(28,-400),(29,321),(30,-318),(31,-143),(32,18),(33,-167),(34,157),(35,-192),(36,9),(37,-65),(38,321),(39,-62),(40,-61),(41,170),(42,40)]
private def p43 : Terms := [(1,4234271602),(2,2936244205),(3,2339630096),(4,1968252758),(5,1702353351),(6,1495700928),(7,1326155855),(8,1181599953),(9,1054758870),(10,940957860),(11,837028989),(12,740731489),(13,650421479),(14,564854247),(15,483060031),(16,404262436),(17,327822751),(18,253202035),(19,179932248),(20,107594978),(21,35804917)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r43 (χ : DirichletCharacter ℂ 43) :
    ∃ k : ℕ, 0 < k ∧ rad 43 k < ‖app k χ‖ :=
  entry (K := 3) (vs := v43) (ps := p43) (b := 516705845)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v44 : Terms := [(0,-6),(1,778),(2,-1023),(3,-811),(4,-105),(5,-308),(6,435),(7,273),(8,-100),(9,475),(10,166),(11,-184),(12,28),(13,360),(14,259),(15,616),(16,-64),(17,-201),(18,121),(19,-427),(20,249),(21,28),(22,21),(23,361),(24,249),(25,287),(26,109),(27,29),(28,-65),(29,-490),(30,6),(31,-482),(32,28),(33,162),(34,69),(35,-351),(36,-100),(37,-475),(38,155),(39,60),(40,-106),(41,298),(42,-469),(43,325)]
private def p44 : Terms := [(1,4342981718),(2,3015681484),(3,2406114724),(4,2027034002),(5,1755898286),(6,1545404214),(7,1372900660),(8,1225990782),(9,1097234696),(10,981853062),(11,876608788),(12,779213644),(13,687991084),(14,601674032),(15,519277008),(16,440013810),(17,363240536),(18,288416634),(19,215076266),(20,142806928),(21,71232454)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r44 (χ : DirichletCharacter ℂ 44) :
    ∃ k : ℕ, 0 < k ∧ rad 44 k < ‖app k χ‖ :=
  entry (K := 4) (vs := v44) (ps := p44) (b := 366181376)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v45 : Terms := [(0,-2),(1,961),(2,-491),(3,-821),(4,-294),(5,-521),(6,554),(7,-31),(8,409),(9,-86),(10,560),(11,-522),(12,3),(13,-312),(14,-145),(15,195),(16,-286),(17,-530),(18,89),(19,-79),(20,-67),(21,159),(22,346),(23,-149),(24,62),(25,-129),(26,69),(27,90),(28,391),(29,373),(30,-176),(31,442),(32,226),(33,69),(34,423),(35,244),(36,-86),(37,-441),(38,-220),(39,198),(40,-133),(41,389),(42,-316),(43,-256),(44,13)]
private def p45 : Terms := [(1,4450975367),(2,3094448327),(3,2471973393),(4,2085231936),(5,1808900427),(6,1594603267),(7,1419177500),(8,1269947737),(9,1139308295),(10,1022374987),(11,915841027),(12,817370942),(13,725255125),(14,638203056),(15,555213467),(16,475489578),(17,398381127),(18,323345218),(19,249916676),(20,177686799),(21,106287203),(22,35375334)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r45 (χ : DirichletCharacter ℂ 45) :
    ∃ k : ℕ, 0 < k ∧ rad 45 k < ‖app k χ‖ :=
  entry (K := 6) (vs := v45) (ps := p45) (b := 218104290)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v46 : Terms := [(1,800),(2,-726),(3,-389),(4,-71),(5,-196),(6,356),(7,-205),(8,-100),(9,117),(10,169),(11,-267),(12,108),(13,-181),(14,140),(15,141),(16,-184),(17,-221),(18,-98),(19,23),(20,-74),(21,150),(22,364),(24,167),(25,71),(26,116),(27,86),(28,-72),(29,-115),(30,-119),(31,233),(32,-155),(33,87),(34,184),(35,12),(36,27),(37,79),(38,-56),(39,213),(40,208),(41,6),(42,-127),(43,-179),(44,-199),(45,51)]
private def p46 : Terms := [(1,4534618338),(2,3150007950),(3,2515763106),(4,2122493810),(5,1842094404),(6,1625117118),(7,1447887208),(8,1297450592),(9,1166036154),(10,1048654584),(11,941929612),(12,843478288),(13,751557532),(14,664853574),(15,582348802),(16,503235498),(17,426856510),(18,352665722),(19,280197572),(20,209046160),(21,138848636),(22,69271508)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r46 (χ : DirichletCharacter ℂ 46) :
    ∃ k : ℕ, 0 < k ∧ rad 46 k < ‖app k χ‖ :=
  entry (K := 3) (vs := v46) (ps := p46) (b := 573219570)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v47 : Terms := [(1,596),(2,-59),(3,-391),(4,165),(5,-279),(6,18),(7,-561),(8,69),(9,-13),(10,-154),(11,-455),(12,-238),(13,-61),(14,-43),(15,325),(16,67),(17,-65),(18,216),(19,317),(20,-22),(21,392),(22,-112),(23,-15),(24,106),(25,72),(26,-221),(27,288),(28,-152),(29,-37),(30,220),(31,40),(32,-449),(33,151),(34,-204),(35,488),(36,253),(37,59),(38,-201),(39,103),(40,234),(41,-39),(42,112),(43,-363),(44,237),(45,-216),(46,-7)]
private def p47 : Terms := [(1,4643612917),(2,3229700746),(3,2582473213),(4,2181469137),(5,1895800142),(6,1674945500),(7,1494718301),(8,1341885694),(9,1208510038),(10,1089496673),(11,981399413),(12,881786671),(13,788881848),(14,701347041),(15,618147364),(16,538463369),(17,461630154),(18,387097021),(19,314396983),(20,243125324),(21,172922832),(22,103462482),(23,34439437)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r47 (χ : DirichletCharacter ℂ 47) :
    ∃ k : ℕ, 0 < k ∧ rad 47 k < ‖app k χ‖ :=
  entry (K := 4) (vs := v47) (ps := p47) (b := 405688114)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v48 : Terms := [(0,-9),(1,1056),(2,-1069),(3,-671),(4,-195),(5,-426),(6,450),(7,-175),(8,-4),(9,-89),(10,327),(11,-144),(13,-139),(14,236),(15,308),(16,6),(17,48),(18,21),(19,-24),(20,197),(21,198),(22,175),(23,-28),(24,11),(25,283),(26,284),(27,-48),(28,197),(29,-35),(30,-223),(31,-147),(32,5),(33,122),(34,16),(35,126),(37,-33),(38,12),(39,70),(40,-4),(41,-60),(42,-182),(43,8),(44,-196),(45,-23),(46,-192),(47,126)]
private def p48 : Terms := [(1,4743801322),(2,3300991942),(3,2641183942),(4,2232844298),(5,1942301950),(6,1717963822),(7,1535130422),(8,1380289910),(9,1245338416),(10,1125075776),(11,1015985678),(12,915588020),(13,822072070),(14,734075752),(15,650546784),(16,570653528),(17,493722478),(18,419198288),(19,346611492),(20,275557616),(21,205680182),(22,136657278),(23,68191178)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r48 (χ : DirichletCharacter ℂ 48) :
    ∃ k : ℕ, 0 < k ∧ rad 48 k < ‖app k χ‖ :=
  entry (K := 4) (vs := v48) (ps := p48) (b := 418896336)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v49 : Terms := [(0,2),(1,349),(2,-695),(3,-184),(4,203),(5,-182),(6,620),(7,-880),(8,261),(9,335),(10,583),(11,-87),(12,-393),(14,481),(15,260),(16,-230),(17,-347),(18,-280),(19,229),(20,-14),(21,354),(22,615),(23,56),(24,-299),(25,479),(26,-241),(27,-498),(28,225),(29,67),(30,-537),(31,94),(32,149),(33,300),(34,61),(35,328),(36,138),(37,293),(38,53),(39,-391),(40,-348),(41,-43),(42,-525),(43,-229),(44,-86),(45,-309),(46,-142),(47,177),(48,393)]
private def p49 : Terms := [(1,4852121239),(2,3380047565),(3,2707292826),(4,2291252249),(5,1995472077),(6,1767285891),(7,1581482274),(8,1424269755),(9,1287378271),(10,1165501822),(11,1055053328),(12,953504503),(13,859010170),(14,770183198),(15,685953984),(16,605477588),(17,528072334),(18,453176549),(19,380318187),(20,309092028),(21,239142742),(22,170152429),(23,101829312),(24,33899740)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r49 (χ : DirichletCharacter ℂ 49) :
    ∃ k : ℕ, 0 < k ∧ rad 49 k < ‖app k χ‖ :=
  entry (K := 6) (vs := v49) (ps := p49) (b := 248745462)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v50 : Terms := [(0,-7),(1,914),(2,-768),(3,-433),(4,-196),(5,-618),(6,346),(7,-249),(8,-22),(9,-15),(10,220),(11,-65),(12,199),(13,-259),(14,163),(15,442),(16,-111),(17,15),(18,24),(19,38),(20,6),(21,257),(22,64),(23,-204),(24,210),(25,12),(26,315),(27,212),(28,-37),(29,21),(30,-102),(31,-197),(32,-178),(33,115),(34,-41),(35,290),(36,-81),(37,-109),(38,32),(39,79),(40,-86),(41,270),(42,-189),(43,96),(44,190),(45,-185),(46,98),(47,-211),(48,-182),(49,82)]
private def p50 : Terms := [(1,4944148992),(2,3443509468),(3,2758503860),(4,2335455758),(5,2035128556),(6,1803783002),(7,1615695140),(8,1456794466),(9,1318644080),(10,1195832428),(11,1084701808),(12,982675120),(13,887872610),(14,798882682),(15,714617084),(16,634218368),(17,556995532),(18,482380830),(19,409898464),(20,339142132),(21,269757142),(22,201428040),(23,133867930),(24,66809966)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r50 (χ : DirichletCharacter ℂ 50) :
    ∃ k : ℕ, 0 < k ∧ rad 50 k < ‖app k χ‖ :=
  entry (K := 4) (vs := v50) (ps := p50) (b := 446126100)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v51 : Terms := [(0,3),(1,675),(2,-614),(3,-551),(4,187),(5,-196),(6,577),(7,-97),(8,-107),(9,-69),(10,216),(11,-263),(12,-135),(13,-35),(14,250),(15,42),(16,46),(17,-205),(18,79),(19,-213),(20,18),(21,8),(22,187),(23,-59),(24,20),(25,68),(26,319),(27,-308),(28,-216),(29,-203),(30,-137),(31,6),(32,-58),(33,345),(34,199),(35,57),(36,184),(37,-11),(38,85),(39,105),(40,40),(41,89),(42,-212),(43,209),(44,30),(45,167),(46,-51),(47,-109),(48,-179),(49,-57),(50,37)]
private def p51 : Terms := [(1,5044309302),(2,3514737886),(3,2817116514),(4,2386696845),(5,2081459142),(6,1846591463),(7,1655856974),(8,1494905560),(9,1355134143),(10,1231024533),(11,1118848848),(12,1015980700),(13,920505718),(14,830986887),(15,746317982),(16,665627882),(17,588216069),(18,513508446),(19,441024766),(20,370356584),(21,301149413),(22,233089264),(23,165892793),(24,99298847),(25,33060449)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r51 (χ : DirichletCharacter ℂ 51) :
    ∃ k : ℕ, 0 < k ∧ rad 51 k < ‖app k χ‖ :=
  entry (K := 4) (vs := v51) (ps := p51) (b := 460137045)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v52 : Terms := [(0,-4),(1,913),(2,-987),(3,-472),(4,-90),(5,-192),(6,355),(7,-231),(8,-95),(9,6),(10,295),(11,-133),(12,51),(13,-294),(14,51),(15,183),(16,-60),(17,45),(18,40),(19,-129),(20,-30),(21,185),(22,227),(23,-225),(24,229),(25,170),(26,16),(27,197),(28,229),(29,8),(30,-42),(31,-135),(32,-29),(33,83),(34,101),(35,78),(36,-60),(37,-48),(38,52),(39,277),(40,51),(41,16),(42,17),(43,-47),(44,-95),(45,-20),(46,169),(47,-119),(48,-90),(49,26),(50,-431),(51,153)]
private def p52 : Terms := [(1,5144461196),(2,3585947512),(3,2875699840),(4,2437897762),(5,2127738458),(6,1889337032),(7,1695943718),(8,1532929066),(9,1391522990),(10,1266101612),(11,1152865522),(12,1049139450),(13,952974152),(14,862907308),(15,777813924),(16,696809406),(17,619183092),(18,544353970),(19,471837368),(20,401222050),(21,332152728),(22,264316496),(23,197432576),(24,131243760),(25,65509574)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r52 (χ : DirichletCharacter ℂ 52) :
    ∃ k : ℕ, 0 < k ∧ rad 52 k < ‖app k χ‖ :=
  entry (K := 4) (vs := v52) (ps := p52) (b := 473921032)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v53 : Terms := [(1,180),(2,1123),(3,-1042),(4,-3008),(5,-4626),(6,-726),(7,4620),(8,4539),(9,1461),(10,4633),(11,-3766),(12,3174),(13,-3537),(14,-3181),(15,4341),(16,-5135),(17,2508),(18,1016),(19,3370),(20,-4519),(21,-4289),(22,3064),(23,5084),(24,-4360),(25,-1893),(26,1448),(27,-1260),(28,1858),(29,4422),(30,-5256),(31,-3125),(32,4540),(33,4565),(34,-3406),(35,-831),(36,-2717),(37,5164),(38,-4075),(39,3279),(40,3600),(41,-3228),(42,3554),(43,-4608),(44,-1356),(45,-4721),(46,-4766),(47,896),(48,4411),(49,3093),(50,732),(51,-1438),(52,353)]
private def p53 : Terms := [(1,5263160499),(2,3674955642),(3,2951333881),(4,2505403210),(5,2189577285),(6,1946897112),(7,1750100967),(8,1584279640),(9,1440495627),(10,1313019155),(11,1197979787),(12,1092652795),(13,995053486),(14,903694146),(15,817431304),(16,735365597),(17,656777181),(18,581076429),(19,507774200),(20,436456409),(21,366766201),(22,298390507),(23,231050596),(24,164492229),(25,98480294),(26,32791025)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r53 (χ : DirichletCharacter ℂ 53) :
    ∃ k : ℕ, 0 < k ∧ rad 53 k < ‖app k χ‖ :=
  entry (K := 32) (vs := v53) (ps := p53) (b := 25245914)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v54 : Terms := [(0,-8),(1,938),(2,-778),(3,-713),(4,16),(5,-288),(6,396),(7,-235),(8,-177),(9,-1),(10,206),(11,47),(12,-114),(13,-287),(14,200),(15,276),(16,-137),(17,-202),(18,2),(19,4),(20,-73),(21,183),(22,-33),(23,-116),(24,20),(25,122),(26,323),(27,11),(28,115),(29,-46),(30,-96),(31,194),(32,51),(33,154),(34,189),(35,214),(36,3),(37,169),(38,11),(39,112),(40,130),(41,8),(42,-135),(43,-71),(44,17),(45,-2),(46,43),(47,-135),(48,-6),(49,-19),(50,-103),(51,-144),(52,-195),(53,112)]
private def p54 : Terms := [(1,5344741304),(2,3728313948),(3,2992783820),(4,2540186664),(5,2220153152),(6,1974651746),(7,1775907272),(8,1608730762),(9,1464018514),(10,1335933502),(11,1220534636),(12,1115047936),(13,1017453364),(14,926237676),(15,840238082),(16,758541768),(17,680417516),(18,605269432),(19,532602284),(20,461998486),(21,393099636),(22,325592534),(23,259199406),(24,193668716),(25,128769018),(26,64282260)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r54 (χ : DirichletCharacter ℂ 54) :
    ∃ k : ℕ, 0 < k ∧ rad 54 k < ‖app k χ‖ :=
  entry (K := 4) (vs := v54) (ps := p54) (b := 502270200)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v55 : Terms := [(0,3),(1,904),(2,-904),(3,-571),(4,23),(5,-574),(6,756),(7,-415),(8,-31),(9,291),(10,526),(11,-2475),(12,-46),(13,-146),(14,652),(15,113),(16,499),(17,-348),(18,-547),(19,250),(20,28),(21,279),(22,2283),(23,-338),(24,-28),(25,-217),(26,295),(27,-135),(28,-155),(29,184),(30,-208),(31,398),(32,-207),(33,2135),(34,392),(35,156),(36,245),(37,11),(38,-104),(39,142),(40,54),(41,72),(42,-654),(43,-510),(44,-1953),(45,229),(46,191),(47,-459),(48,-296),(49,155),(50,-136),(51,524),(52,-290),(53,-257),(54,367)]
private def p55 : Terms := [(1,5457334994),(2,3811456674),(3,3062792463),(4,2602305545),(5,2276843279),(6,2027301030),(7,1825390459),(8,1655642452),(9,1508786776),(10,1378879392),(11,1261908124),(12,1155049405),(13,1056247910),(14,963964153),(15,877016490),(16,794477359),(17,715605336),(18,639796047),(19,566548903),(20,495442411),(21,426115625),(22,358254962),(23,291582693),(24,225849253),(25,160826026),(26,96299806),(27,32067444)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r55 (χ : DirichletCharacter ℂ 55) :
    ∃ k : ℕ, 0 < k ∧ rad 55 k < ‖app k χ‖ :=
  entry (K := 8) (vs := v55) (ps := p55) (b := 198591360)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v56 : Terms := [(0,-5),(1,1215),(2,-1025),(3,-687),(4,-194),(5,-612),(6,472),(7,-1323),(8,-119),(9,335),(10,252),(11,-323),(12,70),(13,-311),(14,155),(15,428),(16,-77),(17,60),(18,-93),(19,-273),(20,122),(21,1180),(22,-8),(23,133),(24,201),(25,297),(26,272),(27,-222),(28,7),(29,58),(30,-15),(31,51),(32,202),(33,252),(34,112),(35,1100),(36,122),(37,-195),(38,114),(39,306),(40,-78),(41,146),(42,-136),(43,-187),(44,70),(45,-246),(46,-9),(47,121),(48,-120),(49,-993),(50,21),(51,-125),(52,-194),(53,-296),(54,-245),(55,391)]
private def p56 : Terms := [(1,5553743380),(2,3879034132),(3,3117853882),(4,2650093842),(5,2319818260),(6,2066848692),(7,1862383996),(8,1690675678),(9,1542285330),(10,1411163322),(11,1293225680),(12,1185599212),(13,1086193320),(14,993442520),(15,906145384),(16,823360494),(17,744335206),(18,668457152),(19,595219926),(20,524197588),(21,455027140),(22,387393300),(23,321018526),(24,255654346),(25,191074628),(26,127069590),(27,63441498)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r56 (χ : DirichletCharacter ℂ 56) :
    ∃ k : ℕ, 0 < k ∧ rad 56 k < ‖app k χ‖ :=
  entry (K := 6) (vs := v56) (ps := p56) (b := 305398296)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v57 : Terms := [(0,2),(1,1820),(2,794),(3,-1838),(4,-1446),(5,-539),(6,-1145),(7,-2169),(8,-909),(9,1954),(10,-1694),(11,671),(12,1787),(13,148),(14,592),(15,592),(16,1954),(17,-1635),(18,491),(19,-312),(20,1162),(21,2392),(22,-1575),(23,-1621),(24,955),(25,-295),(26,-1937),(27,-2247),(28,1941),(29,-1603),(30,1901),(31,1873),(32,164),(33,-1064),(34,1732),(35,1825),(36,-2179),(37,-1080),(38,307),(39,-134),(40,1332),(41,-1920),(42,-513),(43,-453),(44,-430),(45,-1761),(46,-731),(47,1931),(48,-2236),(49,1145),(50,1938),(51,1865),(52,377),(53,1376),(54,1119),(55,-1422),(56,-1102)]
private def p57 : Terms := [(1,5663877806),(2,3959819859),(3,3185606498),(4,2710056661),(5,2374451110),(6,2117538152),(7,1910003428),(8,1735818194),(9,1585377323),(10,1452524127),(11,1333103304),(12,1224192574),(13,1123664528),(14,1029928178),(15,941762924),(16,858212359),(17,778512740),(18,702043451),(19,628291885),(20,556828032),(21,487285272),(22,419347188),(23,352735679),(24,287203418),(25,222525255),(26,158494563),(27,94917540),(28,31609616)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r57 (χ : DirichletCharacter ℂ 57) :
    ∃ k : ℕ, 0 < k ∧ rad 57 k < ‖app k χ‖ :=
  entry (K := 24) (vs := v57) (ps := p57) (b := 42983415)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v58 : Terms := [(1,747),(2,-686),(3,-356),(4,-125),(5,-374),(6,285),(7,-154),(8,-149),(9,73),(10,284),(11,-66),(12,-140),(13,-24),(14,153),(15,171),(16,-127),(17,-33),(18,-32),(19,-174),(20,-78),(21,116),(22,63),(23,-113),(24,67),(25,151),(26,-33),(27,26),(28,284),(30,20),(31,137),(32,-114),(33,190),(34,11),(35,216),(36,201),(37,135),(38,166),(39,172),(40,164),(41,-113),(42,-113),(43,-201),(44,141),(45,90),(46,92),(47,-261),(48,-3),(49,-205),(50,-121),(51,-136),(52,-30),(53,32),(54,-46),(55,89),(56,-260),(57,143)]
private def p58 : Terms := [(1,5745217842),(2,4012857782),(3,3226656276),(4,2744360326),(5,2404466704),(6,2144650554),(7,1935084428),(8,1759459566),(9,1608003468),(10,1474453270),(11,1354581964),(12,1245416856),(13,1144796086),(14,1051101724),(15,963093650),(16,879800976),(17,800448688),(18,724407750),(19,651159104),(20,580268246),(21,511365812),(22,444132842),(23,378290970),(24,313592460),(25,249814162),(26,186751492),(27,124214250),(28,62021738)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r58 (χ : DirichletCharacter ℂ 58) :
    ∃ k : ℕ, 0 < k ∧ rad 58 k < ‖app k χ‖ :=
  entry (K := 4) (vs := v58) (ps := p58) (b := 560588908)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v59 : Terms := [(1,454),(2,-483),(3,-117),(4,129),(5,-27),(6,210),(7,238),(8,-129),(9,-24),(10,45),(11,167),(12,88),(13,-128),(14,-188),(15,51),(16,235),(17,64),(18,-55),(19,-408),(20,40),(21,-320),(22,-153),(23,-174),(24,-112),(25,-357),(26,137),(27,-65),(28,267),(29,130),(30,209),(31,-216),(32,-268),(33,-383),(34,21),(35,-229),(36,61),(37,154),(38,200),(39,254),(40,280),(41,-115),(42,249),(43,-58),(44,3),(45,-44),(46,308),(47,301),(48,-65),(49,-165),(50,332),(51,136),(52,-56),(53,-245),(54,150),(55,-292),(56,-99),(57,355),(58,-144)]
private def p59 : Terms := [(1,5854320896),(2,4092634426),(3,3293422359),(4,2803359349),(5,2458158841),(6,2194422158),(7,1981808610),(8,1803729650),(9,1650245199),(10,1514985502),(11,1393652123),(12,1283222440),(13,1181498588),(14,1086836659),(15,997976361),(16,913932163),(17,833917663),(18,757295015),(19,683538717),(20,612209340),(21,542933893),(22,475391663),(23,409302519),(24,344418967),(25,280518464),(26,217398118),(27,154870194),(28,92757821),(29,30892085)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r59 (χ : DirichletCharacter ℂ 59) :
    ∃ k : ℕ, 0 < k ∧ rad 59 k < ‖app k χ‖ :=
  entry (K := 6) (vs := v59) (ps := p59) (b := 330987581)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v60 : Terms := [(0,-9),(1,1114),(2,-981),(3,-681),(4,-84),(5,-499),(6,325),(7,-304),(8,-63),(9,10),(10,151),(11,-251),(12,-32),(13,-143),(14,265),(15,236),(16,-11),(17,-7),(18,-79),(19,-115),(20,4),(21,224),(22,237),(23,1),(24,36),(25,74),(26,234),(27,-33),(28,157),(29,67),(30,-4),(31,92),(32,157),(33,164),(34,114),(35,268),(36,36),(37,-48),(38,71),(39,132),(40,4),(41,18),(42,-146),(43,-52),(44,-11),(45,-206),(46,30),(47,-18),(48,-32),(49,116),(50,-115),(51,12),(52,-63),(53,-21),(54,-33),(55,71),(56,-84),(57,23),(58,-195),(59,26)]
private def p60 : Terms := [(1,5945419354),(2,4155046364),(3,3343462034),(4,2846268596),(5,2496395738),(6,2229371590),(7,2014342224),(8,1834438690),(9,1679553854),(10,1543211072),(11,1421040118),(12,1309968856),(13,1207763184),(14,1112752994),(15,1023658478),(16,939478708),(17,859415920),(18,782823844),(19,709170036),(20,638009828),(21,568967372),(22,501718670),(23,435982906),(24,371511564),(25,308082692),(26,245494984),(27,183562502),(28,122111652),(29,60977374)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r60 (χ : DirichletCharacter ℂ 60) :
    ∃ k : ℕ, 0 < k ∧ rad 60 k < ‖app k χ‖ :=
  entry (K := 4) (vs := v60) (ps := p60) (b := 590538840)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v61 : Terms := [(1,1149),(2,-131),(3,-594),(4,-551),(5,627),(6,-121),(7,-399),(8,658),(9,151),(10,-706),(11,914),(12,408),(13,-1136),(14,-384),(15,-713),(16,-949),(17,-741),(18,97),(19,-786),(20,775),(21,78),(22,-1019),(23,-696),(24,-742),(25,283),(26,916),(27,-459),(28,762),(29,-1195),(30,1104),(31,-817),(32,928),(33,-995),(34,587),(35,-625),(36,-492),(37,568),(38,873),(39,936),(40,-80),(41,-584),(42,579),(43,36),(44,631),(45,1042),(46,726),(47,653),(48,1064),(49,-198),(50,-739),(51,730),(52,-374),(53,-723),(54,140),(55,155),(56,-677),(57,595),(58,524),(59,-203),(60,-714)]
private def p61 : Terms := [(1,6062186600),(2,4242221171),(3,3417360411),(4,2912133872),(5,2556688077),(6,2285476934),(7,2067133684),(8,1884508960),(9,1727328278),(10,1589007835),(11,1465105973),(12,1352500214),(13,1248920919),(14,1152670816),(15,1062450412),(16,977244228),(17,896242182),(18,818789057),(19,744345849),(20,672462736),(21,602759497),(22,534909953),(23,468631544),(24,403674646),(25,339817274),(26,276859092),(27,214615752),(28,152916320),(29,91598711),(30,30507973)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r61 (χ : DirichletCharacter ℂ 61) :
    ∃ k : ℕ, 0 < k ∧ rad 61 k < ‖app k χ‖ :=
  entry (K := 12) (vs := v61) (ps := p61) (b := 130531399)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v62 : Terms := [(1,612),(2,-766),(3,-5470),(4,-3567),(5,3794),(6,3930),(7,1706),(8,2555),(9,-570),(10,-2496),(11,-3634),(12,-2351),(13,2080),(14,-1187),(15,2952),(16,-3894),(17,4128),(18,571),(19,844),(20,4045),(21,4238),(22,2738),(23,-3554),(24,904),(25,-3710),(26,-1322),(27,5678),(28,3222),(29,-2885),(30,-2142),(32,726),(33,4723),(34,-2938),(35,-3909),(36,2689),(37,3399),(38,-557),(39,5240),(40,-1335),(41,-5455),(42,-2795),(43,-1288),(44,713),(45,-4549),(46,2302),(47,-1165),(48,1607),(49,-3538),(50,2645),(51,2179),(52,4006),(53,-705),(54,-4229),(55,-2184),(56,-3259),(57,-5379),(58,1845),(59,4702),(60,-1782),(61,1983)]
private def p62 : Terms := [(1,6165784190),(2,4316687384),(3,3479009994),(4,2966209344),(5,2605648100),(6,2330707020),(7,2109504892),(8,1924613336),(9,1765589930),(10,1625744014),(11,1500561734),(12,1386871604),(13,1282366542),(14,1185323876),(15,1094423936),(16,1008635354),(17,927137428),(18,849264904),(19,774472488),(20,702304976),(21,632377474),(22,564361808),(23,497973094),(24,432960848),(25,369102798),(26,306198748),(27,244066046),(28,182535180),(29,121447616),(30,60651640)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r62 (χ : DirichletCharacter ℂ 62) :
    ∃ k : ℕ, 0 < k ∧ rad 62 k < ‖app k χ‖ :=
  entry (K := 32) (vs := v62) (ps := p62) (b := 32129826)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v63 : Terms := [(0,-1),(1,784),(2,-653),(3,-868),(4,-22),(5,-275),(6,537),(7,-645),(8,83),(9,-67),(10,351),(11,-73),(12,-64),(13,-41),(14,356),(15,258),(16,142),(17,-147),(18,92),(19,-10),(20,14),(21,370),(22,320),(23,-60),(24,73),(25,2),(26,63),(27,-23),(28,96),(29,-51),(30,-134),(31,36),(32,88),(33,155),(34,43),(35,359),(36,-23),(37,-18),(38,115),(39,-18),(40,-129),(41,-147),(42,-359),(43,135),(44,-105),(45,92),(46,166),(47,-201),(48,-27),(49,-94),(50,-143),(51,61),(52,-35),(53,-164),(54,-67),(55,43),(56,-98),(57,111),(58,-43),(59,-40),(60,-154),(61,59),(62,135)]
private def p63 : Terms := [(1,6255002750),(2,4377245781),(3,3527222986),(4,3007318878),(5,2642112427),(6,2363910725),(7,2140319941),(8,1953630229),(9,1793232343),(10,1652328600),(11,1526333627),(12,1412024993),(13,1307060564),(14,1209690345),(15,1118574914),(16,1032667665),(17,951135826),(18,873305814),(19,798624321),(20,726630897),(21,656937548),(22,589211647),(23,523166693),(24,458551142),(25,395142186),(26,332739939),(27,271162293),(28,210241937),(29,149821953),(30,89753999),(31,29894893)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r63 (χ : DirichletCharacter ℂ 63) :
    ∃ k : ℕ, 0 < k ∧ rad 63 k < ‖app k χ‖ :=
  entry (K := 6) (vs := v63) (ps := p63) (b := 366014439)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

private def v64 : Terms := [(0,-2),(1,872),(2,-932),(3,-338),(4,-143),(5,-150),(6,225),(7,-338),(8,-220),(9,-69),(10,285),(11,-190),(12,5),(13,53),(14,287),(15,25),(17,-42),(18,126),(19,-294),(20,-16),(21,184),(22,162),(23,-37),(24,220),(25,11),(26,-102),(27,85),(28,154),(29,-160),(30,115),(31,157),(32,5),(33,281),(34,56),(35,51),(36,154),(37,-261),(38,184),(39,-64),(40,220),(41,-112),(42,-99),(43,-27),(44,-16),(45,63),(46,-148),(47,13),(49,162),(50,-176),(51,5),(52,5),(53,-32),(54,-29),(55,244),(56,-220),(57,241),(58,249),(59,-51),(60,-144),(61,-162),(62,-328),(63,140)]
private def p64 : Terms := [(1,6355159080),(2,4448368564),(3,3585626690),(4,3058245804),(5,2688021058),(6,2406186014),(7,2179832910),(8,1990972330),(9,1828827014),(10,1686492154),(11,1559311130),(12,1444010742),(13,1338212906),(14,1240141126),(15,1148435554),(16,1062034642),(17,980093484),(18,901929220),(19,826981616),(20,754784836),(21,684945816),(22,617129538),(23,551046736),(24,486444578),(25,423099398),(26,360811346),(27,299399070),(28,238696128),(29,178547724),(30,118807896),(31,59337398)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem r64 (χ : DirichletCharacter ℂ 64) :
    ∃ k : ℕ, 0 < k ∧ rad 64 k < ‖app k χ‖ :=
  entry (K := 6) (vs := v64) (ps := p64) (b := 374858944)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) χ

end Conjectures.Goldbach.OddTableCertificate

open Conjectures.Goldbach.OddTableCertificate

theorem Conjectures.Goldbach.AlpogeOddCenterComplexTable64Pos : (by
  classical
  exact
    let residues : ℕ → Finset ℕ := fun d =>
      (Finset.Ico 1 d).filter (fun a => 2*a < d)
    let delta : ℕ → ℕ → ℕ → ℝ := fun d k a =>
      (Real.sqrt ((k*d+a : ℕ) : ℝ))⁻¹ - (Real.sqrt ((k*d+(d-a) : ℕ) : ℝ))⁻¹
    let correction : ℕ → ℕ → ℕ → ℝ := fun d K a =>
      (2/(d : ℝ)) * (Real.sqrt ((K*d+(d-a) : ℕ) : ℝ) - Real.sqrt ((K*d+a : ℕ) : ℝ))
    let approximation : (d : ℕ) → ℕ → DirichletCharacter ℂ d → ℂ := fun d K χ =>
      ∑ a ∈ residues d, χ (a : ZMod d) *
        (((∑ k ∈ Finset.range K, delta d k a) + correction d K a : ℝ) : ℂ)
    let radius : ℕ → ℕ → ℝ := fun d K =>
      ∑ a ∈ residues d, delta d K a
    ∀ d : ℕ, 0 < d → d ≤ 64 → ∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive → χ (-1 : ZMod d) = -1 → (∃ a : ZMod d, (χ a).im ≠ 0) →
      ∃ K : ℕ, 0 < K ∧ radius d K < ‖approximation d K χ‖) := by
  intro res del correction approximation radius d hd hmax χ _ hodd _
  change ∃ k : ℕ, 0 < k ∧ rad d k < ‖app k χ‖
  interval_cases d
  · have he : (-1 : ZMod 1) = 1 := by decide
    rw [he,map_one] at hodd
    norm_num at hodd
  · have he : (-1 : ZMod 2) = 1 := by decide
    rw [he,map_one] at hodd
    norm_num at hodd
  · exact r3 χ
  · exact r4 χ
  · exact r5 χ
  · exact r6 χ
  · exact r7 χ
  · exact r8 χ
  · exact r9 χ
  · exact r10 χ
  · exact r11 χ
  · exact r12 χ
  · exact r13 χ
  · exact r14 χ
  · exact r15 χ
  · exact r16 χ
  · exact r17 χ
  · exact r18 χ
  · exact r19 χ
  · exact r20 χ
  · exact r21 χ
  · exact r22 χ
  · exact r23 χ
  · exact r24 χ
  · exact r25 χ
  · exact r26 χ
  · exact r27 χ
  · exact r28 χ
  · exact r29 χ
  · exact r30 χ
  · exact r31 χ
  · exact r32 χ
  · exact r33 χ
  · exact r34 χ
  · exact r35 χ
  · exact r36 χ
  · exact r37 χ
  · exact r38 χ
  · exact r39 χ
  · exact r40 χ
  · exact r41 χ
  · exact r42 χ
  · exact r43 χ
  · exact r44 χ
  · exact r45 χ
  · exact r46 χ
  · exact r47 χ
  · exact r48 χ
  · exact r49 χ
  · exact r50 χ
  · exact r51 χ
  · exact r52 χ
  · exact r53 χ
  · exact r54 χ
  · exact r55 χ
  · exact r56 χ
  · exact r57 χ
  · exact r58 χ
  · exact r59 χ
  · exact r60 χ
  · exact r61 χ
  · exact r62 χ
  · exact r63 χ
  · exact r64 χ
