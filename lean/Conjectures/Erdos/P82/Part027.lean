import Conjectures.Erdos.P82.Part026

section SourceDirectReduction
namespace Bounty.Regular82
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem from_direct (hd : Update.Trials) : (Filter.Tendsto (fun n : ℕ => (Erdos82.F n : ℝ) / Real.log n) Filter.atTop Filter.atTop) := by
  obtain ⟨C,hC,hg⟩ := Marton.exists_ggmt (m := 2) le_rfl
  exact limit_of_trials hg hC hd
end Bounty.Regular82
end SourceDirectReduction
section SourceSelectDeplete
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Law
variable {P S : Type} [Fintype P] [Fintype S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem test_of_submeasure (μ ν : Law P) {α : ℝ} (ha : α ≤ 1)
    (h : ∀ x, α * ν.wt x ≤ μ.wt x)
    (f : P → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    |ν.mean f - μ.mean f| ≤ 1 - α := by
  have hle (g : P → ℝ) (hg : ∀ x, g x ∈ Set.Icc 0 1) : ν.mean g - μ.mean g ≤ 1 - α := by
    have h₁ : α * ν.mean g ≤ μ.mean g := by
      rw [mean, mean, mul_sum]
      apply sum_le_sum
      intro x _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h x) (hg x).1
    have h₂ := ν.mean_le (fun x => (hg x).2)
    nlinarith
  have ht := hle (fun x => 1 - f x) (fun x => by
    constructor <;> linarith [(hf x).1,(hf x).2])
  rw [mean_sub, mean_sub, mean_const, mean_const] at ht
  rw [abs_le]
  exact ⟨by linarith, hle f hf⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def spent (ν : S → Law P) (w : S → ℝ) (x : P) : ℝ :=
  ∑ s, w s * (ν s).wt x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spent_total (ν : S → Law P) (w : S → ℝ) : ∑ x, spent ν w x = ∑ s, w s := by
  unfold spent
  rw [sum_comm]
  simp [← mul_sum, total]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spent_nonneg (ν : S → Law P) {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (x : P) :
    0 ≤ spent ν w x := sum_nonneg (fun i _ => mul_nonneg (hw _) ((ν i).nonneg x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def heavy (μ : Law P) (ν : S → Law P) (w : S → ℝ) (κ : ℝ) (x : P) : Prop :=
  κ * μ.wt x ≤ μ.wt x - spent ν w x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem heavy_large (μ : Law P) (ν : S → Law P) {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    {κ : ℝ} (hk : 0 ≤ κ) (hr : ∑ s, w s ≤ 1 - 2 * κ) :
    κ ≤ μ.prob (heavy μ ν w κ) := by
  have hle : ∑ x, (μ.wt x - spent ν w x) ≤
      μ.prob (heavy μ ν w κ) + κ * ∑ x, μ.wt x := by
    rw [prob,mean,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    split
    · rw [mul_one]
      linarith [spent_nonneg ν hw x, mul_nonneg hk (μ.nonneg x)]
    · rename_i h
      rw [mul_zero,zero_add]
      exact (lt_of_not_ge h).le
  rw [sum_sub_distrib,μ.total,spent_total] at hle
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deplete_steps (μ : Law P) (ν : S → Law P) {κ C δ : ℝ} (hk : 0 < κ)
    (hd : 0 < δ) (hcap : δ * C ≤ κ)
    (available : ∀ W : P → Prop, κ ≤ μ.prob W → ∃ s, ∀ x,
      (ν s).wt x ≤ if W x then C * μ.wt x else 0)
    (n : ℕ) (hn : (n : ℝ) * δ ≤ 1 - 2 * κ + δ) :
    ∃ w : S → ℝ, (∀ s, 0 ≤ w s) ∧ ∑ s, w s = (n : ℝ) * δ ∧
      ∀ x, spent ν w x ≤ μ.wt x := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0,fun _ => le_rfl,by simp,fun x => ?_⟩
    simpa [spent] using μ.nonneg x
  | succ n ih =>
    push_cast at hn
    obtain ⟨w,hw,he,hu⟩ := ih (by linarith)
    obtain ⟨s,hs⟩ := available (heavy μ ν w κ)
      (heavy_large μ ν hw hk.le (by linarith))
    refine ⟨fun i => w i + if i = s then δ else 0,?_,?_,?_⟩
    · intro i
      exact add_nonneg (hw i) (by split <;> positivity)
    · rw [sum_add_distrib,he]
      simp
      ring
    · intro x
      have hx := mul_le_mul_of_nonneg_left (hs x) hd.le
      have hcost : δ * (ν s).wt x ≤ μ.wt x - spent ν w x := by
        split at hx
        · rename_i h
          rw [← mul_assoc] at hx
          exact hx.trans ((mul_le_mul_of_nonneg_right hcap (μ.nonneg x)).trans h)
        · linarith [hu x]
      simp only [spent,add_mul,sum_add_distrib,ite_mul,zero_mul,
        sum_ite_eq',mem_univ,↓reduceIte]
      unfold spent at hcost
      linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deplete (μ : Law P) (ν : S → Law P) {κ C : ℝ}
    (hk : 0 < κ) (hsmall : 2 * κ < 1) (hC : 1 ≤ C)
    (available : ∀ W : P → Prop, κ ≤ μ.prob W → ∃ s, ∀ x,
      (ν s).wt x ≤ if W x then C * μ.wt x else 0) :
    ∃ π : Law S, ∀ f : P → ℝ, (∀ x, f x ∈ Set.Icc 0 1) →
      |(π.bind ν).mean f - μ.mean f| ≤ 2 * κ := by
  let δ := κ / C
  have hCp : 0 < C := by linarith
  have hd : 0 < δ := div_pos hk hCp
  have hδ : δ ≤ κ := (div_le_self hk.le hC)
  let n := ⌈(1 - 2 * κ) / δ⌉₊
  have hpos : 0 < (1 - 2 * κ) / δ := div_pos (by linarith) hd
  have hlow : 1 - 2 * κ ≤ (n : ℝ) * δ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hhigh : (n : ℝ) * δ ≤ 1 - 2 * κ + δ := by
    have h := Nat.ceil_lt_add_one hpos.le
    have hx := mul_lt_mul_of_pos_right h hd
    rw [add_mul,div_mul_cancel₀ _ hd.ne'] at hx
    unfold n
    linarith
  let α : ℝ := (n : ℝ) * δ
  have ha : 0 < α := by unfold α; linarith
  have ha' : α ≤ 1 := by unfold α; linarith
  obtain ⟨w,hw,he,hu⟩ := deplete_steps μ ν hk hd
    (show δ * C ≤ κ by rw [show δ = κ / C from rfl,div_mul_cancel₀ _ hCp.ne'])
    available n hhigh
  let π : Law S := ⟨fun s => w s / α,fun s => div_nonneg (hw s) ha.le,by
    rw [← sum_div,he]
    exact div_self ha.ne'⟩
  have hbound (x : P) : α * (π.bind ν).wt x ≤ μ.wt x := by
    apply le_trans _ (hu x)
    simp only [bind,mean,π,mul_sum,spent]
    apply sum_le_sum
    intro s _
    rw [← mul_assoc, mul_div_cancel₀ _ ha.ne']
  refine ⟨π, fun f hf => (test_of_submeasure μ _ ha' hbound f hf).trans ?_⟩
  unfold α
  linarith
end Law
end
end Selection
end Bounty.Regular82
end SourceSelectDeplete
section SourceSelectLength
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Law
variable {S H P : Type} [Fintype S] [Fintype H] [Fintype P]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def frequent (μ : Law S) (len : S → H) (t : ℝ) (x : S) : Prop :=
  t ≤ μ.prob (fun y => len y = len x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem frequent_mass (μ : Law S) (len : S → H) {t : ℝ} (ht : 0 ≤ t) :
    1 - μ.prob (μ.frequent len t) ≤ Fintype.card H * t := by
  let E := fun h x => μ.prob (fun y => len y = h) < t ∧ len x = h
  rw [← prob_not]
  apply le_trans _ (μ.prob_exists_le E (b := t) ?_)
  · apply prob_mono
    exact fun x hx => ⟨len x,lt_of_not_ge hx,rfl⟩
  · intro h
    by_cases hh : μ.prob (fun y => len y = h) < t
    · simpa [E,hh] using hh.le
    · simp only [E,hh,false_and]
      simpa [prob,mean] using ht
omit [Fintype H] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem frequent_given (μ : Law S) (len : S → H) {t : ℝ} (ht : 0 < t)
    (h : 0 < μ.prob (μ.frequent len t)) (a : H)
    (ha : t ≤ μ.prob (fun x => len x = a)) :
    ∃ h' : 0 < (μ.given (μ.frequent len t) h).prob (fun x => len x = a),
      ((μ.given (μ.frequent len t) h).given (fun x => len x = a) h').wt =
        (μ.given (fun x => len x = a) (ht.trans_le ha)).wt := by
  let E := fun x => len x = a
  let F := μ.frequent len t
  have hf : ∀ x, E x → F x := fun x hx => by
    unfold F frequent
    rw [show len x = a from hx]
    exact ha
  have hi : (fun x => F x ∧ E x) = E := by
    ext x
    exact and_iff_right_of_imp (hf x)
  have he : (μ.given F h).prob E = μ.prob E / μ.prob F := by rw [prob_given,hi]
  have hp : 0 < μ.prob E := ht.trans_le ha
  refine ⟨he.symm ▸ div_pos hp h,?_⟩
  funext x
  change (if E x then (μ.given F h).wt x else 0) / (μ.given F h).prob E =
    (if E x then μ.wt x else 0) / μ.prob E
  rw [he]
  by_cases hx : E x
  · simp only [given, hf x hx, hx, ↓reduceIte]
    have hfpos : 0 < μ.prob F := h
    field_simp
  · simp [hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trimmed_test (μ : Law S) (ν : S → Law P) (refLaw : Law P)
    (len : S → H) {t κ : ℝ} (ht : 0 ≤ t)
    (htotal : Fintype.card H * t ≤ κ) (h : 0 < μ.prob (μ.frequent len t))
    (f : P → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1)
    (hclose : |(μ.bind ν).mean f - refLaw.mean f| ≤ 2 * κ) :
    |((μ.given (μ.frequent len t) h).bind ν).mean f - refLaw.mean f| ≤ 3 * κ := by
  have hr := (μ.frequent_mass len ht).trans htotal
  have h' := (μ.mean_given_error _ h (fun s => (ν s).mean f)
    (fun s => ⟨(ν s).mean_nonneg (fun x => (hf x).1),(ν s).mean_le (fun x => (hf x).2)⟩)).trans hr
  rw [mean_bind] at hclose ⊢
  exact (abs_sub_le _ _ _).trans ((add_le_add h' hclose).trans (by linarith))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unbias (μ : Law S) (L : S → ℝ) (hL : ∀ s, 0 < L s) : Law S :=
  let z := μ.mean (fun s => (L s)⁻¹)
  have hz : 0 < z := by
    have hs : ∃ s, 0 < μ.wt s := by
      by_contra! h
      have := sum_nonpos (s := univ) (fun s _ => h s)
      rw [μ.total] at this
      norm_num at this
    obtain ⟨s,hs⟩ := hs
    exact sum_pos' (fun i _ => mul_nonneg (μ.nonneg _) (inv_nonneg.mpr (hL i).le))
      ⟨s,mem_univ s,mul_pos hs (inv_pos.mpr (hL s))⟩
  ⟨fun s => μ.wt s * (L s)⁻¹ / z,
   fun s => div_nonneg (mul_nonneg (μ.nonneg _) (inv_nonneg.mpr (hL s).le)) hz.le,
   by rw [← sum_div]; exact div_self hz.ne'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_unbias (μ : Law S) (L : S → ℝ) (hL : ∀ s, 0 < L s) (f : S → ℝ) :
    (μ.unbias L hL).mean (fun s => L s * f s) =
      (μ.unbias L hL).mean L * μ.mean f := by
  let z := μ.mean (fun s => (L s)⁻¹)
  have hcancel (g : S → ℝ) :
      (μ.unbias L hL).mean (fun s => L s * g s) = μ.mean g / z := by
    rw [mean,mean,sum_div]
    apply sum_congr rfl
    intro i _
    change μ.wt i * (L i)⁻¹ / z * (L i * g i) = _
    rw [div_mul_eq_mul_div,← mul_assoc, mul_assoc (μ.wt i),
      inv_mul_cancel₀ (hL i).ne', mul_one]
  have hu := hcancel (fun _ => 1)
  simp only [mul_one,mean_const] at hu
  rw [hcancel,hu]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unbias_test (μ : Law S) (L : S → ℝ) (hL : ∀ s, 0 < L s) (f : S → ℝ)
    {p ε R : ℝ} (hR : 0 ≤ R) (h : |μ.mean f - p| ≤ ε) :
    |(μ.unbias L hL).mean (fun s => R * (L s * f s)) -
      R * (μ.unbias L hL).mean L * p| ≤ R * (μ.unbias L hL).mean L * ε := by
  have hn := mul_nonneg hR ((μ.unbias L hL).mean_nonneg fun i => (hL i).le)
  rw [mul_mean,mean_unbias,← mul_assoc,← mul_sub,abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left h hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem independent_test (μ : Law S) (ν : Law P) (L : S → ℝ) (hL : ∀ s, 0 ≤ L s)
    (f : P → ℝ) {p ε : ℝ} (h : |ν.mean f - p| ≤ ε) :
    |μ.mean (fun s => ν.mean (fun x => L s * f x)) - μ.mean L * p| ≤ μ.mean L * ε := by
  simp only [mul_mean,mean_mul]
  rw [← mul_sub,abs_mul,abs_of_nonneg (μ.mean_nonneg hL)]
  exact mul_le_mul_of_nonneg_left h (μ.mean_nonneg hL)
end Law
end
end Selection
end Bounty.Regular82
end SourceSelectLength
section SourceSelectResample
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Law
variable {X I : Type} [Fintype X] [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem given_density (μ : Law X) (G : X → Prop) (h : 0 < μ.prob G)
    (x : X) : (μ.given G h).wt x ≤ μ.wt x / μ.prob G := by
  apply div_le_div_of_nonneg_right _ h.le
  split
  · exact le_rfl
  · exact μ.nonneg x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem given_bound (μ : Law X) (G : X → Prop) (h : 0 < μ.prob G) (E : X → Prop) :
    (μ.given G h).prob E ≤ μ.prob E / μ.prob G := by
  rw [prob_given]
  exact div_le_div_of_nonneg_right (μ.prob_mono fun _ h' => h'.2) h.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem resampling_bound (μ : Law X) (G : X → Prop) (h : 0 < μ.prob G)
    (cell : I → X → X → Prop) (pick : X → I) (base : X → Law X)
    (disjoint : ∀ i x y, cell i x y → cell i x = cell i y)
    (self : ∀ x, G x → cell (pick x) x x)
    (sample : ∀ x, G x → ∃ h' : 0 < μ.prob (cell (pick x) x),
      base x = μ.given (cell (pick x) x) h')
    (y : X) :
    ((μ.given G h).bind base).wt y ≤ Fintype.card I * (μ.wt y / μ.prob G) := by
  let F := fun i => cell i y
  let v := fun i x => if F i x then μ.wt y / μ.prob (F i) else 0
  let ν := μ.given G h
  have hv (i : I) (x : X) : 0 ≤ v i x := by
    unfold v
    split
    · exact div_nonneg (μ.nonneg y) (μ.prob_nonneg _)
    · exact le_rfl
  have hmean (i : I) : ν.mean (v i) ≤ μ.wt y / μ.prob G := by
    have h' : ν.mean (v i) = ν.prob (F i) * (μ.wt y / μ.prob (F i)) := by
      rw [prob, ← mean_mul]
      simp [v,ite_mul]
    rw [h']
    apply (mul_le_mul_of_nonneg_right (given_bound μ G h (F i))
      (div_nonneg (μ.nonneg _) (μ.prob_nonneg _))).trans
    rcases (μ.prob_nonneg (F i)).eq_or_lt with he|he
    · rw [← he,zero_div,zero_mul]
      exact div_nonneg (μ.nonneg y) h.le
    · exact le_of_eq (by field_simp)
  have h₀ (x : X) (hx : G x) : (base x).wt y ≤ ∑ i, v i x := by
    obtain ⟨h',hs⟩ := sample x hx
    by_cases hy : cell (pick x) x y
    · apply le_trans _ (single_le_sum (f := fun i => v i x)
        (fun i _ => hv i x) (mem_univ (pick x)))
      rw [hs]
      have he : F (pick x) = cell (pick x) x := (disjoint _ _ _ hy).symm
      simp [given, v, he, self x hx, hy]
    · rw [hs]
      simp only [given,hy,↓reduceIte,zero_div]
      exact sum_nonneg (fun i _ => hv i x)
  have hs : ν.mean (fun x => (base x).wt y) ≤ ν.mean (fun x => ∑ i, v i x) := by
    apply sum_le_sum
    intro x _
    by_cases hx : G x
    · exact mul_le_mul_of_nonneg_left (h₀ x hx) (ν.nonneg x)
    · simp [ν, given,hx]
  apply hs.trans
  rw [mean_sum ν univ v]
  simpa using sum_le_sum (s := univ) (fun i _ => hmean i)
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem resampling_restricted (μ : Law X) (G : X → Prop) (h : 0 < μ.prob G)
    (cell : I → X → X → Prop) (pick : X → I) (base : X → Law X)
    (disjoint : ∀ i x y, cell i x y → cell i x = cell i y)
    (self : ∀ x, G x → cell (pick x) x x)
    (sample : ∀ x, G x → ∃ h' : 0 < μ.prob (cell (pick x) x),
      base x = μ.given (cell (pick x) x) h')
    (L : Finset I) (hl : ∀ x, G x → pick x ∈ L)
    (y : X) :
    ((μ.given G h).bind base).wt y ≤ L.card * (μ.wt y / μ.prob G) := by
  obtain ⟨z,_,hz⟩ := μ.prob_pos h
  let pick' := fun x => if hx : G x then (⟨pick x,hl x hx⟩ : L) else ⟨pick z,hl z hz⟩
  have h' : ∀ x, G x → (pick' x).val = pick x := fun x hx => by simp [pick',hx]
  have hr := resampling_bound μ G h (fun i : L => cell i.val) pick' base
    (fun i => disjoint i.val) (fun x hx => by rw [h' x hx]; exact self x hx)
    (fun x hx => by rw [h' x hx]; exact sample x hx) y
  simpa using hr
end Law
end
end Selection
end Bounty.Regular82
end SourceSelectResample
section SourceSelectGroup
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Law
variable {I X T Q : Type} [Fintype I] [Fintype X] [Fintype T]
section Packets
variable {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_prod_independent (π : ∀ i, Law (A i)) (f : ∀ i, A i → ℝ) :
    (product π).mean (fun s => ∏ i, f i (s i)) = ∏ i, (π i).mean (f i) := by
  simp only [product, mean, ← prod_mul_distrib]
  rw [Fintype.prod_sum (fun i w => (π i).wt w * f i w)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem density_product (π : ∀ i, Law (A i)) (base : ∀ i, A i → Law (B i))
    (ν : ∀ i, Law (B i)) (C : I → ℝ)
    (hd : ∀ i t, ((π i).bind (base i)).wt t ≤ C i * (ν i).wt t)
    (t : ∀ i, B i) :
    ((product π).bind (fun s => product (fun i => base i (s i)))).wt t ≤
      (∏ i, C i) * (product ν).wt t := by
  change (product π).mean (fun s => ∏ i, (base i (s i)).wt (t i)) ≤
    (∏ i, C i) * ∏ i, (ν i).wt (t i)
  rw [mean_prod_independent π (fun i w => (base i w).wt (t i)), ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => ((π i).bind (base i)).nonneg _) (fun i _ => hd i _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cross (tags : ∀ i, A i → Finset Q) (i j : I) (s : ∀ i, A i) :=
  i ≠ j ∧ ∃ q ∈ tags i (s i), q ∈ tags j (s j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repetition_bound (π : ∀ i, Law (A i)) (tags : ∀ i, A i → Finset Q)
    (bad : ∀ i, A i → Prop) {a b L : ℝ} (hb : 0 ≤ b) (hL : 0 ≤ L)
    (within : ∀ i, (π i).prob (bad i) ≤ a)
    (single : ∀ i q, (π i).prob (fun x => q ∈ tags i x) ≤ b)
    (size : ∀ i x, ((tags i x).card : ℝ) ≤ L) :
    (product π).prob (fun s => (∃ i, bad i (s i)) ∨ (∃ i j, cross tags i j s)) ≤
      Fintype.card I * a + Fintype.card I * (Fintype.card I * (L * b)) := by
  apply (prob_or _ _ _).trans
  apply add_le_add
  · apply prob_exists_le
    intro i
    rw [prob,marginal π i (fun x => if bad i x then 1 else 0)]
    exact within i
  · apply prob_exists_le
    intro i
    apply prob_exists_le
    intro j
    apply fresh_coordinate_bound π j
    intro s
    by_cases hij : i = j
    · simp [cross,hij,prob,mean,mul_nonneg hL hb]
    · let S := tags i (s i)
      let E := fun q : S => fun x => q.val ∈ tags j x
      apply le_trans _ ((prob_exists_le (π j) E (fun q => single j q.val)).trans ?_)
      · apply prob_mono
        intro x hx
        simp only [cross,hij,ne_eq,not_false_eq_true,true_and,Function.update_self,
          Function.update_of_ne hij] at hx
        obtain ⟨q,hq,hq'⟩ := hx
        exact ⟨⟨q,hq⟩,hq'⟩
      · rw [Fintype.card_coe]
        exact mul_le_mul_of_nonneg_right (size i (s i)) hb
end Packets
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bind_density_condition (π : Law X) (base : X → Law T) (refLaw : Law T)
    (G : X → Prop) (h : 0 < π.prob G) {C : ℝ}
    (hd : ∀ t, (π.bind base).wt t ≤ C * refLaw.wt t)
    (t : T) :
    ((π.given G h).bind base).wt t ≤ C / π.prob G * refLaw.wt t := by
  rw [div_mul_eq_mul_div]
  apply le_trans _ (div_le_div_of_nonneg_right (hd t) h.le)
  change (π.given G h).mean (fun x => (base x).wt t) ≤
    π.mean (fun x => (base x).wt t) / π.prob G
  rw [mean, mean, sum_div]
  apply sum_le_sum
  intro x _
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (given_density _ _ h _) ((base x).nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_condition_window (π : Law X) (G : X → Prop) (h : 0 < π.prob G)
    {H : ℝ} (hH : 0 < H) (score : X → ℝ)
    (hs : ∀ x, score x ∈ Set.Icc 0 H) :
    |(π.given G h).mean score - π.mean score| ≤ (1 - π.prob G) * H := by
  have hx (x : X) : score x * H⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← div_eq_mul_inv]
    exact ⟨div_nonneg (hs x).1 hH.le, (div_le_one hH).mpr (hs x).2⟩
  have h' := π.mean_given_error _ h _ hx
  rw [mean_mul, mean_mul, ← sub_mul, abs_mul, abs_of_pos (inv_pos.mpr hH),
    ← div_eq_mul_inv, div_le_iff₀ hH] at h'
  exact h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem specification_bounds {Y : Type} (π : Law X) (base : X → Law T)
    (refLaw : Law T) (G : X → Prop) (score : Y → T → ℝ)
    {ε H p C : ℝ} (he : 0 ≤ ε) (hH : 0 < H) (hc : 0 ≤ C)
    (good : (1 : ℝ) / 2 ≤ π.prob G)
    (rare : 1 - π.prob G ≤ ε / 4)
    (hd : ∀ t, (π.bind base).wt t ≤ C * refLaw.wt t)
    (range : ∀ y t, score y t ∈ Set.Icc 0 H)
    (close : ∀ y, |(π.bind base).mean (score y) - p * H| ≤ ε / 2 * H) :
    ∃ h : 0 < π.prob G,
      (∀ t, ((π.given G h).bind base).wt t ≤ 2 * C * refLaw.wt t) ∧
      (∀ y, |((π.given G h).bind base).mean (score y) - p * H| ≤ ε * H) := by
  have hg : 0 < π.prob G := by linarith
  refine ⟨hg,fun t => ?_,fun y => ?_⟩
  · apply (bind_density_condition _ _ _ _ hg hd t).trans
    apply mul_le_mul_of_nonneg_right _ (refLaw.nonneg _)
    rw [div_le_iff₀ hg]
    nlinarith
  · have hdif := π.mean_condition_window _ hg hH (fun x => (base x).mean (score y))
      (fun x => ⟨(base x).mean_nonneg (fun t => (range y t).1),
        (base x).mean_le (fun t => (range y t).2)⟩)
    have hinit := close y
    rw [mean_bind] at hinit ⊢
    apply (abs_sub_le _ _ _).trans
    apply (add_le_add hdif hinit).trans
    nlinarith
end Law
end
end Selection
end Bounty.Regular82
end SourceSelectGroup
section SourceSelectPrune
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def budget (δ D a : ℝ) := 2 * Real.log ((δ + a) / δ) / D
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget_nonneg {δ D a : ℝ} (hd : 0 < δ) (hD : 0 < D) (ha : 0 ≤ a) :
    0 ≤ budget δ D a := by
  have h := Real.log_nonneg (show 1 ≤ (δ + a) / δ by rw [le_div_iff₀ hd]; linarith)
  unfold budget
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget_mono {δ D a b : ℝ} (hd : 0 < δ) (hD : 0 < D)
    (ha : 0 ≤ a) (hab : a ≤ b) : budget δ D a ≤ budget δ D b := by
  apply div_le_div_of_nonneg_right _ hD.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_right (by linarith) hd.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget_step {δ D a b m : ℝ} (hd : 0 < δ) (hD : 0 < D)
    (hm : 0 ≤ m) (hb : 0 ≤ b) (ha : δ ≤ a) (hdrop : D * m * a ≤ a - b) :
    budget δ D b + m ≤ budget δ D a := by
  have hx : 0 < δ + a := by linarith
  have hy : 0 < δ + b := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hlog
  have h : m * D / 2 ≤ 1 - (δ + b) / (δ + a) := by
    rw [le_sub_comm, div_le_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_left ha (mul_nonneg hD.le hm)]
  unfold budget
  rw [Real.log_div hy.ne' hd.ne', Real.log_div hx.ne' hd.ne', div_add',
    div_le_div_iff_of_pos_right hD] <;> linarith
variable {X K R : Type} [Fintype X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Pruned (μ : Law X) (A : X → Prop) (V : K → X → Prop)
    (δ D : ℝ) (closed : (X → Prop) → Prop) where
  B : X → Prop
  subset : ∀ x, B x → A x
  property : closed B
  controlled : δ ≤ μ.prob B → ∀ k,
    μ.prob (fun x => B x ∧ V k x) ≤ D * μ.prob (V k) * μ.prob B
  cost : ∀ E : X → Prop, ∀ q : ℝ, 0 ≤ q →
    (∀ k, μ.prob (fun x => E x ∧ V k x) ≤ μ.prob (V k) * q) →
    μ.prob (fun x => E x ∧ A x) ≤ μ.prob (fun x => E x ∧ B x) +
      budget δ D (μ.prob A) * q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_pruned (μ : Law X) (V : K → X → Prop)
    {δ D : ℝ} (hd : 0 < δ) (hD : 0 < D) (closed : (X → Prop) → Prop)
    (hdel : ∀ C, closed C → ∀ k, closed (fun x => C x ∧ ¬V k x))
    (A : X → Prop) (hA : closed A) :
    Nonempty (Pruned μ A V δ D closed) := by
  suffices ∀ n : ℕ, ∀ C : X → Prop, closed C → (univ.filter C).card ≤ n →
      Nonempty (Pruned μ C V δ D closed) from this _ A hA le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C hc hn
    by_cases done : δ ≤ μ.prob C → ∀ k,
        μ.prob (fun x => C x ∧ V k x) ≤ D * μ.prob (V k) * μ.prob C
    · refine ⟨C,fun _ h => h,hc,done,?_⟩
      intro E q hq _
      exact le_add_of_nonneg_right (mul_nonneg (budget_nonneg hd hD (μ.prob_nonneg C)) hq)
    push Not at done
    obtain ⟨hlarge,k,hk⟩ := done
    let C' := fun x => C x ∧ ¬V k x
    have hex : 0 < μ.prob (fun x => C x ∧ V k x) :=
      lt_of_le_of_lt (mul_nonneg (mul_nonneg hD.le (μ.prob_nonneg _))
        (μ.prob_nonneg _)) hk
    obtain ⟨x,_,hx,hv⟩ := μ.prob_pos hex
    have hlt : (univ.filter C').card < n := by
      apply lt_of_lt_of_le _ hn
      apply card_lt_card
      refine ⟨fun y hy => mem_filter.mpr ⟨mem_univ y,(mem_filter.mp hy).2.1⟩, ?_⟩
      intro hs
      exact (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ x,hx⟩))).2.2 hv
    obtain ⟨R⟩ := ih _ hlt C' (hdel C hc k) (by
      apply Nat.le_of_eq
      apply congrArg Finset.card
      ext y
      simp)
    refine ⟨R.B, fun y hy => (R.subset y hy).1, R.property, R.controlled, ?_⟩
    intro E q hq hE
    have hstep : budget δ D (μ.prob C') + μ.prob (V k) ≤ budget δ D (μ.prob C) := by
      apply budget_step hd hD (μ.prob_nonneg _) (μ.prob_nonneg _) hlarge
      unfold C'
      rw [Law.prob_inter_not]
      linarith
    have hpart : μ.prob (fun x => E x ∧ C x) ≤
        μ.prob (fun x => E x ∧ C' x) + μ.prob (fun x => E x ∧ V k x) := by
      apply le_trans _ (μ.prob_or _ _)
      apply μ.prob_mono
      rintro y ⟨he,hc'⟩
      by_cases h : V k y
      · exact Or.inr ⟨he,h⟩
      · exact Or.inl ⟨he,hc',h⟩
    have := mul_le_mul_of_nonneg_right hstep hq
    linarith [R.cost E q hq hE, hE k]
end
end Selection
end Bounty.Regular82
end SourceSelectPrune
section SourceSelectDelete
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Cut (I P : Type) (S : Finset I) (p : ℕ) where
  pos : Finset I
  subset : pos ⊆ S
  short : pos.card ≤ p
  labels : I → P
variable {I P R : Type} {p d : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Cut.event {S : Finset I} (c : Cut I P S p) (x : I → P) : Prop :=
  ∀ i ∈ c.pos, x i = c.labels i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Local (S : Finset I) (E : (I → P) → Prop) :=
  ∀ x y : I → P, (∀ i ∈ S, x i = y i) → (E x ↔ E y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Record (I P R : Type) where
  read : Finset I → (I → P) → R
  local_read : ∀ S x y, (∀ i ∈ S, x i = y i) → read S x = read S y
  erase : Finset I → Finset I → R → (I → P) → R
  erase_read : ∀ S D, D ⊆ S → ∀ x y, (∀ i ∈ D, x i = y i) →
    read (S \ D) x = erase S D (read S x) y
namespace Record
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cell (r : Record I P R) (W : Set P) (S : Finset I) (a : R) (x : I → P) :=
  r.read S x = a ∧ (∀ i ∈ S, x i ∈ W) ∧ Set.InjOn x (S : Set I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_local (r : Record I P R) (W : Set P) (S : Finset I) (a : R) :
    Local S (r.cell W S a) := by
  intro x y h
  unfold cell
  rw [r.local_read S x y h]
  constructor
  · rintro ⟨ha,hw,hi⟩
    refine ⟨ha,fun i hit => (h i hit) ▸ hw i hit,?_⟩
    intro i hi' j hj hij
    exact hi hi' hj (by rw [h i hi', h j hj,hij])
  · rintro ⟨ha,hw,hi⟩
    refine ⟨ha,fun i hit => (h i hit).symm ▸ hw i hit,?_⟩
    intro i hi' j hj hij
    exact hi hi' hj (by rw [← h i hi', ← h j hj,hij])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_cut (r : Record I P R) (W : Set P) {S : Finset I} {a : R}
    (c : Cut I P S p) {x : I → P} (h : r.cell W S a x) (he : c.event x) :
    r.cell W (S \ c.pos) (r.erase S c.pos a c.labels) x := by
  refine ⟨?_, fun i hi => h.2.1 _ (mem_sdiff.mp hi).1,?_⟩
  · rw [r.erase_read S c.pos c.subset x c.labels he,h.1]
  · intro i hi j hj
    exact h.2.2 (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1
variable [Fintype I] [Fintype P]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def families (r : Record I P R) (μ : Law (I → P)) (W : Set P) (p : ℕ)
    {δ D : ℝ} (hd : 0 < δ) (hD : 0 < D) (S : Finset I) (a : R) :
    Pruned μ (r.cell W S a) (fun c : Cut I P S p => c.event) δ D (Local S) :=
  Classical.choice <| exists_pruned μ _ hd hD (Local S) (by
    intro C hc c x y h
    have h' : c.event x ↔ c.event y := by
      unfold Cut.event
      exact forall_congr' fun i => forall_congr' fun hi => by rw [h i (c.subset hi)]
    exact and_congr (hc _ _ h) (not_congr h')) _ (r.cell_local W S a)
variable (r : Record I P R) (ν : I → Law P) (W : Set P) (p d : ℕ)
    {δ D : ℝ} (hd : 0 < δ) (hD : 0 < D)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def miss (S : Finset I) (x : I → P) : Prop :=
  ∀ U ⊆ S, d ≤ U.card → ∀ a,
    ¬(r.families (Law.product ν) W p hd hD U a).B x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def stuck (S : Finset I) (a : R) (x : I → P) : Prop :=
  r.miss ν W p d hd hD S x ∧ r.cell W S a x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stuck_local (S : Finset I) (a : R) : Local S (r.stuck ν W p d hd hD S a) := by
  intro x y h
  apply and_congr _ (r.cell_local W S a x y h)
  unfold miss
  apply forall_congr'
  intro U
  apply forall_congr'
  intro hu
  apply forall_congr'
  intro _
  apply forall_congr'
  intro b
  exact not_congr ((r.families (Law.product ν) W p hd hD U b).property
    x y fun i hi => h _ (hu hi))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stuck_cut {S : Finset I} {a : R} (c : Cut I P S p) {x : I → P}
    (h : r.stuck ν W p d hd hD S a x) (he : c.event x) :
    r.stuck ν W p d hd hD (S \ c.pos) (r.erase S c.pos a c.labels) x := by
  refine ⟨?_,r.cell_cut W c h.2 he⟩
  exact fun U hu => h.1 U (hu.trans sdiff_subset)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stuck_bound (n : ℕ) (S : Finset I) (a : R)
    (hlen : n ≠ 0 → d + n * p ≤ S.card + p) :
    (Law.product ν).prob (r.stuck ν W p d hd hD S a) ≤ budget δ D 1 ^ n := by
  induction n generalizing S a with
  | zero => simpa using (Law.product ν).prob_le_one (r.stuck ν W p d hd hD S a)
  | succ n ih =>
    have hn := hlen (Nat.succ_ne_zero n)
    rw [Nat.succ_mul] at hn
    have hs : d ≤ S.card := by omega
    let μ := Law.product ν
    let Z := r.stuck ν W p d hd hD S a
    let F := r.families μ W p hd hD S a
    have hq := pow_nonneg (budget_nonneg hd hD (show (0 : ℝ) ≤ 1 by norm_num)) n
    have htest (c : Cut I P S p) :
        μ.prob (fun x => Z x ∧ c.event x) ≤ μ.prob c.event * budget δ D 1 ^ n := by
      let T := S \ c.pos
      let b := r.erase S c.pos a c.labels
      let E := r.stuck ν W p d hd hD T b
      have hlen' : n ≠ 0 → d + n * p ≤ T.card + p := by
        intro _
        unfold T
        rw [card_sdiff_of_subset c.subset]
        have := c.short
        omega
      have hbound := ih T b hlen'
      have hind : μ.prob (fun x => c.event x ∧ E x) = μ.prob c.event * μ.prob E := by
        apply Law.cylinder_probability ν c.pos
        · intro x y
          unfold Cut.event
          apply forall_congr'
          intro i
          apply forall_congr'
          intro hi
          simp [Law.graft, hi]
        · intro x y
          apply r.stuck_local ν W p d hd hD T b
          intro i hi
          simp [Law.graft,(mem_sdiff.mp hi).2]
      apply le_trans _ ((le_of_eq hind).trans
        (mul_le_mul_of_nonneg_left hbound (μ.prob_nonneg _)))
      exact μ.prob_mono (fun _ h => ⟨h.2,r.stuck_cut ν W p d hd hD c h.1 h.2⟩)
    have hz : μ.prob (fun x => Z x ∧ F.B x) = 0 := by
      have hempty : (fun x => Z x ∧ F.B x) = (fun _ => False) := by
        ext x
        exact iff_false_intro (fun h => h.1.1 S (Subset.refl _) hs a h.2)
      rw [hempty]
      simp [Law.mean,Law.prob]
    have hm := budget_mono hd hD (μ.prob_nonneg (r.cell W S a)) (μ.prob_le_one _)
    rw [pow_succ']
    calc
      _ ≤ μ.prob (fun x => Z x ∧ r.cell W S a x) := μ.prob_mono (fun _ h => ⟨h,h.2⟩)
      _ ≤ _ := (F.cost Z _ hq htest).trans (by
        rw [hz, zero_add]
        exact mul_le_mul_of_nonneg_right hm hq)
end Record
end
end Selection
end Bounty.Regular82
end SourceSelectDelete
section SourceSelectSurvive
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Law
variable {I P Q : Type} [Fintype I] [Fintype P]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_eq (μ : Law P) (a : P) : μ.prob (fun x => x = a) = μ.wt a := by
  simp [prob, mean, mul_ite]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_event (ν : I → Law P) (W : I → P → Prop) :
    (product ν).prob (fun x => ∀ i, W i (x i)) = ∏ i, (ν i).prob (W i) := by
  unfold prob mean
  rw [Fintype.prod_sum (fun i a => (ν i).wt a * if W i a then 1 else 0)]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib]
  change (∏ i, (ν i).wt (x i)) * _ = _
  by_cases h : ∀ i, W i (x i)
  · simp [h]
  · simp only [h,↓reduceIte]
    push Not at h
    obtain ⟨i,hi⟩ := h
    rw [show (∏ j, if W j (x j) then (1:ℝ) else 0) = 0 from
      prod_eq_zero (mem_univ i) (by simp [hi])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tag_collision (ν : I → Law P) (tag : P → Q)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i a, (ν i).prob (fun x => tag x = a) ≤ b) :
    (product ν).prob (fun x => ¬Function.Injective (fun i => tag (x i))) ≤
      Fintype.card I * (Fintype.card I * b) := by
  let E := fun (i j : I) (x : I → P) => i ≠ j ∧ tag (x i) = tag (x j)
  apply le_trans _ ((product ν).prob_exists_le (fun i x => ∃ j, E i j x)
    (b := Fintype.card I * b) ?_)
  · apply prob_mono
    intro x hx
    by_contra hn
    exact hx fun {i j} he => by_contra (fun hij => hn ⟨i,j,hij,he⟩)
  · intro i
    apply prob_exists_le
    intro j
    apply fresh_coordinate_bound ν i
    intro x
    by_cases hij : i = j
    · simp [E,hij,prob,mean,hb]
    · simpa [E,hij, Ne.symm hij] using h i (tag (x j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tag_hit (ν : I → Law P) (tag : P → Q) (a : Q) {b : ℝ}
    (h : ∀ i, (ν i).prob (fun x => tag x = a) ≤ b) :
    (product ν).prob (fun x => ∃ i, tag (x i) = a) ≤ Fintype.card I * b := by
  apply prob_exists_le
  intro i
  rw [prob, marginal ν i (fun x => if tag x = a then 1 else 0)]
  exact h i
end Law
namespace Record
variable {I P R : Type} [Fintype I] [Fintype P]
    (r : Record I P R) (ν : I → Law P) (W : Set P) (p d : ℕ)
    {δ D : ℝ} (hd : 0 < δ) (hD : 0 < D)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def kept (S : Finset I) (a : R) : (I → P) → Prop :=
  (r.families (Law.product ν) W p hd hD S a).B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def success (x : I → P) :=
  ∃ S : Finset I, d ≤ S.card ∧
    δ ≤ (Law.product ν).prob (r.kept ν W p hd hD S (r.read S x)) ∧
    r.kept ν W p hd hD S (r.read S x) x ∧ ∀ i, x i ∈ W
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem success_in {x : I → P} (h : r.success ν W p d hd hD x) : ∀ i, x i ∈ W :=
  (Classical.choose_spec h).2.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def small (S : Finset I) (a : R) (x : I → P) :=
  (Law.product ν).prob (r.kept ν W p hd hD S a) < δ ∧ r.kept ν W p hd hD S a x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem success_or_small_or_stuck (x : I → P) (hw : ∀ i, x i ∈ W)
    (hi : Function.Injective x) :
    r.success ν W p d hd hD x ∨ (∃ S a, r.small ν W p hd hD S a x) ∨
    (∃ a, r.stuck ν W p d hd hD univ a x) := by
  by_cases h : r.miss ν W p d hd hD univ x
  · exact Or.inr (Or.inr ⟨_,h,rfl,fun i _ => hw i,hi.injOn⟩)
  unfold miss at h
  push Not at h
  obtain ⟨S,_,hlen,a,ha⟩ := h
  by_cases h' : (Law.product ν).prob (r.kept ν W p hd hD S a) < δ
  · exact Or.inr (Or.inl ⟨S,a,h',ha⟩)
  · refine Or.inl ⟨S,hlen,?_⟩
    rw [((r.families (Law.product ν) W p hd hD S a).subset x ha).1]
    exact ⟨le_of_not_gt h', ha,hw⟩
variable [Fintype R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem survivor_bound (n : ℕ) (hlen : n ≠ 0 → d + n * p ≤ Fintype.card I + p)
    {b : ℝ} (hb : 0 ≤ b) (hcap : ∀ i x, (ν i).wt x ≤ b) :
    (∏ i, (ν i).prob (· ∈ W)) ≤
      (Law.product ν).prob (r.success ν W p d hd hD) +
      Fintype.card R * budget δ D 1 ^ n +
      Fintype.card (Finset I) * (Fintype.card R * δ) +
      Fintype.card I * (Fintype.card I * b) := by
  let μ := Law.product ν
  let A := fun x => ∃ a, r.stuck ν W p d hd hD univ a x
  let B := fun x => ∃ S a, r.small ν W p hd hD S a x
  let C := r.success ν W p d hd hD
  let Z := fun x : I → P => ¬ Function.Injective x
  have hA : μ.prob A ≤ Fintype.card R * budget δ D 1 ^ n := by
    apply Law.prob_exists_le
    intro a
    apply r.stuck_bound ν W p d hd hD
    simpa using hlen
  have hB : μ.prob B ≤ Fintype.card (Finset I) * (Fintype.card R * δ) := by
    apply Law.prob_exists_le
    intro S
    apply Law.prob_exists_le
    intro a
    unfold small
    by_cases h : (Law.product ν).prob (r.kept ν W p hd hD S a) < δ
    · simpa [h,μ] using h.le
    · simp only [h, false_and]
      simpa [Law.prob,Law.mean] using hd.le
  have hZ : μ.prob Z ≤ Fintype.card I * (Fintype.card I * b) :=
    Law.tag_collision ν id hb (fun i a => by simpa [Law.prob_eq] using hcap i a)
  rw [← Law.product_event ν (fun _ => (· ∈ W))]
  have hu : μ.prob (fun x => ∀ i, x i ∈ W) ≤ μ.prob (fun x => C x ∨ B x ∨ A x ∨ Z x) := by
    apply Law.prob_mono
    intro x hx
    by_cases h : Function.Injective x
    · rcases r.success_or_small_or_stuck ν W p d hd hD x hx h with g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr (Or.inl g))
    · exact Or.inr (Or.inr (Or.inr h))
  have h₁ := μ.prob_or A Z
  have h₂ := μ.prob_or B (fun x => A x ∨ Z x)
  have h₃ := μ.prob_or C (fun x => B x ∨ A x ∨ Z x)
  change μ.prob (fun x => ∀ i, x i ∈ W) ≤ μ.prob C + _ + _ + _
  linarith
end Record
end
end Selection
end Bounty.Regular82
end SourceSelectSurvive
section SourceSelectCoordinate
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Law
variable {P I X Y : Type} [Fintype P] [Fintype I] [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def map (μ : Law X) (f : X → Y) : Law Y where
  wt y := μ.prob (fun x => f x = y)
  nonneg _ := μ.prob_nonneg _
  total := by
    simp only [prob,mean]
    rw [sum_comm]
    simp [ μ.total]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_map (μ : Law X) (f : X → Y) (g : Y → ℝ) :
    (μ.map f).mean g = μ.mean (fun x => g (f x)) := by
  simp only [map,prob,mean,sum_mul,mul_assoc]
  rw [sum_comm]
  simp [ite_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_map (μ : Law X) (f : X → Y) (E : Y → Prop) :
    (μ.map f).prob E = μ.prob (fun x => E (f x)) := mean_map _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_density (μ ν : Law X) {C : ℝ} (h : ∀ x, μ.wt x ≤ C * ν.wt x) (E : X → Prop) :
    μ.prob E ≤ C * ν.prob E := by
  unfold prob mean
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (by by_cases he : E x <;> simp [he])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_le_on (μ : Law X) (f : X → ℝ) {C : ℝ}
    (h : ∀ x, 0 < μ.wt x → f x ≤ C) :
    μ.mean f ≤ C := by
  apply le_trans _ (μ.mean_const C).le
  apply sum_le_sum
  intro x _
  rcases (μ.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  · exact mul_le_mul_of_nonneg_left (h x hx) hx.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_mono_on (μ : Law X) {f g : X → ℝ}
    (h : ∀ x, 0 < μ.wt x → f x ≤ g x) :
    μ.mean f ≤ μ.mean g := by
  apply sum_le_sum
  intro x _
  rcases (μ.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  · exact mul_le_mul_of_nonneg_left (h x hx) hx.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coordinate (μ : Law P) (S : Finset I) (base : Law (I → P)) : Law P :=
  if h : S.Nonempty then
    letI : Nonempty S := h.to_subtype
    (uniform S).bind (fun i => base.map fun y => y i)
  else μ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coordinate_le (μ : Law P) {S : Finset I} (h : S.Nonempty)
    (base : Law (I → P)) (a : P) :
    (coordinate μ S base).wt a ≤ base.prob (fun y => ∃ i, y i = a) := by
  let _ : Nonempty S := h.to_subtype
  rw [coordinate,dite_eq_left h]
  apply mean_le
  intro i
  exact base.prob_mono (fun _ he => ⟨i.val,he⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coordinate_zero (μ : Law P) {S : Finset I} (h : S.Nonempty)
    (base : Law (I → P)) (a : P) (hmiss : ∀ y, 0 < base.wt y → ∀ i ∈ S, y i ≠ a) :
    (coordinate μ S base).wt a ≤ 0 := by
  let _ : Nonempty S := h.to_subtype
  rw [coordinate,dite_eq_left h]
  apply mean_le
  intro i
  apply le_of_not_gt
  intro hx
  obtain ⟨y,hy,he⟩ := base.prob_pos (E := fun y => y i = a) hx
  exact hmiss y hy i i.property he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coordinate_cap (μ : Law P) (π : Law X) (pick : X → Finset I)
    (base : X → Law (I → P)) (W : Set P) {C : ℝ} (hc : 0 ≤ C)
    (hne : ∀ x, 0 < π.wt x → (pick x).Nonempty)
    (support : ∀ x, 0 < π.wt x → ∀ y, 0 < (base x).wt y → ∀ i ∈ pick x, y i ∈ W)
    (density : ∀ y, (π.bind base).wt y ≤ C * (product fun _ : I => μ).wt y)
    (a : P) :
    (π.bind (fun x => coordinate μ (pick x) (base x))).wt a ≤
      if a ∈ W then C * Fintype.card I * μ.wt a else 0 := by
  split
  · let E := fun y : I → P => ∃ i, y i = a
    have hν : (product fun _ : I => μ).prob E ≤ Fintype.card I * μ.wt a :=
      tag_hit (fun _ => μ) id a (fun _ => by simp [prob_eq])
    have hb := (prob_density _ _ density E).trans (mul_le_mul_of_nonneg_left hν hc)
    rw [prob_bind,← mul_assoc] at hb
    exact le_trans (π.mean_mono_on (fun x hx => coordinate_le μ (hne x hx) (base x) a)) hb
  · rename_i ha
    apply π.mean_le_on
    intro x hx
    apply coordinate_zero _ (hne x hx)
    intro y hy i hi he
    exact ha (he ▸ support x hx y hy i hi)
end Law
end
end Selection
end Bounty.Regular82
end SourceSelectCoordinate
section SourceSelectAssemble
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Law
variable {X T Y B I : Type} [Fintype X] [Fintype T] [Fintype Y] [Fintype B] [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def joint (π : Law X) (σ : X → Law T) : Law (X × T) where
  wt x := π.wt x.1 * (σ x.1).wt x.2
  nonneg x := mul_nonneg (π.nonneg _) ((σ _).nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp [←mul_sum,total]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_joint (π : Law X) (σ : X → Law T) (f : X × T → ℝ) :
    (π.joint σ).mean f = π.mean (fun x => (σ x).mean fun t => f (x,t)) := by
  simp only [mean,joint,Fintype.sum_prod_type,mul_sum,mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_paired (π : Law X) (ν : Law T) (f : X × T → ℝ) :
    (π.paired ν).mean f = π.mean (fun x => ν.mean fun t => f (x,t)) := by
  simp only [mean,paired,Fintype.sum_prod_type,mul_sum,mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joint_bind (π : Law X) (σ : X → Law T) (base : X × T → Law Y) (y : Y) :
    ((π.joint σ).bind base).wt y = π.mean (fun x => ((σ x).bind (fun t => base (x,t))).wt y) :=
  mean_joint π σ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fiber (π : Law X) (len : X → T) (t : T) :=
  if h : 0 < π.prob (fun x => len x = t) then π.given _ h else π
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem disintegrate (π : Law X) (len : X → T) (f : X → ℝ) :
    (π.map len).mean (fun t => (π.fiber len t).mean f) = π.mean f := by
  have h (t : T) :
      (π.map len).wt t * (π.fiber len t).mean f =
        ∑ x, if len x = t then π.wt x * f x else 0 := by
    let E := fun x => len x = t
    have he : (π.map len).wt t = π.prob E := rfl
    rw [he]
    by_cases hg : 0 < π.prob E
    · rw [fiber,dite_eq_left hg,mean,mul_sum]
      apply sum_congr rfl
      intro x _
      change π.prob E * ((if E x then π.wt x else 0) / π.prob E * f x) =
        if E x then _ else _
      by_cases hx : E x
      · rw [ite_eq_left hx,ite_eq_left hx]; field_simp
      · simp [hx]
    · rw [le_antisymm (le_of_not_gt hg) (π.prob_nonneg _),zero_mul]
      symm
      apply sum_eq_zero
      intro x _
      by_cases hx : len x = t
      · have hw : π.wt x ≤ π.prob E := by
          rw [←π.prob_eq x]
          exact π.prob_mono (fun y hy => by rw [hy]; exact hx)
        have hz : π.wt x = 0 := le_antisymm (hw.trans (le_of_not_gt hg)) (π.nonneg x)
        simp [hz]
      · simp [hx]
  rw [mean]
  simp_rw [h]
  rw [sum_comm]
  simp [mean]
section Lengths
variable {A : I → Type} [∀ i, Fintype (A i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem type_means (π : Law B) (ρ : ∀ i, Law (A i)) (L : B → ℝ)
    (hL : ∀ b, 0 < L b) (R : ℝ) (N : I → B → ℝ) (g : B → ℝ)
    (f : ∀ i, A i → ℝ) :
    ((π.unbias L hL).paired (product ρ)).mean
      (fun z => R * (L z.1 * g z.1) + ∑ i, N i z.1 * f i (z.2 i)) =
      R * (π.unbias L hL).mean L * π.mean g +
        ∑ i, (π.unbias L hL).mean (N i) * (ρ i).mean (f i) := by
  rw [mean_paired]
  have h (b : B) :
      (product ρ).mean (fun a => R * (L b * g b) + ∑ i, N i b * f i (a i)) =
      R * (L b * g b) + ∑ i, N i b * (ρ i).mean (f i) := by
    rw [mean_add,mean_const,mean_sum (product ρ) univ (fun i a => N i b * f i (a i))]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [mul_mean,marginal ρ i (f i)]
  simp only [h]
  rw [mean_add,mul_mean,mean_unbias,←mul_assoc,
    mean_sum _ _ (fun i b => N i b * (ρ i).mean (f i))]
  simp only [mean_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem type_error (π : Law B) (ρ : ∀ i, Law (A i)) (L : B → ℝ)
    (hL : ∀ b, 0 < L b) {R H p ε : ℝ} (hr : 0 ≤ R)
    (N : I → B → ℝ) (hn : ∀ i b, 0 ≤ N i b)
    (hlen : ∀ b, R * L b + ∑ i, N i b = H)
    (g : B → ℝ) (f : ∀ i, A i → ℝ)
    (hg : |π.mean g - p| ≤ ε) (hf : ∀ i, |(ρ i).mean (f i) - p| ≤ ε) :
    |((π.unbias L hL).paired (product ρ)).mean
      (fun z => R * (L z.1 * g z.1) + ∑ i, N i z.1 * f i (z.2 i)) - p * H| ≤ ε * H := by
  let ν := π.unbias L hL
  let u := R * ν.mean L
  let v := fun i => ν.mean (N i)
  have hu : 0 ≤ u := mul_nonneg hr (ν.mean_nonneg (fun b => (hL b).le))
  have hv (i : I) : 0 ≤ v i := ν.mean_nonneg (hn i)
  have ht : u + ∑ i, v i = H := by
    have h := congrArg ν.mean (funext hlen)
    rw [mean_add,mul_mean,mean_sum _ _ N,mean_const] at h
    exact h
  rw [type_means]
  change |u * π.mean g + ∑ i, v i * (ρ i).mean (f i) - p * H| ≤ _
  rw [← ht,mul_comm p, mul_comm ε,add_mul,add_mul,sum_mul,sum_mul,
    /- term -/ add_sub_add_comm,←sum_sub_distrib,←mul_sub]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul,abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left hg hu
  · apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [←mul_sub,abs_mul,abs_of_nonneg (hv i)]
    exact mul_le_mul_of_nonneg_left (hf i) (hv i)
end Lengths
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_law {V : Type} (π : Law X) (σ : X → Law T)
    (base : X × T → Law Y) (refLaw : Law Y)
    (G : X × T → Prop) (score : V → Y → ℝ)
    {ε H p C : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 2) (hH : 0 < H) (hc : 0 ≤ C)
    (rare : ∀ x, (σ x).prob (fun s => ¬G (x,s)) ≤ ε / 4)
    (hd : ∀ x t, ((σ x).bind (fun s => base (x,s))).wt t ≤ C * refLaw.wt t)
    (range : ∀ v t, score v t ∈ Set.Icc 0 H)
    (close : ∀ v, |π.mean (fun x =>
      ((σ x).bind (fun s => base (x,s))).mean (score v)) - p * H| ≤ ε / 2 * H) :
    ∃ ψ : Law (X × T),
      (∀ z, 0 < ψ.wt z → G z ∧ 0 < π.wt z.1 ∧ 0 < (σ z.1).wt z.2) ∧
      (∀ t, (ψ.bind base).wt t ≤ 2 * C * refLaw.wt t) ∧
      (∀ v, |(ψ.bind base).mean (score v) - p * H| ≤ ε * H) := by
  have hr : 1 - (π.joint σ).prob G ≤ ε / 4 := by
    rw [←prob_not,prob,mean_joint]
    exact π.mean_le rare
  have hden (t : Y) : ((π.joint σ).bind base).wt t ≤ C * refLaw.wt t := by
    rw [joint_bind]
    exact π.mean_le (fun x => hd x t)
  have hm (v : V) : |((π.joint σ).bind base).mean (score v) - p * H| ≤ ε / 2 * H := by
    rw [mean_bind,mean_joint]
    simpa only [mean_bind] using close v
  obtain ⟨h,h₁,h₂⟩ := specification_bounds _ _ _ _ _ he hH hc (by linarith) hr hden range hm
  refine ⟨(π.joint σ).given G h,?_,h₁,h₂⟩
  intro z hz
  have hg : G z := by
    by_contra hh
    simp [given,hh] at hz
  have hx : 0 < π.wt z.1 * (σ z.1).wt z.2 := by
    change 0 < (if G z then (π.joint σ).wt z else 0) / (π.joint σ).prob G at hz
    rw [ite_eq_left hg, lt_div_iff₀ h, zero_mul] at hz
    exact hz
  exact ⟨hg,pos_of_mul_pos_left hx ((σ z.1).nonneg z.2),
    pos_of_mul_pos_right hx (π.nonneg z.1)⟩
end Law
end
end Selection
end Bounty.Regular82
end SourceSelectAssemble
section SourceSelectRecord
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Record
variable {I X J P Q : Type} [Fintype I] [Fintype X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Data (I X J Q : Type) [Fintype I] [Fintype X] :=
  (X → Fin (Fintype.card I + 1)) × (I → (J → Fin (Fintype.card X + 1)) × Q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_data [Fintype J] [Fintype Q] :
    Fintype.card (Data I X J Q) =
      (Fintype.card I + 1) ^ Fintype.card X *
      (Fintype.card X + 1) ^ (Fintype.card I * Fintype.card J) *
      Fintype.card Q ^ Fintype.card I := by
  simp [Data,mul_pow, mul_assoc, mul_comm (Fintype.card I), pow_mul]
variable (adj : X → P → Prop) (block : X → J) (tag : P → Q) (defaultLabel : P)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def score (z : P) (j : J) : Fin (Fintype.card X + 1) :=
  ⟨(univ.filter fun x => block x = j ∧ adj x z).card,
    Nat.lt_succ_of_le (card_le_univ _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def count (S : Finset I) (z : I → P) (x : X) : Fin (Fintype.card I + 1) :=
  ⟨(S.filter fun i => adj x (z i)).card, Nat.lt_succ_of_le (card_le_univ _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def extras (z : P) : (J → Fin (Fintype.card X + 1)) × Q :=
  (score adj block z, tag z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def realData : Record I P (Data I X J Q) where
  read S z := (count adj S z, fun i =>
    extras adj block tag (if i ∈ S then z i else defaultLabel))
  local_read S z w h := by
    apply Prod.ext
    · funext x
      apply Fin.ext
      unfold count
      simp only
      congr 1
      ext i
      by_cases hi : i ∈ S
      · simp [hi,h i hi]
      · simp [hi]
    · funext i
      by_cases hi : i ∈ S
      · simp [hi,h i hi]
      · simp [hi]
  erase _ D a w :=
    (fun x => ⟨(a.1 x).val - (count adj D w x).val,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (a.1 x).isLt⟩,
      fun i => if i ∈ D then extras adj block tag defaultLabel else a.2 i)
  erase_read S D hd z w h := by
    apply Prod.ext
    · funext x
      apply Fin.ext
      simp only [count]
      have hsub : D.filter (fun i => adj x (w i)) ⊆ S.filter (fun i => adj x (z i)) := by
        intro i hi
        obtain ⟨hi,ha⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hd hi,by simpa [h i hi] using ha⟩
      rw [← card_sdiff_of_subset hsub]
      congr 1
      ext i
      by_cases hi : i ∈ D
      · simp [hi,h i hi]
      · simp [hi]
    · funext i
      by_cases hi : i ∈ D <;> simp [hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem extras_of_read_eq {z w : I → P} {S : Finset I}
    (h : (realData adj block tag defaultLabel).read S z =
      (realData adj block tag defaultLabel).read S w) {i : I} (hi : i ∈ S) :
    score adj block (z i) = score adj block (w i) ∧ tag (z i) = tag (w i) := by
  have ht := congrFun (congrArg Prod.snd h) i
  simpa [realData,extras,hi] using ht
end Record
end
end Selection
end Bounty.Regular82
end SourceSelectRecord
section SourcePacketMod
namespace Bounty.Regular82.Packet
open scoped Classical BigOperators
open Finset
noncomputable section
variable {P : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Can (A : P → ℕ → Prop) (S : Finset P) (n : ℕ) : Prop :=
  ∃ x : P → ℕ, (∀ i ∈ S, A i (x i)) ∧ ∑ i ∈ S, x i = n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Gap (A : P → ℕ → Prop) (i : P) (g : ℕ) : Prop :=
  ∃ a, A i a ∧ A i (a + g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Varies (A : P → ℕ → Prop) (d : ℕ) (i : P) : Prop :=
  ∃ g, Gap A i g ∧ ¬ d ∣ g
variable {A : P → ℕ → Prop} {S T : Finset P} {n k m : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Can.empty : Can A ∅ 0 := ⟨0, by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Can.insert {i : P} (hx : Can A S n) (hi : i ∉ S) (hk : A i k) :
    Can A (insert i S) (n + k) := by
  obtain ⟨x, hx, rfl⟩ := hx
  refine ⟨Function.update x i k, ?_, ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rwa [Function.update_self]
    · rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
      exact hx j hj
  · rw [sum_insert hi, Function.update_self, add_comm]
    congr 1
    exact sum_congr rfl fun j hj =>
      Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Can.union (hx : Can A S n) (hy : Can A T k) (h : Disjoint S T) :
    Can A (S ∪ T) (n + k) := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  refine ⟨fun i => if i ∈ S then x i else y i, ?_, ?_⟩
  · intro i hi
    dsimp only
    split <;> grind
  · rw [sum_union h]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => ite_eq_left hi)
      (sum_congr rfl fun i hi => ite_eq_right (disjoint_right.mp h hi))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Can.le {D : ℕ} (hx : Can A S n)
    (hD : ∀ i ∈ S, ∀ t, A i t → t ≤ D) : n ≤ S.card * D := by
  obtain ⟨x, hx, rfl⟩ := hx
  simpa using sum_le_sum (s := S) fun i hi => hD i hi _ (hx i hi)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def period (U : Finset (ZMod m)) (d : ℕ) : Prop := ∀ z ∈ U, z + (d : ZMod m) ∈ U
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem period_back {U : Finset (ZMod m)} {d : ℕ} (h : period U d)
    (z : ZMod m) (hz : z + (d : ZMod m) ∈ U) : z ∈ U := by
  let f : ZMod m → ZMod m := fun x => x + (d : ZMod m)
  have hsub : U.image f ⊆ U := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact h y hy
  have hinj : Function.Injective f := fun _ _ hxy => add_right_cancel hxy
  have he := eq_of_subset_of_card_le hsub (card_image_of_injective U hinj).ge
  have hx : f z ∈ U.image f := by rw [he]; exact hz
  obtain ⟨y, hy, heq⟩ := mem_image.mp hx
  rwa [← hinj heq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem period_obstruction [NeZero m] {U : Finset (ZMod m)} (hu : U.Nonempty)
    (hne : U ≠ univ) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ m ∧ ∀ g : ℕ, period U g → d ∣ g := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hper : period U m := fun z hz => by simpa using hz
  have hex : ∃ d, 0 < d ∧ period U d := ⟨m, hm, hper⟩
  let d := Nat.find hex
  obtain ⟨hd, hp⟩ : 0 < d ∧ period U d := Nat.find_spec hex
  have hmin : ∀ g, 0 < g → period U g → d ≤ g :=
    fun g hg h => Nat.find_min' hex ⟨hg, h⟩
  have htwo : 2 ≤ d := by
    by_contra! h
    obtain ⟨z, hz⟩ := hu
    have hd1 : d = 1 := by omega
    have hall : ∀ n : ℕ, z + (n : ZMod m) ∈ U := by
      intro n
      induction n with
      | zero => simpa using hz
      | succ n ih => simpa [Nat.cast_succ, hd1, add_assoc] using hp _ ih
    apply hne
    exact eq_univ_of_forall fun t => by simpa using hall (t - z).val
  refine ⟨d, htwo, hmin m hm hper, ?_⟩
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg
    by_cases hg0 : g = 0
    · simp [hg0]
    have hle := hmin g (Nat.pos_of_ne_zero hg0) hg
    have hsub : period U (g - d) := by
      intro z hz
      apply period_back hp
      rw [add_assoc, ← Nat.cast_add, Nat.sub_add_cancel hle]
      exact hg z hz
    have hdiv := ih (g - d) (by omega) hsub
    simpa [Nat.sub_add_cancel hle] using dvd_add hdiv (dvd_refl d)
variable [NeZero m]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def reach (m : ℕ) [NeZero m] (A : P → ℕ → Prop) (S : Finset P) : Finset (ZMod m) :=
  univ.filter fun z => ∃ t : ℕ, Can A S t ∧ (t : ZMod m) = z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_reach {z : ZMod m} :
    z ∈ reach m A S ↔ ∃ t : ℕ, Can A S t ∧ (t : ZMod m) = z := by simp [reach]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reach_shift {i : P} (hi : i ∉ S) {a : ℕ} (ha : A i a) :
    (reach m A S).image (fun z => z + (a : ZMod m)) ⊆ reach m A (insert i S) := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  obtain ⟨t, ht, rfl⟩ := mem_reach.mp hy
  exact mem_reach.mpr ⟨_, ht.insert hi ha, by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reach_step {i : P} (hi : i ∉ S) {g : ℕ} (hg : Gap A i g)
    (hper : ¬ period (reach m A S) g) : (reach m A S).card < (reach m A (insert i S)).card := by
  obtain ⟨a, ha, hb⟩ := hg
  by_contra! h
  let f : ZMod m → ZMod m := fun z => z + (a : ZMod m)
  have hinj : Function.Injective f := fun _ _ hxy => add_right_cancel hxy
  have he : (reach m A S).image f = reach m A (insert i S) :=
    eq_of_subset_of_card_le (reach_shift hi ha)
      (by rw [card_image_of_injective _ hinj]; exact h)
  apply hper
  intro z hz
  have hz' : z + ((a + g : ℕ) : ZMod m) ∈ reach m A (insert i S) :=
    reach_shift hi hb (mem_image_of_mem _ hz)
  rw [← he] at hz'
  obtain ⟨t, ht, heq⟩ := mem_image.mp hz'
  have ht' : t = z + g := by
    apply hinj
    rw [heq]
    simp [f, add_comm, add_assoc]
  rwa [← ht']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_reach (_hm : 0 < m)
    (h : ∀ d : ℕ, 2 ≤ d → d ≤ m → m ≤ (T.filter (Varies A d)).card) :
    ∃ S ⊆ T, S.card ≤ m ∧ reach m A S = univ := by
  have aux : ∀ k ≤ m, ∃ S ⊆ T, S.card ≤ k ∧
      (reach m A S = univ ∨ k < (reach m A S).card) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨∅, empty_subset _, le_rfl, .inr (card_pos.mpr ⟨0, ?_⟩)⟩
      exact mem_reach.mpr ⟨0, Can.empty, by simp⟩
    | succ k ih =>
      obtain ⟨S, hs, hk', hc⟩ := ih (by omega)
      by_cases hu : reach m A S = univ
      · exact ⟨S, hs, by omega, .inl hu⟩
      have hcard := hc.resolve_left hu
      obtain ⟨d, hd, hd', hdiv⟩ :=
        period_obstruction (card_pos.mp (by omega : 0 < (reach m A S).card)) hu
      have hns : ¬ T.filter (Varies A d) ⊆ S := fun hsub => by
        have := (h d hd hd').trans (card_le_card hsub)
        omega
      obtain ⟨i, hi, hn⟩ := not_subset.mp hns
      obtain ⟨hi', g, hg, hnd⟩ := mem_filter.mp hi
      refine ⟨insert i S, insert_subset hi' hs, ?_, .inr ?_⟩
      · rw [card_insert_of_notMem hn]; omega
      · have := reach_step hn hg (mt (hdiv g) hnd)
        omega
  obtain ⟨S, hs, hc, ha⟩ := aux m le_rfl
  refine ⟨S, hs, hc, ha.resolve_right ?_⟩
  have hb := card_le_univ (reach m A S)
  rw [ZMod.card] at hb
  exact not_lt.mpr hb
end
end Bounty.Regular82.Packet
end SourcePacketMod
section SourcePacketLocal
namespace Bounty.Regular82.Packet
open scoped Classical BigOperators
open Finset
noncomputable section
variable {ι : Type} [Fintype ι] {A : Finset ι → Prop} {p r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bit (S : Finset ι) (j : ι) : ℝ := if j ∈ S then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def loss (b : ι → ℝ) (S T : Finset ι) : ℝ := ∑ j, b j * (bit S j - bit T j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def count (A : Finset ι → Prop) (t : ℕ) : Prop := ∃ S, A S ∧ S.card = t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Approx (p r : ℕ) (A : Finset ι → Prop) : Prop :=
  ∀ S T : Finset ι, T.card ≤ p →
    ∃ W E : Finset ι, A W ∧ E.card ≤ r ∧
      ∀ j, j ∈ T ∨ j ∉ E → (j ∈ S ↔ j ∈ W)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit_sum (S : Finset ι) : ∑ j, bit S j = (S.card : ℝ) := by
  simp [bit, sum_boole]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_bound {k : ℕ} (h : count A k) : k ≤ Fintype.card ι := by
  obtain ⟨S, _, rfl⟩ := h
  exact card_le_univ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loss_single (b : ι → ℝ) (S T : Finset ι) (j : ι) :
    b j * (bit S j - bit T j) ≤ |b j| := by
  unfold bit
  split <;> split <;> simp [neg_le_abs, le_abs_self, abs_nonneg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loss_le (b : ι → ℝ) (S T : Finset ι) :
    loss b S T ≤ ∑ j, |b j| := sum_le_sum fun j _ => loss_single b S T j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_approx {S W E : Finset ι} (he : E.card ≤ r)
    (h : ∀ j ∉ E, j ∈ S → j ∈ W) : S.card ≤ W.card + r := by
  have hs : S ⊆ W ∪ E := by
    intro j hj
    by_cases he' : j ∈ E
    · exact mem_union_right _ he'
    · exact mem_union_left _ (h j he' hj)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left he _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem approx_count (h : Approx p r A) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    ∃ t, count A t ∧ k ≤ t + r ∧ t ≤ k + r := by
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset ι).card by simpa)
  obtain ⟨W, E, hw, he, heq⟩ := h S ∅ (by simp)
  subst k
  exact ⟨W.card, ⟨W,hw,rfl⟩, card_approx he (fun j hj => (heq j (.inr hj)).mp),
    card_approx he (fun j hj => (heq j (.inr hj)).mpr)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_gap (h : Approx p r A) (hr : 2*r < Fintype.card ι) :
    ∃ a g, 0 < g ∧ g ≤ 2*r+1 ∧ count A a ∧ count A (a+g) := by
  obtain ⟨a, ha, _, hle⟩ := approx_count h 0 (Nat.zero_le _)
  obtain ⟨t, ht, hlt, hhi⟩ := approx_count h (a+r+1) (by omega)
  exact ⟨a, t-a, by omega, by omega, ha, by rwa [show a+(t-a) = t by omega]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_local {β : ℝ} (hp : 0 < p) (hcard : p ≤ Fintype.card ι)
    (hr : (r : ℝ) ≤ β / 8 * p) (h : Approx p r A) (b : ι → ℝ) (S : Finset ι) :
    ∃ W : Finset ι, A W ∧ S.card ≤ W.card + r ∧ W.card ≤ S.card + r ∧
      loss b S W ≤ β / 8 * ∑ j, |b j| := by
  obtain ⟨T, ht, ht'⟩ := topSet (fun j => |b j|) p hcard
  obtain ⟨W, E, hw, he, heq⟩ := h S T ht.le
  refine ⟨W, hw, card_approx he (fun j hj => (heq j (.inr hj)).mp),
    card_approx he (fun j hj => (heq j (.inr hj)).mpr), ?_⟩
  let L := ∑ j, |b j|
  have hL : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  have hp' : 0 < (p : ℝ) := by positivity
  have hm : ∀ j, (p : ℝ) * (b j * (bit S j - bit W j)) ≤ if j ∈ E then L else 0 := by
    intro j
    by_cases hbad : j ∈ E ∧ j ∉ T
    · rw [ite_eq_left hbad.1]
      refine (mul_le_mul_of_nonneg_left (loss_single b S W j) hp'.le).trans ?_
      have htop : ∑ _i ∈ T, |b j| ≤ ∑ i ∈ T, |b i| := sum_le_sum fun i hi => ht' i hi j hbad.2
      rw [sum_const, nsmul_eq_mul, ht] at htop
      exact htop.trans (sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _))
    · have heq' := heq j (by tauto)
      have hbit : bit S j = bit W j := by simp [bit, heq']
      rw [hbit, sub_self, mul_zero, mul_zero]
      split <;> linarith
  have hsum := sum_le_sum (s := univ) fun j _ => hm j
  rw [← mul_sum, ← sum_filter, show univ.filter (· ∈ E) = E by ext; simp,
    sum_const, nsmul_eq_mul] at hsum
  apply le_of_mul_le_mul_left _ hp'
  have hh : (E.card : ℝ) ≤ β / 8 * p := (show (E.card : ℝ) ≤ r by exact_mod_cast he).trans hr
  exact hsum.trans ((mul_le_mul_of_nonneg_right hh hL).trans_eq (by unfold L; ring))
end
end Bounty.Regular82.Packet
end SourcePacketLocal
section SourcePacketTest
namespace Bounty.Regular82.Packet
open scoped Classical BigOperators
open Finset
noncomputable section
open Selection
variable {X Y I : Type} [Fintype X] [Fintype I] [Nonempty X]
variable (F : Y → X → Prop) (U : Finset Y) (S : Finset I) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def word (y : Y) (t : I → X) : Finset I := univ.filter fun j => F y (t j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cell (G : Finset I) (t : I → X) : Finset Y :=
  U.filter fun y => ∀ j ∈ G, F y (t j) ↔ j ∈ S
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def dense (G : Finset I) (t : I → X) : Prop :=
  ρ ^ G.card * U.card ≤ ((cell F U S G t).card : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def blocked (G T : Finset I) (t : I → X) : Prop :=
  dense F U S ρ G t ∧ ∀ j ∈ T, ¬ dense F U S ρ (insert j G) t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def productLaw (I X : Type) [Fintype I] [Fintype X] [Nonempty X] : Law (I → X) :=
  Law.product (fun _ => Law.uniform X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def clipped (F : Y → X → Prop) (W : Finset Y) (x : X) (b : Prop) : Finset Y :=
  W.filter (fun y => F y x ↔ b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Split (L δ : ℝ) : Prop :=
  ∀ W : Finset Y, L ≤ W.card → ∀ b : Prop,
    (Law.uniform X).prob (fun x => ((clipped F W x b).card : ℝ) < ρ * W.card) ≤ δ
omit [Fintype X] [Nonempty X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_eq {G : Finset I} {t u : I → X} (h : ∀ j ∈ G, t j = u j) :
    cell F U S G t = cell F U S G u := by
  ext y
  simp only [cell, mem_filter]
  refine and_congr_right fun _ => ⟨fun ha j hj => ?_, fun ha j hj => ?_⟩
  · rw [← h j hj]; exact ha j hj
  · rw [h j hj]; exact ha j hj
omit [Fintype X] [Nonempty X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blocked_eq {G T : Finset I} {t u : I → X} (h : ∀ j ∈ G ∪ T, t j = u j) :
    blocked F U S ρ G T t ↔ blocked F U S ρ G T u := by
  simp only [blocked, dense, cell_eq F U S (G := G) (t := t) (u := u)
    (fun j hj => h j (mem_union_left _ hj))]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
  rw [cell_eq F U S (G := insert i G) (t := t) (u := u) (by
    intro j hj
    exact h j (by rcases mem_insert.mp hj with rfl | h' <;> simp_all))]
omit [Fintype X] [Nonempty X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_insert {G : Finset I} {i : I} (hi : i ∉ G) (t : I → X) (x : X) :
    cell F U S (insert i G) (Function.update t i x) =
      clipped F (cell F U S G t) x (i ∈ S) := by
  ext y
  simp only [clipped, cell, mem_filter, forall_mem_insert, Function.update_self]
  have he : ∀ j ∈ G, Function.update t i x j = t j :=
    fun j hj => Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
  have hiff : (∀ j ∈ G, F y (Function.update t i x j) ↔ j ∈ S) ↔
      ∀ j ∈ G, F y (t j) ↔ j ∈ S := by
    exact forall_congr' fun j => forall_congr' fun hj => by rw [he j hj]
  rw [hiff]
  tauto
variable {F U S ρ} {δ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blocked_bound (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : 0 ≤ δ)
    (hs : Split F ρ (ρ ^ Fintype.card I * U.card) δ)
    (G T : Finset I) (hd : Disjoint G T) :
    (productLaw I X).prob (blocked F U S ρ G T) ≤ δ ^ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    rw [card_empty, pow_zero]
    exact Law.prob_le_one _ _
  | @insert i T hi ih =>
    obtain ⟨hin, hdis⟩ := disjoint_insert_right.mp hd
    rw [card_insert_of_notMem hi, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih hdis) hδ)
    rw [Law.prob, productLaw, Law.resample_one _ i, Law.prob, ← Law.mean_mul]
    apply Law.mean_mono
    intro t
    have he (x : X) : blocked F U S ρ G T (Function.update t i x) ↔ blocked F U S ρ G T t :=
      blocked_eq F U S ρ fun j hj => Function.update_of_ne
        (show j ≠ i by rintro rfl; simp [hin, hi] at hj) _ _
    by_cases ht : blocked F U S ρ G T t
    · rw [ite_eq_left ht, one_mul]
      have hsize : ρ ^ Fintype.card I * U.card ≤ ((cell F U S G t).card : ℝ) :=
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hρ hρ' (card_le_univ G)) (by positivity)).trans ht.1
      refine le_trans ?_ (hs _ hsize (i ∈ S))
      apply Law.mean_mono
      intro x
      split
      · rename_i h
        have hn := (h.2 i (mem_insert_self _ _))
        rw [dense, cell_insert F U S hin, card_insert_of_notMem hin, pow_succ'] at hn
        rw [mul_assoc] at hn
        have hl := (lt_of_not_ge hn).trans_le (mul_le_mul_of_nonneg_left ht.1 hρ)
        simp only
        split
        · exact le_rfl
        · rename_i hfalse
          exact (hfalse hl).elim
      · split <;> norm_num
    · rw [ite_eq_right ht, zero_mul]
      apply Law.mean_le
      intro x
      have hn : ¬ blocked F U S ρ G (insert i T) (Function.update t i x) :=
        fun h => ht ((he x).mp ⟨h.1, fun j hj => h.2 j (mem_insert_of_mem hj)⟩)
      rw [ite_eq_right hn]
end
end Bounty.Regular82.Packet
namespace Bounty.Regular82.Packet
open scoped Classical BigOperators
open Finset
noncomputable section
open Selection
variable {X Y I : Type} [Fintype X] [Fintype I] [Nonempty X]
variable {F : Y → X → Prop} {U : Finset Y} {S T : Finset I} {ρ A B δ : ℝ} {p r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Extends (F : Y → X → Prop) (U : Finset Y) (S T : Finset I) (ρ : ℝ) (r : ℕ)
    (t : I → X) : Prop :=
  ∃ G : Finset I, T ⊆ G ∧ (univ \ G).card ≤ r ∧ dense F U S ρ G t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Controlled (μ : Law (I → X)) (p : ℕ) (A B : ℝ) : Prop :=
  (∀ (T : Finset I), T.card ≤ p → ∀ E : (I → X) → Prop,
    (∀ t u, (∀ i ∈ T, t i = u i) → (E t ↔ E u)) → μ.prob E ≤ A * (productLaw I X).prob E) ∧
  (∀ E, μ.prob E ≤ B * (productLaw I X).prob E)
omit [Fintype X] [Nonempty X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem maximize_dense (t : I → X) {R : Finset I} (hR : R ⊆ T)
    (h : dense F U S ρ R t) :
    ∃ G : Finset I, R ⊆ G ∧ G ⊆ T ∧ blocked F U S ρ G (T \ G) t := by
  let allowed := T.powerset.filter (fun G => R ⊆ G ∧ dense F U S ρ G t)
  obtain ⟨G, hg, hmax⟩ := exists_max_image allowed Finset.card
    ⟨R, mem_filter.mpr ⟨mem_powerset.mpr hR, subset_rfl, h⟩⟩
  obtain ⟨hsub, hrg, hd⟩ := mem_filter.mp hg
  have hgt := mem_powerset.mp hsub
  refine ⟨G, hrg, hgt, hd, ?_⟩
  intro i hi hbig
  obtain ⟨hit, hn⟩ := mem_sdiff.mp hi
  have hh : insert i G ∈ allowed :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hit hgt), hrg.trans (subset_insert _ _), hbig⟩
  have := hmax _ hh
  rw [card_insert_of_notMem hn] at this
  omega
omit [Fintype X] [Nonempty X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fails_maximal {t : I → X} (h : ¬ Extends F U S T ρ r t) :
    (∃ G : Finset I, G ⊆ T ∧ 0 < (T \ G).card ∧ blocked F U S ρ G (T \ G) t) ∨
    (∃ G : Finset I, r < (univ \ G).card ∧ blocked F U S ρ G (univ \ G) t) := by
  by_cases ht : dense F U S ρ T t
  · obtain ⟨G, htg, _, hb⟩ := maximize_dense t (subset_univ _) ht
    exact .inr ⟨G, lt_of_not_ge (fun he => h ⟨G, htg, he, hb.1⟩), hb⟩
  · have he : dense F U S ρ ∅ t := by simp [dense, cell]
    obtain ⟨G, _, hsub, hb⟩ := maximize_dense t (empty_subset T) he
    have hne : G ≠ T := fun heq => ht (heq ▸ hb.1)
    exact .inl ⟨G, hsub, by rw [card_sdiff_of_subset hsub]
                            exact Nat.sub_pos_of_lt (lt_of_le_of_ne (card_le_card hsub)
                              (fun hh => hne (eq_of_subset_of_card_le hsub hh.ge))), hb⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem extension_mass (μ : Law (I → X)) (hc : Controlled μ p A B)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hs : Split F ρ (ρ ^ Fintype.card I * U.card) δ) (ht : T.card ≤ p)
    (hm : (2:ℝ)^Fintype.card I * (A*δ + B*δ^(r+1)) ≤ 1/2) :
    1/2 ≤ μ.prob (Extends F U S T ρ r) := by
  let E := fun (G : Finset I) (t : I → X) =>
    G ⊆ T ∧ 0 < (T \ G).card ∧ blocked F U S ρ G (T \ G) t
  let H := fun (G : Finset I) (t : I → X) =>
    r < (univ \ G).card ∧ blocked F U S ρ G (univ \ G) t
  have hE : ∀ G, μ.prob (E G) ≤ A * δ := by
    intro G
    by_cases hg : G ⊆ T ∧ 0 < (T \ G).card
    · have heq : E G = blocked F U S ρ G (T \ G) := by
        ext t
        exact ⟨fun h => h.2.2, fun h => ⟨hg.1,hg.2,h⟩⟩
      rw [heq]
      refine (hc.1 T ht _ (fun t u htu => blocked_eq F U S ρ ?_)).trans
        (mul_le_mul_of_nonneg_left ((blocked_bound hρ hρ' hδ hs G _
          disjoint_sdiff).trans ?_) ha)
      · rwa [union_sdiff_of_subset hg.1]
      · simpa using pow_le_pow_of_le_one hδ hδ' (show 1 ≤ (T \ G).card from hg.2)
    · have heq : E G = fun _ => False := by
        funext t
        exact propext ⟨fun h => hg ⟨h.1, h.2.1⟩, False.elim⟩
      rw [heq]
      simpa [Law.prob, Law.mean] using mul_nonneg ha hδ
  have hH : ∀ G, μ.prob (H G) ≤ B * δ^(r+1) := by
    intro G
    by_cases hg : r < (univ \ G).card
    · have heq : H G = blocked F U S ρ G (univ \ G) := by ext; simp [H, hg]
      rw [heq]
      exact (hc.2 _).trans (mul_le_mul_of_nonneg_left
        ((blocked_bound hρ hρ' hδ hs G _ disjoint_sdiff).trans
          (pow_le_pow_of_le_one hδ hδ' hg)) hb)
    · simpa [H, hg, Law.prob, Law.mean] using mul_nonneg hb (pow_nonneg hδ (r+1))
  have he := (μ.prob_exists E).trans (sum_le_sum (s := univ) (fun G _ => hE G))
  have hh := (μ.prob_exists H).trans (sum_le_sum (s := univ) (fun G _ => hH G))
  have hfail : μ.prob (fun t => ¬ Extends F U S T ρ r t) ≤
      μ.prob (fun t => (∃ G, E G t) ∨ (∃ G, H G t)) := μ.prob_mono (fun _ => fails_maximal)
  rw [Law.prob_not] at hfail
  have hu := hfail.trans ((μ.prob_or _ _).trans (add_le_add he hh))
  simp only [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat] at hu
  linarith
end
end Bounty.Regular82.Packet
namespace Bounty.Regular82.Packet
open scoped Classical BigOperators
open Finset
noncomputable section
open Selection
variable {X Y I : Type} [Fintype X] [Fintype I] [Nonempty X]
variable {F : Y → X → Prop} {U : Finset Y} {S T : Finset I} {ρ A B δ γ : ℝ} {p r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def near (S T : Finset I) (r : ℕ) (W : Finset I) : Prop :=
  ∃ E : Finset I, E.card ≤ r ∧ ∀ j, j ∈ T ∨ j ∉ E → (j ∈ S ↔ j ∈ W)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def popular (F : Y → X → Prop) (μ : Law (I → X)) (γ : ℝ) (y : Y) (W : Finset I) : Prop :=
  γ ≤ μ.prob (fun t => word F y t = W)
omit [Fintype X] [Nonempty X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem extended_hit (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) {t : I → X}
    (ht : Extends F U S T ρ r t) :
    ρ ^ Fintype.card I * U.card ≤ ((U.filter fun y => near S T r (word F y t)).card : ℝ) := by
  obtain ⟨G, hg, hc, hd⟩ := ht
  have hsub : cell F U S G t ⊆ U.filter (fun y => near S T r (word F y t)) := by
    intro y hy
    obtain ⟨hu, h⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hu, univ \ G, hc, ?_⟩
    intro j hj
    have hj' : j ∈ G := hj.elim (fun h => hg h) (fun hn => by simpa using hn)
    simpa [word] using (h j hj').symm
  have hh := (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hρ hρ' (card_le_univ G)) (Nat.cast_nonneg (α := ℝ) U.card)).trans hd
  exact hh.trans (Nat.cast_le.mpr (card_le_card hsub))
omit [Nonempty X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem no_word_bound (μ : Law (I → X)) (y : Y) (hγ : 0 ≤ γ)
    (h : ¬ ∃ W, popular F μ γ y W ∧ near S T r W) :
    μ.prob (fun t => near S T r (word F y t)) ≤ 2^Fintype.card I * γ := by
  let E (W : Finset I) (t : I → X) := near S T r W ∧ word F y t = W
  have hh : ∀ W, μ.prob (E W) ≤ γ := by
    intro W
    by_cases hw : near S T r W
    · exact (μ.prob_mono (F := fun t => word F y t = W) (fun t ht => ht.2)).trans
        (le_of_not_ge (fun hp => h ⟨W,hp,hw⟩))
    · simpa [Law.prob, Law.mean, E, hw] using hγ
  refine (μ.prob_mono (F := fun t => ∃ W, E W t) (fun t ht => ⟨_,ht,rfl⟩)).trans ?_
  exact (μ.prob_exists E).trans (by
    simpa [Fintype.card_finset] using sum_le_sum (s := univ) fun W _ => hh W)
omit [Nonempty X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem popular_word (μ : Law (I → X)) (hu : U.Nonempty) (hρ : 0 ≤ ρ)
    (hρ' : ρ ≤ 1) (hγ : 0 ≤ γ) (hsmall : 2^Fintype.card I * γ < ρ^Fintype.card I / 2)
    (he : 1/2 ≤ μ.prob (Extends F U S T ρ r)) :
    ∃ y ∈ U, ∃ W, popular F μ γ y W ∧ near S T r W := by
  by_contra h
  let c := ρ^Fintype.card I * U.card
  have hsum : μ.prob (Extends F U S T ρ r) * c ≤
      ∑ y ∈ U, μ.prob (fun t => near S T r (word F y t)) := by
    simp only [Law.prob]
    rw [← Law.mean_mul, ← Law.mean_sum]
    apply Law.mean_mono
    intro t
    by_cases ht : Extends F U S T ρ r t
    · rw [ite_eq_left ht, one_mul, sum_boole]
      exact extended_hit hρ hρ' ht
    · rw [ite_eq_right ht, zero_mul]
      exact sum_nonneg fun _ _ => by split <;> norm_num
  have hb := hsum.trans (sum_le_sum fun y hy =>
    no_word_bound μ y hγ (show ¬∃ W, popular F μ γ y W ∧ near S T r W from by
      rintro ⟨W,hw,hn⟩
      exact h ⟨y,hy,W,hw,hn⟩))
  rw [sum_const, nsmul_eq_mul] at hb
  have hu' : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hu)
  have hl := mul_le_mul_of_nonneg_right he (show 0 ≤ c by unfold c; positivity)
  unfold c at hb hl
  linarith [mul_lt_mul_of_pos_right hsmall hu']
variable [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem single_exception (μ : Law (I → X)) (hc : Controlled μ p A B)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hγ : 0 ≤ γ)
    (hsmall : 2^Fintype.card I * γ < ρ^Fintype.card I / 2)
    (hm : (2:ℝ)^Fintype.card I * (A*δ + B*δ^(r+1)) ≤ 1/2)
    {L : ℝ} (hl : 0 < L) (hs : Split F ρ (ρ ^ Fintype.card I * L) δ)
    (S T : Finset I) (ht : T.card ≤ p) :
    ((univ.filter fun y => ¬∃ W, popular F μ γ y W ∧ near S T r W).card : ℝ) < L := by
  let U := univ.filter fun y => ¬∃ W, popular F μ γ y W ∧ near S T r W
  apply lt_of_not_ge
  intro hh
  change L ≤ U.card at hh
  have hu := card_pos.mp (Nat.cast_pos.mp (hl.trans_le hh))
  have hs' : Split F ρ (ρ ^ Fintype.card I * U.card) δ :=
    fun W hw => hs W ((mul_le_mul_of_nonneg_left hh (by positivity)).trans hw)
  obtain ⟨y, hy, hw⟩ := popular_word μ hu hρ hρ' hγ hsmall
    (extension_mass (S := S) μ hc ha hb hρ hρ' hδ hδ' hs' ht hm)
  exact (mem_filter.mp hy).2 hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_exception (μ : Law (I → X)) (hc : Controlled μ p A B)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hγ : 0 ≤ γ)
    (hsmall : 2^Fintype.card I * γ < ρ^Fintype.card I / 2)
    (hm : (2:ℝ)^Fintype.card I * (A*δ + B*δ^(r+1)) ≤ 1/2)
    {L : ℝ} (hl : 0 < L) (hs : Split F ρ (ρ ^ Fintype.card I * L) δ) :
    ((univ.filter fun y => ¬Approx p r (popular F μ γ y)).card : ℝ) ≤
      (2^Fintype.card I : ℝ)^2 * L := by
  let bad (z : Finset I × Finset I) :=
    univ.filter fun y => z.2.card ≤ p ∧ ¬∃ W, popular F μ γ y W ∧ near z.1 z.2 r W
  have hsub : (univ.filter fun y => ¬Approx p r (popular F μ γ y)) ⊆ univ.biUnion bad := by
    intro y hy
    have hf := (mem_filter.mp hy).2
    by_contra hn
    apply hf
    intro S T ht
    by_contra hbad
    apply hn
    refine mem_biUnion.mpr ⟨(S,T), mem_univ _, mem_filter.mpr ⟨mem_univ _, ht, ?_⟩⟩
    rintro ⟨W, hw, E, he, heq⟩
    exact hbad ⟨W,E,hw,he,heq⟩
  have hh : ∀ z, ((bad z).card : ℝ) ≤ L := by
    rintro ⟨S,T⟩
    by_cases ht : T.card ≤ p
    · simpa [bad, ht] using
        (single_exception μ hc ha hb hρ hρ' hδ hδ' hγ hsmall hm hl hs S T ht).le
    · simpa [bad, ht] using hl.le
  have hcard := (card_le_card hsub).trans card_biUnion_le
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum fun z _ => hh z).trans_eq (by simp [Fintype.card_finset, sq, mul_assoc])
end
end Bounty.Regular82.Packet
end SourcePacketTest
section SourceSelectOne
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure OnePacket {P X M Q L S : Type} [Fintype P] [Nonempty P] [Fintype X]
    [Fintype L] [Fintype S] {J : L → Type} [∀ l, Fintype (J l)]
    (adj : X → P → Prop) (block : X → M) (tag : P → Q)
    (d p : ℕ) (δ D κ C hit repeatCost : ℝ)
    (π : Law L) (σ : L → Law S) (base : ∀ l, S → Law (J l → P)) : Prop where
  length : ∀ l, d ≤ Fintype.card (J l) ∧ Fintype.card (J l) ≤ 2 * d
  controlled : ∀ l s, 0 < (σ l).wt s → Packet.Controlled (base l s) p D (1 / δ)
  flat : ∀ l s, 0 < (σ l).wt s → ∃ B : Finset (J l → P), B.Nonempty ∧
    ∀ E : (J l → P) → Prop, (base l s).prob E = ((B.filter E).card : ℝ) / B.card
  fixed : ∀ l s, 0 < (σ l).wt s → ∀ y z,
    0 < (base l s).wt y → 0 < (base l s).wt z →
    Record.count adj univ y = Record.count adj univ z ∧
    ∀ j, Record.score adj block (y j) = Record.score adj block (z j) ∧ tag (y j) = tag (z j)
  density : ∀ l y, ((σ l).bind (base l)).wt y ≤ C * (Packet.productLaw (J l) P).wt y
  mean : ∀ f : P → ℝ, (∀ a, f a ∈ Set.Icc 0 1) →
    |π.mean (fun l => ((σ l).bind (base l)).mean
      (fun y => (∑ j, f (y j)) / Fintype.card (J l))) - (Law.uniform P).mean f| ≤ 3 * κ
  single : ∀ l q, (σ l).prob (fun s => ∀ y, 0 < (base l s).wt y →
    ∃ j, tag (y j) = q) ≤ hit
  repeats : ∀ l, (σ l).prob (fun s => ∀ y, 0 < (base l s).wt y →
    ¬ Function.Injective (fun j => tag (y j))) ≤ repeatCost
end
end Selection
end Bounty.Regular82
end SourceSelectOne
section SourceSmallSpecLayout
namespace Bounty.Regular82.Selection.Spec
open Finset
open scoped Classical
noncomputable section
variable {T P Z : Type} [Fintype T] [Fintype P] [Fintype Z]
  {L S : Option T → Type} [∀ i, Fintype (L i)] [∀ i, Fintype (S i)]
  (J : ∀ i, L i → Type) [∀ i l, Fintype (J i l)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Lengths (L : Option T → Type) := L none × (∀ i, L (some i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def chosen (a : Lengths L) : ∀ i, L i
  | none => a.1
  | some i => a.2 i
variable (R : ℕ) (copies : ∀ i, L none → L (some i) → ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mult (a : Lengths L) : Option T → ℕ
  | none => R
  | some i => copies i a.1 (a.2 i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Index (a : Lengths L) := Σ i, Fin (mult R copies a i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Slot (a : Lengths L) (k : Index R copies a) := J k.1 (chosen a k.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Draw (S : Option T → Type) := Σ a : Lengths L, (∀ k : Index R copies a, S k.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Fits (N : T → L none → ℕ) (H : ℕ) : Prop where
  full : ∀ b, R * Fintype.card (J none b) + ∑ i, N i b = H
  exactCopies : ∀ i b l, copies i b l * Fintype.card (J (some i) l) = N i b
variable {J R copies} {N : T → L none → ℕ} {H : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem by_kind {E : Type} [AddCommMonoid E] (a : Lengths L) (f : Option T → E) :
    (∑ k : Index R copies a, f k.1) =
      R • f none + ∑ i, copies i a.1 (a.2 i) • f (some i) := by
  unfold Index
  rw [Fintype.sum_sigma]
  change (∑ i, ∑ _ : Fin (mult R copies a i), f i) = _
  simp only [sum_const,card_univ,Fintype.card_fin,Fintype.sum_option]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_positions (hf : Fits J R copies N H) (a : Lengths L) :
    Fintype.card (Σ k, Slot J R copies a k) = H := by
  rw [Fintype.card_sigma]
  refine (by_kind (R := R) (copies := copies) a (fun i => Fintype.card (J i (chosen a i)))).trans ?_
  change R • Fintype.card (J none a.1) +
    (∑ i, copies i a.1 (a.2 i) • Fintype.card (J (some i) (a.2 i))) = _
  simp only [smul_eq_mul,hf.exactCopies]
  exact hf.full a.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem layout (hf : Fits J R copies N (Fintype.card Z)) :
    ∀ a : Lengths L, Nonempty (Z ≃ (Σ k, Slot J R copies a k)) :=
  fun a => ⟨Fintype.equivOfCardEq (total_positions hf a).symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def average (σ : ∀ i, L i → Law (S i))
    (μ : ∀ i l, S i → Law (J i l → P)) (f : P → ℝ) (i : Option T) (l : L i) :=
  ((σ i l).bind (μ i l)).mean (fun t => (∑ j, f (t j)) / Fintype.card (J i l))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_mean (hf : Fits J R copies N H)
    (hJ : ∀ i l, 0 < Fintype.card (J i l)) (σ : ∀ i, L i → Law (S i))
    (μ : ∀ i l, S i → Law (J i l → P)) (f : P → ℝ) (a : Lengths L) :
    (∑ k : Index R copies a,
      ((σ k.1 (chosen a k.1)).bind (μ k.1 (chosen a k.1))).mean (fun t => ∑ j, f (t j))) =
    (R:ℝ) * (Fintype.card (J none a.1) * average σ μ f none a.1) +
      ∑ i, N i a.1 * average σ μ f (some i) (a.2 i) := by
  have eq (i : Option T) (l : L i) :
      ((σ i l).bind (μ i l)).mean (fun t => ∑ j, f (t j)) =
        (Fintype.card (J i l) : ℝ) * average σ μ f i l := by
    have h : (Fintype.card (J i l) : ℝ) ≠ 0 := by exact_mod_cast (hJ i l).ne'
    unfold average
    rw [← Law.mul_mean]
    simp_rw [mul_div_cancel₀ _ h]
  refine (by_kind (R := R) (copies := copies) a (fun i =>
    ((σ i (chosen a i)).bind (μ i (chosen a i))).mean (fun t => ∑ j, f (t j)))).trans ?_
  simp only [nsmul_eq_mul, eq]
  refine congrArg₂ (· + ·) rfl ?_
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,← Nat.cast_mul]
  exact congrArg (fun q : ℕ => (q : ℝ) * average σ μ f (some i) (a.2 i))
    (hf.exactCopies i a.1 (a.2 i))
variable (J)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def binary (l : L none) := (Fintype.card (J none l) : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lengths (π : ∀ i, Law (L i)) (hJ : ∀ i l, 0 < Fintype.card (J i l)) : Law (Lengths L) :=
  ((π none).unbias (binary J) (fun l => Nat.cast_pos.mpr (hJ none l))).paired
    (Law.product fun i => π (some i))
variable {J}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_lengths (hf : Fits J R copies N H)
    (hJ : ∀ i l, 0 < Fintype.card (J i l)) (π : ∀ i, Law (L i))
    (σ : ∀ i, L i → Law (S i)) (μ : ∀ i l, S i → Law (J i l → P))
    (f : P → ℝ) {p ε : ℝ} (h : ∀ i, |(π i).mean (average σ μ f i) - p| ≤ ε) :
    |(lengths J π hJ).mean (fun a =>
      ∑ k : Index R copies a, ((σ k.1 (chosen a k.1)).bind (μ k.1 (chosen a k.1))).mean
        (fun t => ∑ j, f (t j))) - p * H| ≤ ε * H := by
  simp_rw [total_mean hf hJ σ μ f]
  apply Law.type_error (π none) (fun i => π (some i)) (binary J)
    (fun l => Nat.cast_pos.mpr (hJ none l)) (Nat.cast_nonneg R)
    (fun i b => (N i b : ℝ)) (fun _ _ => by positivity)
    _ (average σ μ f none) (fun i => average σ μ f (some i)) (h none) (fun i => h (some i))
  intro b
  unfold binary
  exact_mod_cast hf.full b
end
end Bounty.Regular82.Selection.Spec
end SourceSmallSpecLayout
section SourceSelectBundle
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Law
variable {J X : Type} {I : J → Type} [Fintype J] [∀ i, Fintype (I i)] [Fintype X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bundling (μ : ∀ i, Law (I i → X)) : Law ((Σ i, I i) → X) where
  wt z := ∏ i, (μ i).wt (fun j => z ⟨i,j⟩)
  nonneg z := prod_nonneg fun i _ => (μ i).nonneg _
  total := by
    apply Eq.trans _ (product μ).total
    exact Fintype.sum_equiv (Equiv.piCurry (fun i (_ : I i) => X))
      _ _ (fun _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bundling_wt (μ : ∀ i, Law (I i → X)) (z : (Σ i, I i) → X) :
    (bundling μ).wt z = ∏ i, (μ i).wt (fun j => z ⟨i,j⟩) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bundling_density (μ ν : ∀ i, Law (I i → X)) (C : J → ℝ)
    (h : ∀ i x, (μ i).wt x ≤ C i * (ν i).wt x) (z : (Σ i, I i) → X) :
    (bundling μ).wt z ≤ (∏ i, C i) * (bundling ν).wt z := by
  rw [bundling_wt,bundling_wt,←prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => (μ i).nonneg _) (fun i _ => h i _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bundling_product (ν : Law X) (z : (Σ i, I i) → X) :
    (bundling (I := I) (fun i => product (fun _ : I i => ν))).wt z =
      (∏ j, ν.wt (z j)) := by
  simp only [bundling_wt,product,Fintype.prod_sigma]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bundling_density_flat (μ : ∀ i, Law (I i → X)) (ν : Law X) (C : J → ℝ)
    (h : ∀ i x, (μ i).wt x ≤ C i * (product (fun _ : I i => ν)).wt x)
    (z : (Σ i, I i) → X) :
    (bundling μ).wt z ≤ (∏ i, C i) * (∏ j, ν.wt (z j)) := by
  rw [←bundling_product ν z]
  exact bundling_density μ _ C h z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bundling_mean (μ : ∀ i, Law (I i → X)) (f : ((Σ i, I i) → X) → ℝ) :
    (bundling μ).mean f =
      (product μ).mean (fun x => f (fun ij => x ij.1 ij.2)) := by
  exact Fintype.sum_equiv (Equiv.piCurry (fun i (_ : I i) => X)) _ _ (fun _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bundling_bind {A : J → Type} [∀ i, Fintype (A i)]
    (π : ∀ i, Law (A i)) (μ : ∀ i, A i → Law (I i → X)) (z : (Σ i, I i) → X) :
    ((product π).bind (fun x => bundling (fun i => μ i (x i)))).wt z =
      (bundling (fun i => (π i).bind (μ i))).wt z := by
  simp only [bind,mean,product,bundling_wt,← prod_mul_distrib]
  rw [Fintype.prod_sum (fun i s => (π i).wt s * (μ i s).wt (fun j => z ⟨i,j⟩))]
end Law
end
end Selection
end Bounty.Regular82
end SourceSelectBundle
section SourceSelectRelabel
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Law
variable {J Z X : Type} [Fintype (J → X)] [Fintype (Z → X)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def relabel (e : Z ≃ J) (μ : Law (J → X)) : Law (Z → X) where
  wt t := μ.wt (t ∘ e.symm)
  nonneg _ := μ.nonneg _
  total := by
    apply Eq.trans _ μ.total
    exact Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl X)) _ _ (fun _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relabel_wt (e : Z ≃ J) (μ : Law (J → X)) (t : Z → X) :
    (μ.relabel e).wt t = μ.wt (t ∘ e.symm) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relabel_density (e : Z ≃ J) (μ ν : Law (J → X)) {C : ℝ}
    (h : ∀ t, μ.wt t ≤ C * ν.wt t) (t : Z → X) :
    (μ.relabel e).wt t ≤ C * (ν.relabel e).wt t := h _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relabel_flat [Fintype J] [Fintype Z] [Fintype X]
    (e : Z ≃ J) (μ : Law (J → X)) (ν : Law X) {C : ℝ}
    (h : ∀ s, μ.wt s ≤ C * ∏ j, ν.wt (s j)) (t : Z → X) :
    (μ.relabel e).wt t ≤ C * ∏ z, ν.wt (t z) := by
  have he : (∏ j, ν.wt ((t ∘ e.symm) j)) = ∏ z, ν.wt (t z) :=
    Fintype.prod_equiv e.symm _ _ (fun _ => rfl)
  exact (h _).trans (by rw [he])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relabel_bind {S : Type} [Fintype S] (e : Z ≃ J) (π : Law S)
    (μ : S → Law (J → X)) (t : Z → X) :
    ((π.bind μ).relabel e).wt t = (π.bind (fun s => (μ s).relabel e)).wt t := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relabel_mean (e : Z ≃ J) (μ : Law (J → X)) (f : (Z → X) → ℝ) :
    (μ.relabel e).mean f = μ.mean (fun t => f (t ∘ e)) := by
  apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl X))
  intro t
  change μ.wt (t ∘ e.symm) * f t = μ.wt (t ∘ e.symm) * f ((t ∘ e.symm) ∘ e)
  simp [Function.comp_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relabel_terminal {M : Type} (e : Z ≃ J) (base ν : Law (J → X))
    (forbidden : Set X) (bit : M → X → ℝ) (w : M → Z → ℝ) {C : ℝ}
    (density : ∀ t, ν.wt t ≤ C * base.wt t)
    (support : ∀ t, 0 < ν.wt t → 0 < base.wt t ∧ Function.Injective t ∧
      (∀ j, t j ∉ forbidden) ∧ ∀ i j, bit i (t j) = w i (e.symm j)) :
    (∀ t, (ν.relabel e).wt t ≤ C * (base.relabel e).wt t) ∧
    ∀ t, 0 < (ν.relabel e).wt t → 0 < (base.relabel e).wt t ∧ Function.Injective t ∧
      (∀ z, t z ∉ forbidden) ∧ ∀ i z, bit i (t z) = w i z := by
  refine ⟨relabel_density e ν base density,?_⟩
  intro t ht
  obtain ⟨hb,hi,hf,hw⟩ := support (t ∘ e.symm) ht
  refine ⟨hb,?_,fun z => ?_,fun i z => ?_⟩
  · intro z z' h
    exact e.injective (hi (a₁ := e z) (a₂ := e z') (by simp [h]))
  · simpa using hf (e z)
  · simpa using hw i (e z)
end Law
end
end Selection
end Bounty.Regular82
end SourceSelectRelabel
