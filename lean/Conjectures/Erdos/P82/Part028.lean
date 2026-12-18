import Conjectures.Erdos.P82.Part027

section SourceSmallSpecCore
namespace Bounty.Regular82.Selection.Law
open Finset
open scoped Classical
noncomputable section
variable {I P Z Y : Type} [Fintype I] [Fintype P] [Fintype Z] [Fintype Y]
  {A J : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (J i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem has_atom (μ : Law P) : ∃ x, 0 < μ.wt x := by
  by_contra! h
  have hh := sum_nonpos (s := univ) (fun x _ => h x)
  rw [μ.total] at hh
  norm_num at hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def atom (μ : Law P) := (has_atom μ).choose
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atom_pos (μ : Law P) : 0 < μ.wt μ.atom := (has_atom μ).choose_spec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_pos (π : ∀ i, Law (A i)) {s : ∀ i, A i}
    (h : 0 < (product π).wt s) (i : I) : 0 < (π i).wt (s i) := by
  refine lt_of_le_of_ne ((π i).nonneg _) (fun he => ?_)
  exact h.ne' (prod_eq_zero (mem_univ i) he.symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def jointSigma (π : Law I) (σ : ∀ i, Law (A i)) : Law (Σ i, A i) where
  wt z := π.wt z.1 * (σ z.1).wt z.2
  nonneg _ := mul_nonneg (π.nonneg _) ((σ _).nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ π.total
    refine sum_congr rfl fun i _ => ?_
    change (∑ y, π.wt i * (σ i).wt y) = π.wt i
    rw [← mul_sum, (σ i).total, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_jointSigma (π : Law I) (σ : ∀ i, Law (A i)) (f : (Σ i, A i) → ℝ) :
    (π.jointSigma σ).mean f = π.mean (fun i => (σ i).mean (fun s => f ⟨i,s⟩)) := by
  simp only [mean,jointSigma,Fintype.sum_sigma,mul_sum,mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_sigma {V : Type} (π : Law I) (σ : ∀ i, Law (A i))
    (base : (Σ i, A i) → Law Y) (refLaw : Law Y)
    (G : (Σ i, A i) → Prop) (score : V → Y → ℝ)
    {ε H p C : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 2) (hH : 0 < H) (hc : 0 ≤ C)
    (rare : ∀ i, (σ i).prob (fun s => ¬G ⟨i,s⟩) ≤ ε / 4)
    (hd : ∀ i t, ((σ i).bind (fun s => base ⟨i,s⟩)).wt t ≤ C * refLaw.wt t)
    (range : ∀ v t, score v t ∈ Set.Icc 0 H)
    (close : ∀ v, |π.mean (fun i =>
      ((σ i).bind (fun s => base ⟨i,s⟩)).mean (score v)) - p * H| ≤ ε / 2 * H) :
    ∃ ψ : Law (Σ i, A i),
      (∀ z, 0 < ψ.wt z → G z ∧ 0 < π.wt z.1 ∧ 0 < (σ z.1).wt z.2) ∧
      (∀ t, (ψ.bind base).wt t ≤ 2 * C * refLaw.wt t) ∧
      (∀ v, |(ψ.bind base).mean (score v) - p * H| ≤ ε * H) := by
  have hr : 1 - (π.jointSigma σ).prob G ≤ ε / 4 := by
    rw [← prob_not,prob,mean_jointSigma]
    exact π.mean_le rare
  have hden (t : Y) : ((π.jointSigma σ).bind base).wt t ≤ C * refLaw.wt t := by
    change (π.jointSigma σ).mean (fun z => (base z).wt t) ≤ _
    rw [mean_jointSigma]
    exact π.mean_le (fun i => hd i t)
  have hm (v : V) : |((π.jointSigma σ).bind base).mean (score v) - p * H| ≤ ε / 2 * H := by
    rw [mean_bind,mean_jointSigma]
    simpa only [mean_bind] using close v
  obtain ⟨h,h₁,h₂⟩ := specification_bounds _ _ _ _ _ he hH hc (by linarith) hr hden range hm
  refine ⟨(π.jointSigma σ).given G h,?_,h₁,h₂⟩
  intro z hz
  have hg : G z := by
    by_contra hh
    simp [given,hh] at hz
  have hx : 0 < π.wt z.1 * (σ z.1).wt z.2 := by
    change 0 < (if G z then (π.jointSigma σ).wt z else 0) / (π.jointSigma σ).prob G at hz
    rw [ite_eq_left hg, lt_div_iff₀ h, zero_mul] at hz
    exact hz
  exact ⟨hg,pos_of_mul_pos_left hx ((σ z.1).nonneg z.2),
    pos_of_mul_pos_right hx (π.nonneg z.1)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def packets (e : Z ≃ (Σ i, J i)) (μ : ∀ i, Law (J i → P)) : Law (Z → P) :=
  (bundling μ).relabel e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packets_pos (e : Z ≃ (Σ i, J i)) (μ : ∀ i, Law (J i → P)) {t : Z → P}
    (h : 0 < (packets e μ).wt t) (i : I) :
    0 < (μ i).wt (fun j => t (e.symm ⟨i,j⟩)) :=
  packet_pos μ (s := fun i j => t (e.symm ⟨i,j⟩)) h i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_density (e : Z ≃ (Σ i, J i))
    (σ : ∀ i, Law (A i)) (μ : ∀ i, A i → Law (J i → P)) (ν : Law P) (C : I → ℝ)
    (hd : ∀ i t, ((σ i).bind (μ i)).wt t ≤ C i * (product (fun _ : J i => ν)).wt t)
    (t : Z → P) :
    ((product σ).bind (fun a => packets e (fun i => μ i (a i)))).wt t ≤
      (∏ i, C i) * (product (fun _ : Z => ν)).wt t := by
  unfold packets
  rw [← relabel_bind]
  apply relabel_flat e _ ν
  intro s
  rw [bundling_bind]
  exact bundling_density_flat _ _ C hd s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packets_sum (e : Z ≃ (Σ i, J i)) (μ : ∀ i, Law (J i → P)) (f : P → ℝ) :
    (packets e μ).mean (fun t => ∑ z, f (t z)) =
      ∑ i, (μ i).mean (fun y => ∑ j, f (y j)) := by
  rw [packets,relabel_mean,bundling_mean]
  have h (t : ∀ i, J i → P) :
      (∑ z, f (t (e z).1 (e z).2)) = ∑ i, ∑ j, f (t i j) := by
    exact (Fintype.sum_equiv e _ (fun ij => f (t ij.1 ij.2)) (fun _ => rfl)).trans
      (Fintype.sum_sigma _)
  simp only [Function.comp_apply,h]
  rw [mean_sum (product μ) univ (fun i t => ∑ j, f (t i j))]
  exact sum_congr rfl fun i _ => marginal μ i (fun y => ∑ j, f (y j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_mean (e : Z ≃ (Σ i, J i)) (σ : ∀ i, Law (A i))
    (μ : ∀ i, A i → Law (J i → P)) (f : P → ℝ) :
    ((product σ).bind (fun a => packets e (fun i => μ i (a i)))).mean (fun t => ∑ z, f (t z)) =
      ∑ i, ((σ i).bind (μ i)).mean (fun t => ∑ j, f (t j)) := by
  rw [mean_bind]
  simp only [packets_sum]
  rw [mean_sum (product σ) univ (fun i a => (μ i (a i)).mean (fun t => ∑ j, f (t j)))]
  exact sum_congr rfl fun i _ => (marginal σ i
    (fun a => (μ i a).mean (fun t => ∑ j, f (t j)))).trans (mean_bind _ _ _).symm
end
end Bounty.Regular82.Selection.Law
end SourceSmallSpecCore
section SourceSmallSpecFixed
namespace Bounty.Regular82.Selection.Spec
open Finset
open scoped Classical
noncomputable section
variable {X P M Q Z I U : Type} [Fintype X] [Fintype P] [Fintype Z] [Fintype I] [Fintype U]
  {J A : I → Type} [∀ i, Fintype (J i)] [∀ i, Fintype (A i)]
  {adj : X → P → Prop} {block : X → M} {tag : P → Q}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Fixed (adj : X → P → Prop) (block : X → M) (tag : P → Q) (ν : Law (U → P)) : Prop :=
  ∀ y z, 0 < ν.wt y → 0 < ν.wt z →
    Record.count adj univ y = Record.count adj univ z ∧
    ∀ j, Record.score adj block (y j) = Record.score adj block (z j) ∧ tag (y j) = tag (z j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_eq (adj : X → P → Prop) (t : Z → P) (x : X) :
    (Record.count adj univ t x).val = ∑ z, if adj x (t z) then 1 else 0 := by
  simp only [Record.count,card_filter]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_packets (adj : X → P → Prop) (e : Z ≃ (Σ i, J i)) (t : Z → P) (x : X) :
    (Record.count adj univ t x).val = ∑ i,
      (Record.count adj univ (fun j => t (e.symm ⟨i,j⟩)) x).val := by
  simp only [count_eq]
  exact (Fintype.sum_equiv e _ (fun ij => if adj x (t (e.symm ij)) then 1 else 0)
    (fun z => by simp)).trans (Fintype.sum_sigma _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_packets (e : Z ≃ (Σ i, J i)) (μ : ∀ i, Law (J i → P))
    (hf : ∀ i, Fixed adj block tag (μ i)) : Fixed adj block tag (Law.packets e μ) := by
  intro t u ht hu
  have h (i : I) := hf i _ _ (Law.packets_pos e μ ht i) (Law.packets_pos e μ hu i)
  constructor
  · funext x
    apply Fin.ext
    rw [sum_packets adj e, sum_packets adj e]
    exact sum_congr rfl fun i _ => congrArg Fin.val (congrFun (h i).1 x)
  · intro z
    simpa using (h (e z).1).2 (e z).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def labels (tag : P → Q) (ν : Law (U → P)) : Finset Q :=
  (univ.image fun j => tag (ν.atom j)).filter
    (fun q => ∀ t, 0 < ν.wt t → ∃ j, tag (t j) = q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def repeated (tag : P → Q) (ν : Law (U → P)) : Prop :=
  ∀ t, 0 < ν.wt t → ¬ Function.Injective (fun j => tag (t j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem label_mem {ν : Law (U → P)} (h : Fixed adj block tag ν)
    {t : U → P} (ht : 0 < ν.wt t) (j : U) : tag (t j) ∈ labels tag ν := by
  refine mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_univ _,?_⟩,?_⟩
  · exact ((h _ _ ν.atom_pos ht).2 j).2
  · exact fun y hy => ⟨j,((h _ _ hy ht).2 j).2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem injective_of_good {ν : Law (U → P)} (h : Fixed adj block tag ν)
    (hn : ¬ repeated tag ν) {t : U → P} (ht : 0 < ν.wt t) :
    Function.Injective (fun j => tag (t j)) := by
  by_contra hh
  apply hn
  intro y hy
  have he : (fun j => tag (y j)) = (fun j => tag (t j)) :=
    funext fun j => ((h _ _ hy ht).2 j).2
  rwa [he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Clean (tag : P → Q) (μ : ∀ i, A i → Law (J i → P)) (s : ∀ i, A i) : Prop :=
  ¬ ((∃ i, repeated tag (μ i (s i))) ∨ (∃ i j,
    Law.cross (fun i v => labels tag (μ i v)) i j s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_tags (e : Z ≃ (Σ i, J i)) (μ : ∀ i, A i → Law (J i → P))
    {s : ∀ i, A i} (hf : ∀ i, Fixed adj block tag (μ i (s i))) (hc : Clean tag μ s)
    {t : Z → P} (ht : 0 < (Law.packets e (fun i => μ i (s i))).wt t) :
    Function.Injective (fun z => tag (t z)) := by
  let y : ∀ i, J i → P := fun i j => t (e.symm ⟨i,j⟩)
  have hy (i : I) : 0 < (μ i (s i)).wt (y i) := Law.packets_pos e _ ht i
  have h : Function.Injective (fun k : Σ i, J i => tag (y k.1 k.2)) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    change tag (y i j) = tag (y i' j') at he
    by_cases hi : i = i'
    · subst i'
      have hn : ¬ repeated tag (μ i (s i)) := fun h => hc (.inl ⟨i,h⟩)
      exact congrArg (Sigma.mk i) (injective_of_good (hf i) hn (hy i) he)
    · have hm := label_mem (hf i) (hy i) j
      have hm' := label_mem (hf i') (hy i') j'
      exact (hc (.inr ⟨i,i',hi,_,hm,he.symm ▸ hm'⟩)).elim
  intro z z' he
  exact e.injective (h (a₁ := e z) (a₂ := e z') (by simpa [y] using he))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rare_tags (σ : ∀ i, Law (A i)) (μ : ∀ i, A i → Law (J i → P))
    (need : Prop) {a b L ε : ℝ} (hε : 0 ≤ ε) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (within : ∀ i, (σ i).prob (fun s => repeated tag (μ i s)) ≤ a)
    (single : ∀ i q, (σ i).prob (fun s => ∀ t, 0 < (μ i s).wt t →
      ∃ j, tag (t j) = q) ≤ b)
    (size : ∀ i, (Fintype.card (J i) : ℝ) ≤ L)
    (margin : need → Fintype.card I * a + Fintype.card I * (Fintype.card I * (L * b)) ≤ ε/4) :
    (Law.product σ).prob (fun s => ¬(need → Clean tag μ s)) ≤ ε/4 := by
  by_cases h : need
  · simp only [h,true_implies,Clean,not_not]
    refine (Law.repetition_bound σ (fun i s => labels tag (μ i s))
      (fun i s => repeated tag (μ i s)) hb hL within ?_ ?_).trans (margin h)
    · intro i q
      exact ((σ i).prob_mono (fun _ hm => (mem_filter.mp hm).2)).trans (single i q)
    · intro i s
      refine le_trans ?_ (size i)
      exact Nat.cast_le.mpr ((card_filter_le _ _).trans (card_image_le.trans (card_univ.le)))
  · simp [h,Law.prob,Law.mean]
    positivity
end
end Bounty.Regular82.Selection.Spec
end SourceSmallSpecFixed
section SourceSmallSpecLaw
namespace Bounty.Regular82.Selection.Spec
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Margin (need : Prop) (H : ℕ) (C hit rep ε κ η : ℝ) : Prop where
  size : 0 < H
  density : 1 ≤ C
  hit_nonneg : 0 ≤ hit
  repeat_nonneg : 0 ≤ rep
  lower : 0 ≤ ε
  upper : ε ≤ 2
  mean : 3 * κ + η ≤ ε / 2
  reject : need → H * rep + H * (H * (H * hit)) ≤ ε / 4
variable {T X M Q P Z Y : Type} [Fintype T] [Fintype X] [Fintype P] [Nonempty P] [Fintype Z]
  {L S : Option T → Type} [∀ i, Fintype (L i)] [∀ i, Fintype (S i)]
  {J : ∀ i, L i → Type} [∀ i l, Fintype (J i l)]
  {R : ℕ} {copies : ∀ i, L none → L (some i) → ℕ} {N : T → L none → ℕ}
  {d pri : Option T → ℕ} {δ : Option T → ℝ} {D κ C hit rep ε p η : ℝ}
  {adj : X → P → Prop} {block : X → M} {tag : P → Q} {need : Prop}
  (π : ∀ i, Law (L i)) (σ : ∀ i, L i → Law (S i)) (μ : ∀ i l, S i → Law (J i l → P))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def indexDecidable (a : Lengths L) : DecidableEq (Index R copies a) :=
  fun _ _ => Classical.propDecidable _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def packets (u : Draw R copies S) (k : Index R copies u.1) : Law (Slot J R copies u.1 k → P) :=
  μ k.1 (chosen u.1 k.1) (u.2 k)
variable (e : ∀ a, Z ≃ (Σ k, Slot J R copies a k))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def base (u : Draw R copies S) : Law (Z → P) := Law.packets (e u.1) (packets μ u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Valid (u : Draw R copies S) : Prop :=
  ∀ k, 0 < (σ k.1 (chosen u.1 k.1)).wt (u.2 k)
variable (h : ∀ i, OnePacket adj block tag (d i) (pri i) (δ i) D κ C hit rep (π i) (σ i) (μ i))
  (hf : Fits J R copies N (Fintype.card Z))
  (hw : ∀ a, Fintype.card (Index R copies a) ≤ Fintype.card Z ∧
      ∀ k, 0 < Fintype.card (Slot J R copies a k) ∧
        Fintype.card (Slot J R copies a k) ≤ Fintype.card Z)
  (hm : Margin need (Fintype.card Z) C hit rep ε κ η)
include h hw hm in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conditional_density (a : Lengths L) (t : Z → P) :
    letI := indexDecidable (R := R) (copies := copies) a
    ((Law.product (fun k : Index R copies a => σ k.1 (chosen a k.1))).bind
      (fun s => base μ e ⟨a,s⟩)).wt t ≤
      C ^ Fintype.card Z * (Packet.productLaw Z P).wt t := by
  letI := indexDecidable (R := R) (copies := copies) a
  refine (Law.packet_density (e a) (fun k => σ k.1 (chosen a k.1))
    (fun k => μ k.1 (chosen a k.1)) (Law.uniform P) (fun _ => C)
    (fun k => (h k.1).density _) t).trans ?_
  rw [prod_const,card_univ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm.density (hw a).1)
    ((Packet.productLaw Z P).nonneg _)
include h hw hm in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conditional_reject (a : Lengths L) :
    letI := indexDecidable (R := R) (copies := copies) a
    (Law.product (fun k : Index R copies a => σ k.1 (chosen a k.1))).prob
      (fun s => ¬(need → Clean tag (fun k => μ k.1 (chosen a k.1)) s)) ≤ ε / 4 := by
  letI := indexDecidable (R := R) (copies := copies) a
  refine rare_tags _ _ need (a := rep) (L := Fintype.card Z) hm.lower hm.hit_nonneg
    (by positivity) (fun k => (h k.1).repeats _) (fun k => (h k.1).single _)
    (fun k => Nat.cast_le.mpr ((hw a).2 k).2) ?_
  intro hn
  apply le_trans _ (hm.reject hn)
  have hi := (hw a).1
  have hr := hm.repeat_nonneg
  have hh := hm.hit_nonneg
  gcongr
include h hf hm in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem score_lengths (hJ : ∀ i l, 0 < Fintype.card (J i l))
    (f : P → ℝ) (hr : ∀ a, f a ∈ Set.Icc 0 1) (hc : |(Law.uniform P).mean f - p| ≤ η) :
    letI := indexDecidable (R := R) (copies := copies)
    |(lengths J π hJ).mean (fun a =>
      ((Law.product (fun k : Index R copies a => σ k.1 (chosen a k.1))).bind
        (fun s => base μ e ⟨a,s⟩)).mean (fun t => ∑ z, f (t z))) - p * Fintype.card Z| ≤
      ε / 2 * Fintype.card Z := by
  letI := indexDecidable (R := R) (copies := copies)
  have he (a : Lengths L) :
      ((Law.product (fun k : Index R copies a => σ k.1 (chosen a k.1))).bind
        (fun s => base μ e ⟨a,s⟩)).mean (fun t => ∑ z, f (t z)) =
      ∑ k : Index R copies a, ((σ k.1 (chosen a k.1)).bind (μ k.1 (chosen a k.1))).mean
        (fun t => ∑ j, f (t j)) :=
    Law.packet_mean (e a) (fun k => σ k.1 (chosen a k.1))
      (fun k => μ k.1 (chosen a k.1)) f
  simp_rw [he]
  apply mean_lengths hf hJ π σ μ f
  intro i
  exact (abs_sub_le _ ((Law.uniform P).mean f) _).trans
    ((add_le_add ((h i).mean f hr) hc).trans hm.mean)
include h hf hw hm in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem draw_group (hd : ∀ i, 0 < d i)
    (f : Y → P → ℝ) (hr : ∀ y a, f y a ∈ Set.Icc 0 1)
    (hc : ∀ y, |(Law.uniform P).mean (f y) - p| ≤ η) :
    letI := indexDecidable (R := R) (copies := copies)
    ∃ ψ : Law (Draw R copies S),
      (∀ u, 0 < ψ.wt u → Valid σ u ∧ Fixed adj block tag (base μ e u) ∧
        (need → ∀ t, 0 < (base μ e u).wt t → Function.Injective (tag ∘ t))) ∧
      (∀ t, (ψ.bind (base μ e)).wt t ≤
        2 * C ^ Fintype.card Z * (Packet.productLaw Z P).wt t) ∧
      ∀ y, |(ψ.bind (base μ e)).mean (fun t => ∑ z, f y (t z)) - p * Fintype.card Z| ≤
        ε * Fintype.card Z := by
  letI := indexDecidable (R := R) (copies := copies)
  have hJ (i) (l) : 0 < Fintype.card (J i l) := (hd i).trans_le ((h i).length l).1
  let σ' := fun (a : Lengths L) (k : Index R copies a) => σ k.1 (chosen a k.1)
  let μ' := fun (a : Lengths L) (k : Index R copies a) => μ k.1 (chosen a k.1)
  have cr := hm.density
  have hs (y : Y) (t : Z → P) : (∑ z, f y (t z)) ∈ Set.Icc 0 (Fintype.card Z : ℝ) := by
    refine ⟨sum_nonneg fun z _ => (hr y _).1,?_⟩
    simpa using sum_le_sum (s := univ) (fun z _ => (hr y (t z)).2)
  obtain ⟨ψ,hψ,hden,hmean⟩ := Law.group_sigma (lengths J π hJ) (fun a => Law.product (σ' a))
    (base μ e) (Packet.productLaw Z P) (fun u => need → Clean tag (μ' u.1) u.2)
    (fun y t => ∑ z, f y (t z)) (p := p) (C := C ^ Fintype.card Z)
    hm.lower hm.upper (Nat.cast_pos.mpr hm.size) (by positivity)
    (conditional_reject π σ μ h hw hm) (conditional_density π σ μ e h hw hm) hs
    (fun y => score_lengths π σ μ e h hf hm hJ (f y) (hr y) (hc y))
  refine ⟨ψ,?_,hden,hmean⟩
  intro u hu
  obtain ⟨hg,_,hv⟩ := hψ u hu
  have hv' : Valid σ u := Law.packet_pos (σ' u.1) hv
  have hfix (k : Index R copies u.1) : Fixed adj block tag (packets μ u k) :=
    (h k.1).fixed _ _ (hv' k)
  exact ⟨hv',fixed_packets (e u.1) _ hfix,
    fun hn _ ht => clean_tags (e u.1) (μ' u.1) hfix (hg hn) ht⟩
end
end Bounty.Regular82.Selection.Spec
end SourceSmallSpecLaw
section SourceScheduleTail
namespace Bounty.Regular82.Schedule
open Finset Real Selection
open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem markov (μ : Law X) (f : X → ℝ) (E : X → Prop) (c : ℝ)
    (hf : ∀ x, 0 ≤ f x) (he : ∀ x, E x → c ≤ f x) :
    μ.prob E * c ≤ μ.mean f := by
  unfold Law.prob
  rw [← μ.mean_mul]
  apply μ.mean_mono
  intro x
  by_cases h : E x
  · simpa [h] using he x h
  · simpa [h] using hf x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_potential (μ : Law X) (f : I → X → ℝ) (b : I → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (hm : ∀ i, μ.mean (f i) ≤ 13 * b i)
    (hp : 0 < ∑ i, b i) :
    1 - 13 / 1000 ≤ μ.prob (fun x => ∑ i, f i x ≤ 1000 * ∑ i, b i) := by
  let E := fun x => ∑ i, f i x ≤ 1000 * ∑ i, b i
  have h := markov μ (fun x => ∑ i, f i x) (fun x => ¬E x)
    (1000 * ∑ i, b i) (fun x => sum_nonneg fun i _ => hf i x)
    (fun _ hx => le_of_not_ge hx)
  rw [μ.prob_not, μ.mean_sum univ f] at h
  have hsum := sum_le_sum (s := univ) (fun i _ => hm i)
  rw [← mul_sum] at hsum
  change 1 - 13 / 1000 ≤ μ.prob E
  apply le_of_mul_le_mul_right _ hp
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponential_coordinate (μ : Law X) (f : X → ℝ)
    (hb : ∀ x, |f x| ≤ 1) (hm : μ.mean f = 0) {t : ℝ} (ht : |t| ≤ 1) :
    μ.mean (fun x => exp (t * f x)) ≤ exp (t^2) := by
  calc
    _ ≤ μ.mean (fun x => (1+t^2) + t*f x) := by
      apply μ.mean_mono
      intro x
      have ha : |t * f x| ≤ |t| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hb x)
      have hs : (t*f x)^2 ≤ t^2 := by nlinarith [sq_abs (t*f x), sq_abs t, abs_nonneg (t*f x)]
      have h := (abs_le.mp (abs_exp_sub_one_sub_id_le (ha.trans ht))).2
      linarith
    _ ≤ _ := by
      rw [μ.mean_add, μ.mean_const, μ.mul_mean, hm]
      linarith [add_one_le_exp (t^2)]
variable {A : I → Type} [∀ i, Fintype (A i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponential_sum (w : ∀ i, Law (A i)) (f : ∀ i, A i → ℝ)
    (hb : ∀ i x, |f i x| ≤ 1) (hm : ∀ i, (w i).mean (f i) = 0)
    {t : ℝ} (ht : |t| ≤ 1) :
    (Law.product w).mean (fun x => exp (t * ∑ i, f i (x i))) ≤
      exp (Fintype.card I * t^2) := by
  calc
    _ = ∏ i, (w i).mean (fun x => exp (t * f i x)) := by
      simp only [Law.mean, Law.product, mul_sum, Real.exp_sum, ← prod_mul_distrib]
      exact (Fintype.prod_sum (fun i x => (w i).wt x * exp (t * f i x))).symm
    _ ≤ ∏ _ : I, exp (t^2) := prod_le_prod₀
      (fun i _ => (w i).mean_nonneg fun _ => (exp_pos _).le)
      (fun i _ => exponential_coordinate _ _ (hb i) (hm i) ht)
    _ = _ := by simp [Real.exp_nat_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_tail (w : ∀ i, Law (A i)) (f : ∀ i, A i → ℝ)
    (hb : ∀ i x, |f i x| ≤ 1) (hm : ∀ i, (w i).mean (f i) = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (u : ℝ) :
    (Law.product w).prob (fun x => u ≤ |∑ i, f i (x i)|) ≤
      2 * exp (Fintype.card I * t^2 - t*u) := by
  let μ := Law.product w
  let S := fun x : ∀ i, A i => ∑ i, f i (x i)
  have he : |t| ≤ 1 := by rwa [abs_of_nonneg ht]
  have h1 := exponential_sum w f hb hm he
  have h2 := exponential_sum w f hb hm (show |-t| ≤ 1 by simpa using he)
  rw [neg_sq] at h2
  let F := fun x => exp (t*S x) + exp (-t*S x)
  have hg : μ.mean F ≤ 2 * exp (Fintype.card I * t^2) := by
    unfold F
    rw [μ.mean_add, two_mul]
    exact add_le_add h1 h2
  have h3 (x) (hx : u ≤ |S x|) : exp (t*u) ≤ F x := by
    unfold F
    rcases le_total 0 (S x) with h|h
    · rw [abs_of_nonneg h] at hx
      exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht)).trans
        (le_add_of_nonneg_right (exp_pos _).le)
    · rw [abs_of_nonpos h] at hx
      rw [neg_mul, ← mul_neg]
      exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht)).trans
        (le_add_of_nonneg_left (exp_pos _).le)
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _)]
  exact (markov μ F _ _ (fun x => by unfold F; positivity) h3).trans hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem score_tail (w : ∀ i, Law (A i)) (f : ∀ i, A i → ℝ)
    (hb : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1) {p δ : ℝ}
    (hm : ∀ i, |(w i).mean (f i) - p| ≤ δ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (u : ℝ) :
    (Law.product w).prob (fun x =>
      u + Fintype.card I * δ ≤ |(∑ i, f i (x i)) - Fintype.card I * p|) ≤
      2 * exp (Fintype.card I * t^2 - t*u) := by
  let m := fun i => (w i).mean (f i)
  let g := fun i x => f i x - m i
  have hb' (i) (x) : |g i x| ≤ 1 := by
    have hm0 : 0 ≤ m i := (w i).mean_nonneg fun y => (hb i y).1
    have hm1 : m i ≤ 1 := (w i).mean_le fun y => (hb i y).2
    obtain ⟨h1,h2⟩ := hb i x
    unfold g
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hm' (i) : (w i).mean (g i) = 0 := by
    unfold g
    rw [Law.mean_sub, Law.mean_const]
    exact sub_self _
  have hsum : |(∑ i, m i) - Fintype.card I * p| ≤ Fintype.card I * δ := by
    have h := (abs_sum_le_sum_abs (fun i => m i - p) univ).trans
      (sum_le_sum (s := univ) (fun i _ => hm i))
    simpa [sum_sub_distrib] using h
  apply le_trans _ (centered_tail w g hb' hm' ht ht' u)
  apply Law.prob_mono
  intro x hx
  simp only [g, sum_sub_distrib]
  have h := abs_sub_le (∑ i, f i (x i)) (∑ i, m i) (Fintype.card I * p)
  linarith
end Bounty.Regular82.Schedule
end SourceScheduleTail
section SourceTagBoundRows
namespace Bounty.Regular82.TagBound
open Finset Real Selection
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] [Fintype I]
  {p δ t u : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def entry (G : SimpleGraph V) (y x : V) : ℤ :=
  if G.Adj y x then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def score (G : SimpleGraph V) (x : I → V) (s : Finset I) (y : V) : ℤ :=
  ∑ i ∈ s, entry G y (x i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tail (k : ℕ) (t u : ℝ) := 2 * exp (k * t^2 - t*u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Typical (G : SimpleGraph V) (μ : I → Law V) (p δ : ℝ) (y : V) : Prop :=
  ∀ i, |(μ i).mean (fun z => (entry G y z : ℝ)) - p| ≤ δ
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entry_range (G : SimpleGraph V) (x y : V) :
    (entry G y x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  unfold entry
  split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subset_tail (G : SimpleGraph V) (μ : I → Law V) (s : Finset I)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ δ) (y : V) (hy : Typical G μ p δ y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (u : ℝ) :
    (Law.product μ).prob (fun x =>
      u + Fintype.card I * δ < |(score G x s y : ℝ) - p * s.card|) ≤
      tail (Fintype.card I) t u := by
  let f (i : I) (z : V) : ℝ := if i ∈ s then entry G y z else p
  have hb (i : I) (z : V) : f i z ∈ Set.Icc (0 : ℝ) 1 := by
    unfold f
    split
    · exact entry_range G z y
    · exact hp
  have hm (i : I) : |(μ i).mean (f i) - p| ≤ δ := by
    by_cases h : i ∈ s
    · simpa [f,h] using hy i
    · simpa [f,h,Law.mean_const] using hd
  apply le_trans _ (Schedule.score_tail μ f hb hm ht ht' u)
  apply Law.prob_mono
  intro x hx
  have he : (∑ i, f i (x i)) - Fintype.card I * p =
      (score G x s y : ℝ) - p * s.card := by
    calc
      _ = ∑ i, (f i (x i) - p) := by simp [sum_sub_distrib]
      _ = ∑ i ∈ s, ((entry G y (x i) : ℝ) - p) := by
        rw [← sum_filter_of_ne (p := fun i => i ∈ s)
          (s := univ) (f := fun i => f i (x i) - p)]
        · simp only [filter_mem_eq_inter, univ_inter]
          exact sum_congr rfl fun i hi => by simp [f,hi]
        · intro i _ h
          by_contra h'
          simp [f,h'] at h
      _ = _ := by simp [score,sum_sub_distrib,mul_comm]
  rw [he]
  exact hx.le
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_one (G : SimpleGraph V) (x : I → V) (i : I) (y : V) :
    |(score G (Function.update x i y) univ y : ℝ) - (score G x univ y : ℝ)| ≤ 1 := by
  have h : score G (Function.update x i y) univ y = score G x univ y - entry G y (x i) := by
    unfold score
    rw [eq_sub_iff_add_eq, ← sum_erase_add _ (fun j => entry G y (x j)) (mem_univ i),
      ← sum_erase_add _ (fun j => entry G y (Function.update x i y j)) (mem_univ i)]
    simp only [Function.update_self, show entry G y y = 0 by simp [entry], add_zero]
    congr 1
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h, Int.cast_sub, sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_of_nonneg (entry_range G (x i) y).1]
  exact (entry_range G (x i) y).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_tail (G : SimpleGraph V) (μ : I → Law V)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ δ) (i : I)
    (hy : ∀ y, 0 < (μ i).wt y → Typical G μ p δ y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (u : ℝ) :
    (Law.product μ).prob (fun x =>
      u + Fintype.card I * δ + 1 < |(score G x univ (x i) : ℝ) - p * Fintype.card I|) ≤
      tail (Fintype.card I) t u := by
  rw [Law.prob, Law.resample_one μ i, Law.mean_comm]
  apply Law.mean_le_on
  intro y h
  apply le_trans _ (subset_tail G μ univ hp hd y (hy y h) ht ht' u)
  apply Law.prob_mono
  intro x hx
  rw [Function.update_self] at hx
  rw [card_univ]
  have hh := abs_sub_le (score G (Function.update x i y) univ y : ℝ)
    (score G x univ y) (p * Fintype.card I)
  linarith [change_one G x i y]
end
end Bounty.Regular82.TagBound
end SourceTagBoundRows
section SourceTagBoundOriginal
namespace Bounty.Regular82.TagBound
open Finset Selection
open scoped Classical
noncomputable section
variable {V I J S : Type} [Fintype V] [Fintype I] [Fintype J] [Fintype S]
  {p δ t u η M : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def badRow (G : SimpleGraph V) (B : J → Finset I) (p U : ℝ)
    (x : I → V) (y : V) : Prop :=
  ∃ j, U < |(score G x (B j) y : ℝ) - p * (B j).card| ∨
       U < |(score G x (B j)ᶜ y : ℝ) - p * ((B j)ᶜ).card|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure GoodOriginal (G : SimpleGraph V) (B : J → Finset I) (ν : S → Law V)
    (p U η : ℝ) (x : I → V) : Prop where
  distinct : Function.Injective x
  degree : ∀ i, |(score G x univ (x i) : ℝ) - p * Fintype.card I| ≤ U + 1
  small : ∀ s, (ν s).prob (badRow G B p U x) ≤ η
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bad_row_mean (G : SimpleGraph V) (B : J → Finset I)
    (μ : I → Law V) (ν : Law V)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ δ)
    (hy : ∀ y, 0 < ν.wt y → Typical G μ p δ y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (u : ℝ) :
    (Law.product μ).mean (fun x => ν.prob (badRow G B p (u + Fintype.card I * δ) x)) ≤
      Fintype.card J * (tail (Fintype.card I) t u + tail (Fintype.card I) t u) := by
  unfold Law.prob
  rw [Law.mean_comm]
  apply Law.mean_le_on
  intro y h
  apply Law.prob_exists_le
  intro j
  apply (Law.prob_or _ _ _).trans
  exact add_le_add (subset_tail G μ (B j) hp hd y (hy y h) ht ht' u)
    (subset_tail G μ (B j)ᶜ hp hd y (hy y h) ht ht' u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cost (k J N : ℕ) (M t u η : ℝ) :=
  k * (k * M) + k * tail k t u + N * (J * (tail k t u + tail k t u) / η)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem original (G : SimpleGraph V) (B : J → Finset I)
    (μ : I → Law V) (ν : S → Law V)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ δ)
    (hM : 0 ≤ M) (hcap : ∀ i y, (μ i).wt y ≤ M)
    (hx : ∀ i y, 0 < (μ i).wt y → Typical G μ p δ y)
    (hy : ∀ s y, 0 < (ν s).wt y → Typical G μ p δ y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (u : ℝ) (hη : 0 < η) :
    1 - cost (Fintype.card I) (Fintype.card J) (Fintype.card S) M t u η ≤
      (Law.product μ).prob (GoodOriginal G B ν p (u + Fintype.card I * δ) η) := by
  let k := Fintype.card I
  let ξ := Law.product μ
  let U := u + k * δ
  let A := fun x : I → V => ¬ Function.Injective x
  let D := fun x : I → V => ∃ i, U + 1 < |(score G x univ (x i) : ℝ) - p * k|
  let R := fun x : I → V => ∃ s, η < (ν s).prob (badRow G B p U x)
  have ha : ξ.prob A ≤ k * (k * M) :=
    Law.tag_collision μ id hM (fun i y => by simpa [Law.prob_eq] using hcap i y)
  have hd' : ξ.prob D ≤ k * tail k t u :=
    ξ.prob_exists_le _ fun i => degree_tail G μ hp hd i (hx i) ht ht' u
  have hr : ξ.prob R ≤ Fintype.card S *
      (Fintype.card J * (tail k t u + tail k t u) / η) := by
    apply Law.prob_exists_le
    intro s
    rw [le_div_iff₀ hη]
    let f := fun x => (ν s).prob (badRow G B p U x)
    exact (Schedule.markov ξ f _ η (fun _ => Law.prob_nonneg _ _) (fun _ h => h.le)).trans
      (bad_row_mean G B μ (ν s) hp hd (hy s) ht ht' u)
  let F := fun x => (A x ∨ D x) ∨ R x
  have hf : ξ.prob F ≤ cost k (Fintype.card J) (Fintype.card S) M t u η :=
    (ξ.prob_or _ R).trans (add_le_add ((ξ.prob_or A D).trans (add_le_add ha hd')) hr)
  apply le_trans _ (ξ.prob_mono (E := fun x => ¬ F x) ?_)
  · rw [Law.prob_not]
    exact sub_le_sub_left hf 1
  · intro x h
    exact ⟨by_contra (fun hn => h (.inl (.inl hn))),
      fun i => le_of_not_gt (fun hi => h (.inl (.inr ⟨i,hi⟩))),
      fun s => le_of_not_gt (fun hs => h (.inr ⟨s,hs⟩))⟩
end
end Bounty.Regular82.TagBound
namespace Bounty.Regular82.TagBound
open Finset Selection
open scoped Classical
noncomputable section
variable {A T Z V : Type} [Fintype A] [Fintype T] [Fintype Z] [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transfer_prob (π : Law A) (base : A → Law T)
    (E : A → Prop) (F : T → Prop)
    (h : ∀ a, 0 < π.wt a → E a → ∀ t, 0 < (base a).wt t → F t) :
    π.prob E ≤ (π.bind base).prob F := by
  rw [Law.prob_bind]
  apply π.mean_mono_on
  intro a ha
  by_cases he : E a
  · rw [ite_eq_left he]
    rw [← (base a).mean_const 1]
    apply (base a).mean_mono_on
    intro t ht
    simp [h a ha he t ht]
  · rw [ite_eq_right he]
    exact (base a).prob_nonneg F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transfer_mean (π : Law A) (base : A → Law T)
    (r : A → ℤ) (f : T → ℤ)
    (h : ∀ a, 0 < π.wt a → ∀ t, 0 < (base a).wt t → r a = f t) :
    π.mean (fun a => (r a : ℝ)) = (π.bind base).mean (fun t => (f t : ℝ)) := by
  rw [Law.mean_bind]
  have he (a : A) (ha : 0 < π.wt a) :
      (r a : ℝ) = (base a).mean (fun t => (f t : ℝ)) := by
    rw [← (base a).mean_const (r a)]
    exact le_antisymm ((base a).mean_mono_on fun t ht => by rw [h a ha t ht])
      ((base a).mean_mono_on fun t ht => by rw [h a ha t ht])
  exact le_antisymm (π.mean_mono_on fun a ha => (he a ha).le)
    (π.mean_mono_on fun a ha => (he a ha).ge)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_atom (μ : Law A) : ∃ a, 0 < μ.wt a := by
  by_contra! h
  have hh := sum_nonpos (s := univ) (fun a _ => h a)
  rw [μ.total] at hh
  norm_num at hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tuple_bound (π : Law A) (base : A → Law (Z → V))
    (ν : Law V) (E : A → Prop) (F : V → Prop) {C η : ℝ}
    (hC : 0 ≤ C)
    (hd : ∀ t, (π.bind base).wt t ≤ C * (Law.product fun _ : Z => ν).wt t)
    (hF : ν.prob F ≤ η)
    (h : ∀ a, 0 < π.wt a → E a → ∀ t, 0 < (base a).wt t → ∃ z, F (t z)) :
    π.prob E ≤ C * (Fintype.card Z * η) := by
  let W := fun t : Z → V => ∃ z, F (t z)
  have hw : (Law.product fun _ : Z => ν).prob W ≤ Fintype.card Z * η := by
    apply Law.prob_exists_le
    intro z
    rw [Law.prob, Law.marginal (fun _ : Z => ν) z (fun y => if F y then 1 else 0)]
    exact hF
  exact (transfer_prob π base E W h).trans
    ((Law.prob_density _ _ hd W).trans (mul_le_mul_of_nonneg_left hw hC))
variable {S : Type} [Fintype S] {Ω : S → Type} [∀ s, Fintype (Ω s)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joint (π : ∀ s, Law (Ω s)) (P : ∀ s, Ω s → Prop)
    (G : (∀ s, Ω s) → Prop) {ε : ℝ}
    (h : ∀ s, (π s).prob (fun a => ¬ P s a) ≤ ε)
    (hg : ∀ x, (∀ s, P s (x s)) → G x) :
    1 - Fintype.card S * ε ≤ (Law.product π).prob G := by
  let μ := Law.product π
  let E (s : S) (x : ∀ s, Ω s) := ¬ P s (x s)
  have he : μ.prob (fun x => ∃ s, E s x) ≤ Fintype.card S * ε := by
    apply Law.prob_exists_le
    intro s
    unfold E μ
    exact (Law.marginal π s (fun a => @ite ℝ (¬P s a) (Classical.propDecidable _) 1 0)).le.trans (h s)
  apply le_trans _ (μ.prob_mono (E := fun x => ¬ ∃ s, E s x) ?_)
  · rw [Law.prob_not]
    exact sub_le_sub_left he _
  · exact fun x hx => hg x fun s => by_contra fun hn => hx ⟨s,hn⟩
end
end Bounty.Regular82.TagBound
end SourceTagBoundOriginal
section SourceTagBoundScores
namespace Bounty.Regular82.TagBound
open Finset
open scoped Classical
noncomputable section
variable {I J S Z : Type} [Fintype I] [Fintype J] [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def blocks (b : I → J) (j : J) := univ.filter fun i => b i = j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def exterior (o : J) (r : Z → J → ℤ) (z : Z) := ∑ j ∈ univ.erase o, r z j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def BlocksOK (o : J) (B : J → Finset I) (p U : ℝ) (r : Z → J → ℤ) : Prop :=
  (∀ z j, j ≠ o → |(r z j : ℝ) - p * (B j).card| ≤ U) ∧
    ∀ z, |(exterior o r z : ℝ) - p * ((B o)ᶜ).card| ≤ U
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure GoodScores (owner : S → J) (B : J → Finset I) (p U : ℝ)
    (R : S → Z → J → ℤ) : Prop where
  column : ∀ s z, |(exterior (owner s) (R s) z : ℝ) - p * ((B (owner s))ᶜ).card| ≤ U
  block : ∀ s j, j ≠ owner s → |((∑ z, R s z j : ℤ) : ℝ) - p * Fintype.card Z * (B j).card|
      ≤ Fintype.card Z * U
  total : ∀ s, |((∑ z, exterior (owner s) (R s) z : ℤ) : ℝ) -
      p * Fintype.card Z * ((B (owner s))ᶜ).card| ≤ Fintype.card Z * U
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_close (a : Z → ℤ) {p U m : ℝ} (ha : ∀ z, |(a z : ℝ) - p*m| ≤ U) :
    |((∑ z, a z : ℤ) : ℝ) - p * Fintype.card Z * m| ≤ Fintype.card Z * U := by
  have h := (abs_sum_le_sum_abs (fun z => (a z : ℝ) - p*m) univ).trans
    (sum_le_sum (s := univ) (fun z _ => ha z))
  rw [sum_sub_distrib, ← Int.cast_sum, sum_const, sum_const, card_univ, nsmul_eq_mul,
    nsmul_eq_mul, mul_left_comm, ← mul_assoc] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem good_scores {owner : S → J} {B : J → Finset I} {p U : ℝ}
    {R : S → Z → J → ℤ} (h : ∀ s, BlocksOK (owner s) B p U (R s)) :
    GoodScores owner B p U R :=
  ⟨fun s => (h s).2, fun s j hj => sum_close _ (fun z => (h s).1 z j hj),
    fun s => sum_close _ (h s).2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_exterior (o : J) (r : Z → J → ℤ) :
    (∑ z, exterior o r z) = ∑ j ∈ univ.erase o, ∑ z, r z j :=
  sum_comm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_complement (b : I → J) (o : J) (f : I → ℤ) :
    (∑ j ∈ univ.erase o, ∑ i ∈ blocks b j, f i) = ∑ i ∈ (blocks b o)ᶜ, f i := by
  unfold blocks
  refine (sum_fiberwise_eq_sum_filter univ (univ.erase o) b f).trans ?_
  refine sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp
omit [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem recorded_block (b : I → J) (j : J) (a : I → Z → ℤ)
    (r : Z → ℤ) (v : I → ℤ)
    (hr : ∀ z, r z = ∑ i ∈ blocks b j, a i z)
    (hv : ∀ i, b i = j → v i = ∑ z, a i z) :
    (∑ z, r z) = ∑ i : {i // b i = j}, v i := by
  simp_rw [hr]
  rw [sum_comm]
  rw [← sum_subtype (blocks b j) (by simp [blocks]) v]
  exact sum_congr rfl fun i hi => (hv i (mem_filter.mp hi).2).symm
end
end Bounty.Regular82.TagBound
end SourceTagBoundScores
section SourceTagBoundSpec
namespace Bounty.Regular82.TagBound
open Finset Selection
open scoped Classical
noncomputable section
variable {V I S J Z A : Type} [Fintype I] [Fintype S] [Fintype J] [Fintype Z]
  [Fintype V] [Fintype A] {G : SimpleGraph V} {x : I → V}
  {b : I → J} {o : J} {p U η C : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Recorded (G : SimpleGraph V) (x : I → V) (b : I → J) (o : J)
    (t : Z → V) (r : Z → J → ℤ) (v : I → ℤ) : Prop where
  scores : ∀ z j, j ≠ o → r z j = score G x (blocks b j) (t z)
  counts : ∀ i, b i ≠ o → v i = Update.count G (x i) t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Linked (b : I → J) (o : J) (r : Z → J → ℤ) (v : I → ℤ) : Prop :=
  ∀ j, j ≠ o → (∑ z, r z j) = ∑ i : {i // b i = j}, v i
variable {t : Z → V} {r : Z → J → ℤ} {v : I → ℤ}
omit [Fintype V] [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Recorded.linked (h : Recorded G x b o t r v) : Linked b o r v := by
  intro j hj
  apply recorded_block b j (fun i z => entry G (t z) (x i)) (fun z => r z j)
    v (fun z => h.scores z j hj)
  intro i hi
  rw [h.counts i (by rwa [hi])]
  unfold Update.count
  apply sum_congr rfl
  intro z _
  unfold entry Control.iv
  simp only [G.adj_comm (x i) (t z)]
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Recorded.exterior_eq (h : Recorded G x b o t r v) (z : Z) :
    exterior o r z = score G x (blocks b o)ᶜ (t z) := by
  unfold exterior
  apply Eq.trans _ (block_complement b o (fun i => entry G (t z) (x i)))
  exact sum_congr rfl fun j hj => h.scores z j (mem_erase.mp hj).1
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Recorded.good (h : Recorded G x b o t r v)
    (hy : ∀ z, ¬badRow G (blocks b) p U x (t z)) :
    BlocksOK o (blocks b) p U r ∧ Linked b o r v := by
  refine ⟨⟨?_,?_⟩,h.linked⟩
  · intro z j hj
    rw [h.scores z j hj]
    exact le_of_not_gt fun hh => hy z ⟨j,.inl hh⟩
  · intro z
    rw [h.exterior_eq]
    exact le_of_not_gt fun hh => hy z ⟨o,.inr hh⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem recorded_mean (π : Law A) (base : A → Law (Z → V))
    (R : A → Z → J → ℤ) (v : A → I → ℤ)
    (h : ∀ a, 0 < π.wt a → ∀ t, 0 < (base a).wt t → Recorded G x b o t (R a) (v a))
    (i : I) (hi : b i ≠ o) :
    π.mean (fun a => (v a i : ℝ)) = (π.bind base).mean
      (fun t => (Update.count G (x i) t : ℝ)) :=
  transfer_mean π base (fun a => v a i) (fun t => Update.count G (x i) t)
    (fun a ha t ht => (h a ha t ht).counts i hi)
variable {Ω : S → Type} [∀ s, Fintype (Ω s)]
  {ν : S → Law V} {owner : S → J}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem GoodOriginal.specifications
    (hg : GoodOriginal G (blocks b) ν p U η x)
    (π : ∀ s, Law (Ω s)) (base : ∀ s, Ω s → Law (Z → V))
    (R : ∀ s, Ω s → Z → J → ℤ) (v : ∀ s, Ω s → I → ℤ)
    (hC : 0 ≤ C)
    (hd : ∀ s t, ((π s).bind (base s)).wt t ≤ C * (Law.product fun _ : Z => ν s).wt t)
    (h : ∀ s a, 0 < (π s).wt a → ∀ t, 0 < (base s a).wt t →
      Recorded G x b (owner s) t (R s a) (v s a)) :
    1 - Fintype.card S * (C * (Fintype.card Z * η)) ≤
      (Law.product π).prob (fun a =>
        GoodScores owner (blocks b) p U (fun s => R s (a s)) ∧
        ∀ s, Linked b (owner s) (R s (a s)) (v s (a s))) := by
  let P (s : S) (a : Ω s) :=
    BlocksOK (owner s) (blocks b) p U (R s a) ∧ Linked b (owner s) (R s a) (v s a)
  apply joint π P
  · intro s
    apply tuple_bound (π s) (base s) (ν s) _ (badRow G (blocks b) p U x)
      hC (hd s) (hg.small s)
    intro a ha hbad t ht
    by_contra! hn
    exact hbad ((h s a ha t ht).good hn)
  · exact fun a ha => ⟨good_scores fun s => (ha s).1, fun s => (ha s).2⟩
end
end Bounty.Regular82.TagBound
end SourceTagBoundSpec
section SourceSmallSpecEncoded
namespace Bounty.Regular82.Selection.Spec
open Finset
open scoped Classical
noncomputable section
variable {X U V Z A : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z] [Fintype A]
  {N : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Encoded (G : SimpleGraph V) (labels : X → Law V) (ν : Fin N → Law V)
    (block : X → U) (owner : Fin N → U) (p F δ : ℝ)
    (spec : (X → V) → Fin N → Law A) (base : Fin N → A → Law (Z → V))
    (R : Fin N → A → Z → U → ℤ) (v : Fin N → A → X → ℤ) : Prop where
  outside : ∀ x s i y, block i = owner s → spec (Function.update x i y) s = spec x s
  bounded : ∀ s a i, 0 ≤ v s a i ∧ v s a i ≤ Fintype.card Z
  density : ∀ x s t, ((spec x s).bind (base s)).wt t ≤
    F * (Law.product fun _ : Z => ν s).wt t
  recorded : ∀ x s a, 0 < (spec x s).wt a → ∀ t, 0 < (base s a).wt t →
    TagBound.Recorded G x block (owner s) t (R s a) (v s a)
  mean : ∀ x, 0 < (Law.product labels).wt x → ∀ s i, block i ≠ owner s →
    |((spec x s).bind (base s)).mean (fun t => (Update.count G (x i) t : ℝ)) -
      p * Fintype.card Z| ≤ δ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Single (G : SimpleGraph V) (labels : X → Law V) (ν : Law V)
    (block : X → U) (o : U) (x : X → V) (p F δ : ℝ)
    (π : Law A) (base : A → Law (Z → V)) (R : A → Z → U → ℤ) (v : A → X → ℤ) : Prop where
  bounded : ∀ a, 0 < π.wt a → ∀ i, 0 ≤ v a i ∧ v a i ≤ Fintype.card Z
  density : ∀ t, (π.bind base).wt t ≤ F * (Law.product fun _ : Z => ν).wt t
  recorded : ∀ a, 0 < π.wt a → ∀ t, 0 < (base a).wt t →
    TagBound.Recorded G x block o t (R a) (v a)
  mean : ∀ i y, 0 < (labels i).wt y →
    |(π.bind base).mean (fun t => (Update.count G y t : ℝ)) - p * Fintype.card Z| ≤ δ
omit [Fintype U] [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem replace_owner {G : SimpleGraph V} {x y : X → V} {b : X → U} {o : U}
    {t : Z → V} {R : Z → U → ℤ} {v : X → ℤ}
    (h : TagBound.Recorded G y b o t R v) (he : ∀ i, b i ≠ o → y i = x i) :
    TagBound.Recorded G x b o t R v := by
  constructor
  · intro z j hj
    rw [h.scores z j hj]
    exact sum_congr rfl fun i hi => by
      have hb : b i = j := (mem_filter.mp hi).2
      rw [he i (hb ▸ hj)]
  · intro i hi
    rw [h.counts i hi, he i hi]
section Lift
variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq I]
    {B : I → Y → Type} [∀ i y, Fintype (B i y)]
    (π : ∀ i y, Law (B i y))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev LocalCode (i : I) := Σ y : Y, {a : B i y // 0 < (π i y).wt a}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Code := ∀ i, LocalCode π i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def blank (w : Y) : Code π := fun i => ⟨w, (π i w).atom, (π i w).atom_pos⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def send (w : Y) (i : I) (y : Y) (a : B i y) : Code π :=
  if h : 0 < (π i y).wt a then Function.update (blank π w) i ⟨y,a,h⟩ else blank π w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lifted (w : Y) (i : I) (y : Y) : Law (Code π) := (π i y).map (send π w i y)
omit [Fintype I] [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem send_apply (w : Y) (i : I) (y : Y) (a : B i y) (h : 0 < (π i y).wt a) :
    send π w i y a i = ⟨y,a,h⟩ := by simp [send,h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lifted_source (w : Y) (i : I) (y : Y) (c : Code π)
    (hc : 0 < (lifted π w i y).wt c) : (c i).1 = y := by
  obtain ⟨a,ha,he⟩ := (π i y).prob_pos (E := fun a => send π w i y a = c) hc
  rw [← he, send_apply π w i y a ha]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def decode {D : Type*} (data : ∀ i y, B i y → D) (i : I) (c : Code π) : D :=
  data i (c i).1 (c i).2.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lift_bind (w : Y) (i : I) (y : Y) (base : ∀ i y, B i y → Law A) :
    (lifted π w i y).bind (decode π base i) = (π i y).bind (base i y) := by
  suffices h : ∀ a, ((lifted π w i y).bind (decode π base i)).wt a =
      ((π i y).bind (base i y)).wt a by
    generalize (lifted π w i y).bind (decode π base i) = μ at *
    generalize (π i y).bind (base i y) = ν at *
    cases μ
    cases ν
    obtain rfl := funext h
    rfl
  intro a
  change (lifted π w i y).mean (fun c => (decode π base i c).wt a) =
    (π i y).mean (fun b => (base i y b).wt a)
  rw [lifted, Law.mean_map]
  apply sum_congr rfl
  intro b _
  rcases ((π i y).nonneg b).eq_or_lt with hb|hb
  · simp [← hb]
  · change (π i y).wt b * (decode π base i (send π w i y b)).wt a = _
    unfold decode
    rw [send_apply π w i y b hb]
end Lift
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mask (block : X → U) (o : U) (w x : X → V) : X → V :=
  fun i => if block i = o then w i else x i
omit [Fintype X] [Fintype U] [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mask_update (block : X → U) (o : U) (w x : X → V) (i : X) (y : V) (h : block i = o) :
    mask block o w (Function.update x i y) = mask block o w x := by
  funext j
  by_cases hj : j = i
  · subst j; simp [mask,h]
  simp [mask,hj]
variable {B : Fin N → (X → V) → Type} [∀ s x, Fintype (B s x)]
    {G : SimpleGraph V} {lab : X → Law V} {ν : Fin N → Law V}
    {block : X → U} {owner : Fin N → U} {p F δ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem encode (w : X → V) (π : ∀ i y, Law (B i y))
    (base : ∀ i y, B i y → Law (Z → V)) (R : ∀ i y, B i y → Z → U → ℤ)
    (v : ∀ i y, B i y → X → ℤ)
    (h : ∀ s x, Single G lab (ν s) block (owner s) x p F δ
      (π s x) (base s x) (R s x) (v s x)) :
    Encoded G lab ν block owner p F δ
      (fun x s => lifted π w s (mask block (owner s) w x))
      (decode π base) (decode π R) (decode π v) := by
  constructor
  · intro x s i y hi
    rw [mask_update _ _ _ _ _ _ hi]
  · intro s c i
    exact (h s (c s).1).bounded _ (c s).2.property i
  · intro x s t
    rw [lift_bind]
    exact (h s _).density t
  · intro x s c hc t ht
    refine replace_owner ((h s (c s).1).recorded _ (c s).2.property t ht) ?_
    intro i hi
    rw [lifted_source π w s _ c hc]
    simp [mask,hi]
  · intro x hx s i _
    rw [lift_bind]
    exact (h s _).mean i (x i) (Law.packet_pos lab hx i)
end
end Bounty.Regular82.Selection.Spec
end SourceSmallSpecEncoded
section SourceTagBoundPool
namespace Bounty.Regular82.TagBound
open Control Finset Selection
open scoped Classical
noncomputable section
variable {V L : Type} [Fintype V] {p δ m : ℝ}
  {Q : L → Finset V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def draw (P : Finset V) (hP : P.Nonempty) : Law V where
  wt x := if x ∈ P then (P.card : ℝ)⁻¹ else 0
  nonneg x := by split <;> positivity
  total := by simp [hP.card_pos.ne']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem draw_mean (P : Finset V) (hP : P.Nonempty) (g : V → ℝ) :
    (draw P hP).mean g = (∑ x ∈ P, g x) / P.card := by
  simp [draw, Law.mean, ite_mul, ← mul_sum, div_eq_inv_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem draw_mem (P : Finset V) (hP : P.Nonempty) (x : V) (h : 0 < (draw P hP).wt x) :
    x ∈ P := by
  by_contra hx
  simp [draw,hx] at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem draw_bound (P : Finset V) (hP : P.Nonempty) (hm : 0 < m)
    (hc : m ≤ (P.card : ℝ)) (x : V) : (draw P hP).wt x ≤ m⁻¹ := by
  change (if x ∈ P then (P.card : ℝ)⁻¹ else 0) ≤ _
  split
  · exact (inv_le_inv₀ (hm.trans_le hc) hm).mpr hc
  · positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem draw_mean_close (G : SimpleGraph V) (P : Finset V) (hP : P.Nonempty) (x : V)
    (h : |links G P x - p * P.card| ≤ δ * P.card) :
    |(draw P hP).prob (G.Adj x) - p| ≤ δ := by
  have hc : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  rw [Law.prob, draw_mean, ← links_sum, div_sub' hc.ne', abs_div, abs_of_pos hc,
    div_le_iff₀ hc]
  simpa [mul_comm] using h
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonempty_of_size (hm : 0 < m) (h : ∀ t, m ≤ ((Q t).card : ℝ)) (t : L) :
    (Q t).Nonempty := by
  apply card_pos.mp
  exact_mod_cast hm.trans_le (h t)
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem combined_nonempty (h : ∀ t, (Q t).Nonempty) {T : Finset L} (hT : T.Nonempty) :
    (T.biUnion Q).Nonempty := by
  obtain ⟨i,hi⟩ := hT
  obtain ⟨x,hx⟩ := h i
  exact ⟨x,mem_biUnion.mpr ⟨i,hi,hx⟩⟩
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem combined_links (G : SimpleGraph V)
    (hd : Pairwise (Function.onFun Disjoint Q))
    (h : ∀ s t, ∀ x ∈ Q s, |links G (Q t) x - p * (Q t).card| ≤ δ * (Q t).card)
    (T : Finset L) (s : L) (x : V) (hx : x ∈ Q s) :
    |links G (T.biUnion Q) x - p * (T.biUnion Q).card| ≤ δ * (T.biUnion Q).card := by
  have hh : Set.PairwiseDisjoint (↑T) Q := fun _ _ _ _ he => hd he
  have add : links G (T.biUnion Q) x = ∑ j ∈ T, links G (Q j) x := by
    simp_rw [links_sum]
    exact sum_biUnion hh
  rw [add, card_biUnion hh, Nat.cast_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h s j x hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem combined_tag (hd : Pairwise (Function.onFun Disjoint Q))
    (he : ∀ i j, (Q i).card = (Q j).card)
    (T : Finset L) (hne : (T.biUnion Q).Nonempty) (t : L) (ht : t ∈ T) :
    (draw (T.biUnion Q) hne).prob (fun x => x ∈ Q t) = (T.card : ℝ)⁻¹ := by
  have hh : Set.PairwiseDisjoint (↑T) Q := fun _ _ _ _ h => hd h
  have hc : (T.biUnion Q).card = T.card * (Q t).card := by
    rw [card_biUnion hh]
    calc
      _ = ∑ _ ∈ T, (Q t).card := sum_congr rfl fun i _ => he i t
      _ = _ := by simp
  have hpos := hne.card_pos
  rw [hc] at hpos
  have hq : (0 : ℝ) < (Q t).card := by
    suffices h : (Q t).card ≠ 0 by exact_mod_cast Nat.pos_of_ne_zero h
    intro h
    simp [h] at hpos
  have hf : (T.biUnion Q).filter (fun x => x ∈ Q t) = Q t := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨mem_biUnion.mpr ⟨t,ht,h⟩,h⟩⟩
  have heq : (∑ x ∈ T.biUnion Q, if x ∈ Q t then (1 : ℝ) else 0) = (Q t).card := by
    simpa only [hf] using (sum_boole (s := T.biUnion Q) (p := fun x => x ∈ Q t) (R := ℝ))
  have hf' : (fun x => @ite ℝ (x ∈ Q t) (Classical.propDecidable _) 1 0) =
      (fun x => if x ∈ Q t then (1 : ℝ) else 0) := by
    funext x
    by_cases h : x ∈ Q t <;> simp [h]
  rw [Law.prob, hf', draw_mean, heq, hc, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ hq.ne', one_mul]
end
end Bounty.Regular82.TagBound
end SourceTagBoundPool
section SourceTagBoundMap
namespace Bounty.Regular82.TagBound
open Finset Selection
open scoped Classical
noncomputable section
variable {P V A Z I J : Type} [Fintype P] [Fintype V] [Fintype A] [Fintype Z]
  [Fintype I] {C : ℝ} {G : SimpleGraph V} {x : I → V} {b : I → J} {o : J}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_density (π : Law A) (base : A → Law (Z → P)) (μ : Law P)
    (φ : P → V) (hd : ∀ t, (π.bind base).wt t ≤ C * (Law.product fun _ : Z => μ).wt t)
    (y : Z → V) :
    (π.bind (fun a => (base a).map fun t => φ ∘ t)).wt y ≤
      C * (Law.product fun _ : Z => μ.map φ).wt y := by
  change π.mean (fun a => (base a).prob fun t => φ ∘ t = y) ≤ _
  rw [← Law.prob_bind]
  apply (Law.prob_density _ _ hd _).trans
  have he : (fun t : Z → P => φ ∘ t = y) = fun t => ∀ z, φ (t z) = y z := by
    funext t
    exact propext ⟨fun h z => congrFun h z, fun h => funext h⟩
  rw [he,Law.product_event (fun _ : Z => μ) (fun z p => φ p = y z)]
  exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem law_eq {μ ν : Law V} (h : ∀ y, μ.wt y = ν.wt y) : μ = ν := by
  cases μ
  cases ν
  have he := funext h
  cases he
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_draw (P : Finset V) [Nonempty ↥P] (hP : P.Nonempty) :
    (Law.uniform ↥P).map Subtype.val = draw P hP := by
  apply law_eq
  intro y
  change (Law.uniform ↥P).prob (fun t => t.val = y) = _
  by_cases hy : y ∈ P
  · have he : (fun t : P => t.val = y) = fun t => t = ⟨y,hy⟩ := by
      funext t
      exact propext ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [he,Law.prob_eq]
    simp [Law.uniform,draw,hy]
  · have hn (t : P) : t.val ≠ y := fun he => hy (he ▸ t.property)
    simp [Law.prob,Law.mean,hn,draw,hy]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_recorded (π : Law A) (base : A → Law (Z → P))
    (φ : P → V) (R : A → Z → J → ℤ) (v : A → I → ℤ)
    (h : ∀ a, 0 < π.wt a → ∀ t, 0 < (base a).wt t →
      Recorded G x b o (φ ∘ t) (R a) (v a))
    (a : A) (ha : 0 < π.wt a) (y : Z → V)
    (hy : 0 < ((base a).map fun t => φ ∘ t).wt y) :
    Recorded G x b o y (R a) (v a) := by
  obtain ⟨t,ht,rfl⟩ := (base a).prob_pos (E := fun t => φ ∘ t = y) hy
  exact h a ha t ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_mean (π : Law A) (base : A → Law (Z → P)) (φ : P → V)
    (f : (Z → V) → ℝ) :
    (π.bind (fun a => (base a).map fun t => φ ∘ t)).mean f =
      (π.bind base).mean (fun t => f (φ ∘ t)) := by
  simp only [Law.mean_bind, Law.mean_map]
end
end Bounty.Regular82.TagBound
end SourceTagBoundMap
section SourceControlPools
namespace Bounty.Regular82.Control
open scoped Classical
open Finset
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def TagPools {V X L : Type} (G : SimpleGraph V) (R : Finset V)
    (H : SimpleGraph X) (w : L → X → Prop) (ρ size error : ℝ) : Prop :=
  ∃ (a : X ↪ V) (Q : L → Finset V) (p : ℝ),
    (∀ x, a x ∈ R) ∧
    (∀ x y, G.Adj (a x) (a y) ↔ H.Adj x y) ∧
    (∀ t, Q t ⊆ R) ∧
    (∀ s t, (Finset.card (Q s)) = (Finset.card (Q t))) ∧
    (∀ t, size ≤ ((Finset.card (Q t)) : ℝ)) ∧
    Pairwise (Function.onFun Disjoint Q) ∧
    (∀ t, ∀ y ∈ Q t, ∀ x, a x ≠ y ∧ (G.Adj (a x) y ↔ w t x)) ∧
    ρ / 2 ≤ p ∧ p ≤ 1 - ρ / 2 ∧
    ∀ s t, ∀ x ∈ Q s, |links G (Q t) x - p * (Finset.card (Q t))| ≤ error * (Finset.card (Q t))
end
end Bounty.Regular82.Control
end SourceControlPools
section SourceTagBoundSample
namespace Bounty.Regular82.TagBound
open Control Finset Selection
open scoped Classical
noncomputable section
variable {V X L I J S : Type} [Fintype V] [Fintype I] [Fintype J] [Fintype S]
  {G : SimpleGraph V} {W : Finset V} {H : SimpleGraph X} {word : L → X → Prop}
  {ρ m δ t η : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Sampler (G : SimpleGraph V) (W : Finset V)
    (H : SimpleGraph X) (word : L → X → Prop) (ρ m δ : ℝ) where
  embed : X ↪ V
  Q : L → Finset V
  p : ℝ
  embedded : ∀ x, embed x ∈ W
  realizes : ∀ x y, G.Adj (embed x) (embed y) ↔ H.Adj x y
  inside : ∀ l, Q l ⊆ W
  equal : ∀ i j, (Q i).card = (Q j).card
  large : ∀ i, m ≤ ((Q i).card : ℝ)
  disjoint : Pairwise (Function.onFun Disjoint Q)
  trace : ∀ l, ∀ y ∈ Q l, ∀ x, embed x ≠ y ∧ (G.Adj (embed x) y ↔ word l x)
  lo : ρ / 2 ≤ p
  hi : p ≤ 1 - ρ / 2
  links_close : ∀ s t, ∀ x ∈ Q s, |links G (Q t) x - p * (Q t).card| ≤ δ * (Q t).card
  pos : 0 < m
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem from_pools (h : TagPools G W H word ρ m δ) (hm : 0 < m) :
    Nonempty (Sampler G W H word ρ m δ) := by
  obtain ⟨a,Q,p,he,hg,hs,hq,hl,hd,hw,hlo,hhi,hc⟩ := h
  exact ⟨⟨a,Q,p,he,hg,hs,hq,hl,hd,hw,hlo,hhi,hc,hm⟩⟩
namespace Sampler
variable (r : Sampler G W H word ρ m δ)
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ne (l : L) : (r.Q l).Nonempty := nonempty_of_size r.pos r.large l
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def originals (label : I → L) (i : I) : Law V := draw (r.Q (label i)) (r.ne _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def senders (T : S → Finset L) (hT : ∀ s, (T s).Nonempty) (s : S) : Law V :=
  draw ((T s).biUnion r.Q) (combined_nonempty r.ne (hT s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_tag (T : S → Finset L) (hT : ∀ s, (T s).Nonempty)
    (s : S) (j : L) (hj : j ∈ T s) :
    (r.senders T hT s).prob (fun x => x ∈ r.Q j) = ((T s).card : ℝ)⁻¹ :=
  combined_tag r.disjoint r.equal _ _ j hj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_support (T : S → Finset L) (hT : ∀ s, (T s).Nonempty)
    (s : S) (y : V) (hy : 0 < (r.senders T hT s).wt y) :
    ∃ j ∈ T s, y ∈ r.Q j :=
  mem_biUnion.mp (draw_mem ((T s).biUnion r.Q) (combined_nonempty r.ne (hT s)) y hy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem original_support (label : I → L) (x : I → V)
    (hx : 0 < (Law.product (r.originals label)).wt x) (i : I) : x i ∈ r.Q (label i) := by
  apply draw_mem _ (r.ne (label i)) (x i)
  apply lt_of_le_of_ne ((r.originals label i).nonneg _)
  intro hz
  exact hx.ne' (prod_eq_zero (mem_univ i) hz.symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_entry (μ : Law V) (y : V) :
    μ.mean (fun z => (entry G y z : ℝ)) = μ.prob (G.Adj y) := by
  unfold Law.prob
  apply congrArg μ.mean
  funext z
  by_cases h : G.Adj y z <;> simp [entry,h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_sender (T : S → Finset L) (hT : ∀ s, (T s).Nonempty)
    (s : S) (l : L) (y : V) (hy : y ∈ r.Q l) :
    |(r.senders T hT s).mean (fun z => (entry G y z : ℝ)) - r.p| ≤ δ := by
  have h := draw_mean_close G _ (combined_nonempty r.ne (hT s)) y
    (combined_links G r.disjoint r.links_close (T s) l y hy)
  rw [mean_entry]
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typical (label : I → L) (l : L) (y : V) (hy : y ∈ r.Q l) :
    Typical G (r.originals label) r.p δ y := by
  intro i
  have h := draw_mean_close G _ (r.ne (label i)) y (r.links_close l (label i) y hy)
  rw [mean_entry]
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem concentration (label : I → L) (T : S → Finset L)
    (hT : ∀ s, (T s).Nonempty) (B : J → Finset I)
    (hρ : 0 ≤ ρ) (hd : 0 ≤ δ) (ht : 0 ≤ t) (ht' : t ≤ 1) (u : ℝ) (hη : 0 < η) :
    1 - cost (Fintype.card I) (Fintype.card J) (Fintype.card S) m⁻¹ t u η ≤
      (Law.product (r.originals label)).prob
        (GoodOriginal G B (r.senders T hT) r.p (u + Fintype.card I * δ) η) := by
  have hp : r.p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [r.lo], by linarith [r.hi]⟩
  refine original G B _ _ hp hd (inv_nonneg.mpr r.pos.le)
    (fun i y => draw_bound _ (r.ne (label i)) r.pos (r.large _) y) ?_ ?_ ht ht' u hη
  · exact fun i y hy => r.typical label (label i) y (draw_mem _ (r.ne (label i)) y hy)
  · intro s y hy
    obtain ⟨j,_,hj⟩ := r.sender_support T hT s y hy
    exact r.typical label j y hj
end Sampler
end
end Bounty.Regular82.TagBound
end SourceTagBoundSample
section SourceSmallSpecGraph
namespace Bounty.Regular82.Selection.Spec
open Finset
open scoped Classical
noncomputable section
variable {X P M Q Z V : Type} [Fintype X] [Fintype P] [Nonempty P] [Fintype Z] [Fintype V]
  (G : SimpleGraph V) (φ : P ↪ V) (x : X → V) (block : X → M) {tag : P → Q}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def edge (i : X) (y : P) : Prop := G.Adj (x i) (φ y)
omit [Fintype P] [Nonempty P] [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem edge_score (y : P) (j : M) :
    ((Record.score (edge G φ x) block y j).val : ℤ) =
      TagBound.score G x (TagBound.blocks block j) (φ y) := by
  simp only [Record.score,card_filter,Nat.cast_sum,TagBound.score,TagBound.blocks,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hb : block i = j
  · by_cases h : G.Adj (x i) (φ y) <;>
      simp [edge,TagBound.entry,hb,G.adj_comm (φ y) (x i),h]
  simp [hb]
omit [Nonempty P] [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem edge_count (t : Z → P) (i : X) :
    ((Record.count (edge G φ x) univ t i).val : ℤ) = Update.count G (x i) (φ ∘ t) := by
  rw [count_eq,Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : G.Adj (x i) (φ (t z)) <;> simp [edge,Control.iv,h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def scores (μ : Law (Z → P)) (z : Z) (j : M) : ℤ :=
  TagBound.score G x (TagBound.blocks block j) (φ (μ.atom z))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def counts (μ : Law (Z → P)) (i : X) : ℤ := Update.count G (x i) (φ ∘ μ.atom)
omit [Nonempty P] [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem edge_records (o : M) (μ : Law (Z → P)) (h : Fixed (edge G φ x) block tag μ)
    (t : Z → P) (ht : 0 < μ.wt t) :
    TagBound.Recorded G x block o (φ ∘ t) (scores G φ x block μ) (counts G φ x μ) := by
  have hs := h _ _ μ.atom_pos ht
  constructor
  · intro z j _
    rw [scores,Function.comp_apply,← edge_score,← edge_score,(hs.2 z).1]
  · intro i _
    rw [counts,← edge_count,← edge_count,hs.1]
variable {T : Type} [Fintype T]
  {L S : Option T → Type} [∀ i, Fintype (L i)] [∀ i, Fintype (S i)]
  {J : ∀ i, L i → Type} [∀ i l, Fintype (J i l)]
  {R : ℕ} {copies : ∀ i, L none → L (some i) → ℕ} {N : T → L none → ℕ}
  {d pri : Option T → ℕ} {δ : Option T → ℝ} {D κ C hit rep ε p η : ℝ}
  {need : Prop} (labels : X → Law V) (ν : Law V) (o : M)
  (π : ∀ i, Law (L i)) (σ : ∀ i, L i → Law (S i)) (μ : ∀ i l, S i → Law (J i l → P))
  (e : ∀ a, Z ≃ (Σ k, Slot J R copies a k))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem draw_single (h : ∀ i, OnePacket (edge G φ x) block tag (d i) (pri i)
      (δ i) D κ C hit rep (π i) (σ i) (μ i))
    (hf : Fits J R copies N (Fintype.card Z))
    (hw : ∀ a, Fintype.card (Index R copies a) ≤ Fintype.card Z ∧
      ∀ k, 0 < Fintype.card (Slot J R copies a k) ∧
        Fintype.card (Slot J R copies a k) ≤ Fintype.card Z)
    (hm : Margin need (Fintype.card Z) C hit rep ε κ η)
    (hd : ∀ i, 0 < d i) (hν : (Law.uniform P).map φ = ν)
    (hclose : ∀ i y, 0 < (labels i).wt y → |ν.prob (G.Adj y) - p| ≤ η) :
    letI := indexDecidable (R := R) (copies := copies)
    ∃ ψ : Law (Draw R copies S),
      Single G labels ν block o x p (2 * C ^ Fintype.card Z) (ε * Fintype.card Z) ψ
        (fun u => (base μ e u).map fun t => φ ∘ t)
        (fun u => scores G φ x block (base μ e u)) (fun u => counts G φ x (base μ e u)) ∧
      ∀ u, 0 < ψ.wt u → Valid σ u ∧
        (need → ∀ t, 0 < (base μ e u).wt t → Function.Injective (tag ∘ t)) := by
  letI := indexDecidable (R := R) (copies := copies)
  let Y := {y : V // ∃ i, 0 < (labels i).wt y}
  let f : Y → P → ℝ := fun y a => (TagBound.entry G y.val (φ a) : ℝ)
  have hc (y : Y) : |(Law.uniform P).mean (f y) - p| ≤ η := by
    obtain ⟨i,hi⟩ := y.property
    have he := hclose i y.val hi
    rw [← TagBound.Sampler.mean_entry,← hν,Law.mean_map] at he
    exact he
  obtain ⟨ψ,hψ,hden,hmean⟩ := draw_group π σ μ e h hf hw hm hd f
    (fun y a => TagBound.entry_range G (φ a) y.val) hc
  refine ⟨ψ,?_,fun u hu => ⟨(hψ u hu).1,(hψ u hu).2.2⟩⟩
  constructor
  · exact fun _ _ _ => Update.count_bounds _ _ _
  · rw [← hν]
    exact TagBound.push_density ψ (base μ e) (Law.uniform P) φ hden
  · exact TagBound.push_recorded ψ (base μ e) φ _ _
      (fun u hu => edge_records G φ x block o _ (hψ u hu).2.1)
  · intro i y hy
    rw [TagBound.push_mean]
    simp only [Update.count,Int.cast_sum]
    exact hmean ⟨y,i,hy⟩
end
end Bounty.Regular82.Selection.Spec
end SourceSmallSpecGraph
section SourceDirectScaleBase
namespace Bounty.Regular82.DirectScale
open Real Filter
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Tiny (f : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ x in atTop, 0 ≤ f x ∧ f x ≤ x ^ a
variable {f g : ℝ → ℝ} {A a b : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tiny.const (h : 0 ≤ A) : Tiny (fun _ => A) := by
  intro a ha
  filter_upwards [(tendsto_rpow_atTop ha).eventually (eventually_ge_atTop A)] with x hx
  exact ⟨h, hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tiny.log : Tiny Real.log := by
  intro a ha
  filter_upwards [(isLittleO_log_rpow_atTop ha).bound (by norm_num : (0:ℝ) < 1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  have h₀ := log_nonneg hx
  rw [Real.norm_eq_abs, abs_of_nonneg h₀, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] at h
  exact ⟨h₀,h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tiny.mono (hf : Tiny f) (h : ∀ᶠ x in atTop, 0 ≤ g x ∧ g x ≤ f x) : Tiny g := by
  intro a ha
  filter_upwards [hf a ha, h] with x h₁ h₂
  exact ⟨h₂.1, h₂.2.trans h₁.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tiny.mul (hf : Tiny f) (hg : Tiny g) : Tiny (fun x => f x * g x) := by
  intro a ha
  filter_upwards [hf (a/2) (by positivity), hg (a/2) (by positivity),
    eventually_gt_atTop (0:ℝ)] with x hf' hg' hx
  refine ⟨mul_nonneg hf'.1 hg'.1, (mul_le_mul hf'.2 hg'.2 hg'.1 (by positivity)).trans_eq ?_⟩
  rw [← rpow_add hx, add_halves]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tiny.add (hf : Tiny f) (hg : Tiny g) : Tiny (fun x => f x + g x) := by
  intro a ha
  filter_upwards [hf (a/2) (by positivity), hg (a/2) (by positivity),
    (tendsto_rpow_atTop (half_pos ha)).eventually (eventually_ge_atTop (2:ℝ)),
    eventually_gt_atTop (0:ℝ)] with x hf' hg' ht hx
  refine ⟨add_nonneg hf'.1 hg'.1, (add_le_add hf'.2 hg'.2).trans ?_⟩
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ x ^ (a / 2))).trans_eq
  rw [← rpow_add hx, add_halves]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tiny.pow (hf : Tiny f) (n : ℕ) : Tiny (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using (Tiny.const (show (0:ℝ) ≤ 1 by norm_num))
  | succ n ih => simpa only [pow_succ] using ih.mul hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tiny.rpow (hf : Tiny f) (ha : 0 < a) : Tiny (fun x => f x ^ a) := by
  intro b hb
  filter_upwards [hf (b / a) (by positivity), eventually_ge_atTop (0:ℝ)] with x h hx
  refine ⟨Real.rpow_nonneg h.1 _, (Real.rpow_le_rpow h.1 h.2 ha.le).trans_eq ?_⟩
  rw [← Real.rpow_mul hx, div_mul_cancel₀ _ ha.ne']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tiny.ceil (hf : Tiny f) : Tiny (fun x => (⌈f x⌉₊ : ℝ)) := by
  apply (hf.add (Tiny.const (by norm_num : (0:ℝ) ≤ 1))).mono
  filter_upwards [hf 1 one_pos] with x h
  exact ⟨by positivity, (Nat.ceil_lt_add_one h.1).le⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tiny.absorb (hf : Tiny f) (h : a < b) :
    ∀ᶠ x in atTop, f x * x ^ a ≤ x ^ b := by
  filter_upwards [hf (b-a) (by linarith), eventually_gt_atTop (0:ℝ)] with x h' hx
  apply (mul_le_mul_of_nonneg_right h'.2 (by positivity : 0 ≤ x ^ a)).trans_eq
  rw [← Real.rpow_add hx, sub_add_cancel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def original (A x : ℝ) : ℕ := ⌈A*x⌉₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem original_bounds (hA : 0 < A) : ∀ᶠ x in atTop,
    A*x ≤ original A x ∧ (original A x : ℝ) ≤ (A+1)*x ∧ 1 ≤ (original A x : ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (1/A)] with x hx hx'
  have hb : 1 ≤ A*x := by linarith only [(div_le_iff₀ hA).mp hx']
  have hl : A*x ≤ original A x := Nat.le_ceil _
  exact ⟨hl, by unfold original; linarith only [hx, Nat.ceil_lt_add_one (show 0 ≤ A*x by linarith)],
    hb.trans hl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tiny.original_le (hf : Tiny f) (hA : 0 < A) (ha : 0 < a) :
    ∀ᶠ x in atTop, f x ≤ (original A x : ℝ) ^ a := by
  have h' := (hf.mul (Tiny.const (show 0 ≤ (A ^ a)⁻¹ by positivity))) a ha
  filter_upwards [h', original_bounds hA, eventually_gt_atTop (0:ℝ)] with x h' h hx
  apply le_trans _ (Real.rpow_le_rpow (by positivity) h.1 ha.le)
  rw [Real.mul_rpow hA.le hx.le, mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < A ^ a)).mp (by rw [div_eq_mul_inv]; exact h'.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tiny.original_absorb (hf : Tiny f) (hA : 0 < A) (h : a < b) :
    ∀ᶠ x in atTop, f x * (original A x : ℝ) ^ a ≤ (original A x : ℝ) ^ b := by
  filter_upwards [hf.original_le hA (sub_pos.mpr h), original_bounds hA] with x hr hx
  have hp : 0 < (original A x : ℝ) := lt_of_lt_of_le one_pos hx.2.2
  apply (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (original A x : ℝ) ^ a)).trans_eq
  rw [← Real.rpow_add hp, sub_add_cancel]
end
end Bounty.Regular82.DirectScale
end SourceDirectScaleBase
section SourceDirectScaleAsym
namespace Bounty.Regular82.DirectScale
open Filter Real
noncomputable section
variable {A θ C : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Small (f : ℝ → ℕ) := Tiny (fun x => (f x : ℝ))
variable {f g : ℝ → ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Small.const (n : ℕ) : Small (fun _ => n) := Tiny.const (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Small.mul (hf : Small f) (hg : Small g) : Small (fun L => f L * g L) := by
  unfold Small at *
  simp only [Nat.cast_mul]
  exact hf.mul hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Small.add (hf : Small f) (hg : Small g) : Small (fun L => f L + g L) := by
  unfold Small at *
  simp only [Nat.cast_add]
  exact hf.add hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Small.pow (hf : Small f) (n : ℕ) : Small (fun L => f L ^ n) := by
  unfold Small at *
  simp only [Nat.cast_pow]
  exact hf.pow n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Small.tiny (hf : Small f) : Tiny (fun L => (f L : ℝ)) := hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Small.scale {τ : ℝ → ℝ} {D α : ℝ} (hD : 0 ≤ D) (ha : 0 < α)
    (ht : ∀ᶠ L in atTop, 0 < τ L) (hτ : Tiny (fun L => (τ L)⁻¹)) :
    Small (fun L => ⌈D * τ L ^ (-2 / α)⌉₊) := by
  apply Tiny.ceil
  apply ((Tiny.const hD).mul (hτ.rpow (show 0 < 2/α by positivity))).mono
  filter_upwards [ht] with L h
  exact ⟨by positivity, by rw [neg_div, Real.rpow_neg h.le, Real.inv_rpow h.le]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem control_power {ρ σ : ℝ} (hA : 0 < A) (hρ : 0 < ρ) (hσ : 0 < σ) :
    ∀ᶠ L in atTop,
      max 128 (max (2/ρ) (1/σ)) ≤ (original A L:ℝ) ^ (1/128:ℝ) ∧
      ((original A L:ℝ) ^ (1/128:ℝ))^80 ≤ L := by
  have ht := (Tiny.const (show 0 ≤ max 128 (max (2/ρ) (1/σ)) by positivity)).original_le
    hA (show (0:ℝ) < 1/128 by norm_num)
  have hu := (Tiny.const (show 0 ≤ A+1 by positivity)).original_absorb hA
    (show (1/128:ℝ)*80 < 1 by norm_num)
  filter_upwards [ht,hu,original_bounds hA] with L hl hu hk
  rw [Real.rpow_one] at hu
  refine ⟨hl, ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < A+1 by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num at hu ⊢
  exact hu.trans hk.2.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cycles (k J H : ℕ) : ℕ := ⌈(k:ℝ)^(99/100:ℝ) / (J * (H:ℝ))⌉₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def score (C : ℝ) (k : ℕ) := C * k ^ (31/32:ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def error (C : ℝ) (k H f : ℕ) := 1 + (f:ℝ) + H + score C k
variable {J H : ℝ → ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cycles_bounds {k j h : ℕ} (hj : 0 < j) (hh : 0 < h) :
    (k:ℝ) ^ (99/100:ℝ) ≤ (cycles k j h:ℝ) * j * h ∧
    (cycles k j h:ℝ) * j * h ≤ (k:ℝ) ^ (99/100:ℝ) + j*h := by
  have hpos : 0 < j * (h:ℝ) := by positivity
  have h0 := Nat.le_ceil ((k:ℝ) ^ (99/100:ℝ)/(j*(h:ℝ)))
  have h1 := Nat.ceil_lt_add_one
    (show 0 ≤ (k:ℝ) ^ (99/100:ℝ)/(j*(h:ℝ)) by positivity)
  have hu := mul_le_mul_of_nonneg_right h1.le hpos.le
  rw [add_mul,div_mul_cancel₀ _ hpos.ne',one_mul] at hu
  rw [mul_assoc]
  exact ⟨(div_le_iff₀ hpos).mp h0,hu⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cycles_large (hA : 0 < A) (hJ : Small J) (hH : Small H)
    (hf : Small f) (hj : ∀ᶠ L in atTop, 0 < J L) (hh : ∀ᶠ L in atTop, 0 < H L) :
    ∀ᶠ L in atTop, f L ≤ cycles (original A L) (J L) (H L) := by
  have h := ((hf.mul hJ).mul hH).tiny.original_le hA (show (0:ℝ) < 99/100 by norm_num)
  filter_upwards [h,hj,hh] with L h hj hh
  rw [Nat.cast_mul, Nat.cast_mul] at h
  have he := h.trans (cycles_bounds hj hh).1
  exact_mod_cast le_of_mul_le_mul_right
    (le_of_mul_le_mul_right he (by positivity : 0 < (H L:ℝ))) (by positivity : 0 < (J L:ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cycles_small (hA : 0 < A) (hJ : Small J) (hH : Small H)
    (hj : ∀ᶠ L in atTop, 0 < J L) (hh : ∀ᶠ L in atTop, 0 < H L)
    {z : ℝ → ℝ} (hz : Tiny z) :
    ∀ᶠ L in atTop, z L * ((cycles (original A L) (J L) (H L):ℝ) * J L * H L)
      ≤ original A L := by
  have h := (hJ.mul hH).tiny.original_le hA (show (0:ℝ) < 99/100 by norm_num)
  have h' := ((Tiny.const (show (0:ℝ) ≤ 2 by norm_num)).mul hz).original_absorb hA
    (show (99/100:ℝ) < 1 by norm_num)
  filter_upwards [h,h',hj,hh,hz 1 one_pos] with L h h' hj hh hz
  rw [Nat.cast_mul] at h
  rw [Real.rpow_one] at h'
  have hu := (cycles_bounds (k:=original A L) hj hh).2
  linarith only [h',mul_le_mul_of_nonneg_left hu hz.1,mul_le_mul_of_nonneg_left h hz.1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cycles_error (hA : 0 < A) (hC : 0 < C) (hJ : Small J) (hH : Small H)
    (hf : Small f) (hj : ∀ᶠ L in atTop, 0 < J L) (hh : ∀ᶠ L in atTop, 0 < H L) :
    ∀ᶠ L in atTop, 10*(original A L:ℝ)*error C (original A L) (H L) (f L)
      ≤ (cycles (original A L) (J L) (H L):ℝ)^2 := by
  have hc := ((((Tiny.const (show (0:ℝ) ≤ 1 by norm_num)).add hf.tiny).add
    hH.tiny).add (Tiny.const hC.le))
  have hp := (((Tiny.const (show (0:ℝ) ≤ 10 by norm_num)).mul hc).mul
    ((hJ.tiny.mul hH.tiny).pow 2)).original_absorb hA
      (show (1:ℝ) + 31/32 < 99/100*2 by norm_num)
  filter_upwards [hp,original_bounds hA,hj,hh] with L hp hk hj hh
  let k := original A L
  have hk' : 1 ≤ (k:ℝ) := hk.2.2
  have hk0 : 0 < (k:ℝ) := by linarith only [hk']
  have hu : error C k (H L) (f L) ≤ (1+(f L:ℝ)+H L+C) * (k:ℝ)^(31/32:ℝ) := by
    have hpow := Real.one_le_rpow hk' (show (0:ℝ) ≤ 31/32 by norm_num)
    unfold error score
    linarith only [mul_le_mul_of_nonneg_left hpow
      (by positivity : 0 ≤ 1+(f L:ℝ)+H L)]
  rw [Real.rpow_add hk0, Real.rpow_one, Real.rpow_mul hk0.le, Real.rpow_ofNat] at hp
  have hsq := pow_le_pow_left₀ (by positivity) (cycles_bounds (k:=k) hj hh).1 2
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((J L:ℝ)*H L)^2)
  change 10*(k:ℝ)*error C k (H L) (f L) * _ ≤ (cycles k (J L) (H L):ℝ)^2 * _
  calc
    _ ≤ 10*(k:ℝ)*((1+(f L:ℝ)+H L+C) * (k:ℝ)^(31/32:ℝ)) * ((J L:ℝ)*H L)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)
    _ = 10*(1+(f L:ℝ)+H L+C) * ((J L:ℝ)*H L)^2 * (k*(k:ℝ)^(31/32:ℝ)) := by ring
    _ ≤ _ := hp.trans (hsq.trans_eq (by ring))
end
end Bounty.Regular82.DirectScale
end SourceDirectScaleAsym
section SourceDirectScaleWindow
namespace Bounty.Regular82.DirectScale
open Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rate (θ J H : ℝ) := θ / (1000 * J * H)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tolerance (θ J : ℝ) := θ / (1000 * J)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def triangles (θ : ℝ) : ℕ := ⌈2 / θ⌉₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def budget (H β : ℝ) := 2 * H / β + Real.sqrt H
variable {J H ρ k t m G θ p β b : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem potential_window (hθ : 0 < θ) (ht : θ ≤ 1)
    (hJ : 1 ≤ J) (hH : 1 ≤ H) :
    0 < rate θ J H ∧ 0 < tolerance θ J ∧ rate θ J H * H ≤ 1 ∧
    0 ≤ θ*H/8 ∧ θ*H/8 ≤ H ∧
    J * ((rate θ J H * H)^2 + rate θ J H * (tolerance θ J * H))
      ≤ (rate θ J H * (θ*H/8))/6 ∧
    2 * J * tolerance θ J * H < (θ*H/4)/30 := by
  have hj : 0 < J := by linarith
  have hh : 0 < H := by linarith
  unfold rate tolerance
  refine ⟨by positivity, by positivity, ?_, by positivity, ?_, ?_, ?_⟩
  · field_simp
    linarith
  · linarith only [hh,mul_le_mul_of_nonneg_right ht hh.le]
  · field_simp
    nlinarith [sq_nonneg θ]
  · field_simp
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row_window (hρ : 0 < ρ) (hl : ρ / 2 ≤ p) (hu : p ≤ 1 - ρ / 2)
    (hH : 1 ≤ H) (hθ : ρ / 100 * H ≥ 100) :
    ρ/10 ≤ p - 5*(ρ/100) ∧ p + 5*(ρ/100) ≤ 1 - ρ/10 ∧
    3 ≤ ρ/100 * H ∧ 2 * (ρ/100 * H) ≤ p * H ∧
    p * H + 2 * (ρ/100 * H) ≤ H ∧
    73 ≤ (ρ/100 * H) * H ∧ 2 * (ρ/100 * H/8) + 4 ≤ ρ/100 * H := by
  have hp : 0 ≤ H := by linarith
  have hl' := mul_le_mul_of_nonneg_right hl hp
  have hu' := mul_le_mul_of_nonneg_right hu hp
  have hm := mul_le_mul_of_nonneg_left hH (show 0 ≤ ρ/100*H by positivity)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem triangle_window (hθ : 0 < θ) (hH : 1 ≤ H) (h : 100 ≤ θ*H) :
    0 < triangles θ ∧ (H^2/2)/(triangles θ : ℝ) + 1 ≤ θ*H*H/2 := by
  have hP : 2/θ ≤ (triangles θ:ℝ) := Nat.le_ceil _
  have hP' : 0 < (triangles θ:ℝ) := lt_of_lt_of_le (by positivity) hP
  have hh : 0 ≤ H := by linarith
  refine ⟨by exact_mod_cast hP', ?_⟩
  have h1 : (H^2/2)/(triangles θ:ℝ) ≤ θ*H*H/4 := by
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hP).trans_eq
    field_simp
    ring
  have h2 := mul_le_mul_of_nonneg_right h hh
  linarith only [h1,h2,hH]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_slack {T : ℝ} (_hβ : 0 < β) (hH : 1 ≤ H) (ht : 2/β+2 ≤ θ*T) :
    budget H β + H ≤ θ*H*T := by
  have hh : 0 ≤ H := by linarith
  have hs : Real.sqrt H ≤ H := by
    nlinarith only [Real.sq_sqrt hh, Real.sqrt_nonneg H, hH]
  have h := mul_le_mul_of_nonneg_right ht hh
  unfold budget
  rw [add_mul, div_mul_eq_mul_div] at h
  linarith only [h, hs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem error_window (hG : H ≤ G) (hH : 1 ≤ H) (hm : 10 ≤ m)
    (hk : m*H ≤ k) (_ht : 0 ≤ t) (htk : t ≤ k)
    (hsmall : 10*k*G ≤ m^2) :
    G ≤ m ∧ (k*G+t*G)/m + 1 ≤ m/2 ∧ H*G + H^2 ≤ m/2 := by
  have hg : 0 ≤ G := by linarith only [hG,hH]
  have hm' : 0 < m := by linarith
  have hh : 0 ≤ H := by linarith
  have h1 : 10 * H * G ≤ m := by
    apply le_of_mul_le_mul_left _ hm'
    linarith only [hsmall, mul_le_mul_of_nonneg_right hk hg]
  have h2 := mul_le_mul_of_nonneg_right hH hg
  refine ⟨by linarith only [h1,h2,hg], ?_, ?_⟩
  · rw [← le_sub_iff_add_le, div_le_iff₀ hm']
    linarith only [mul_le_mul_of_nonneg_right htk hg, hsmall, hm', mul_le_mul_of_nonneg_right hm hm'.le]
  · linarith only [h1, mul_le_mul_of_nonneg_left hG hh, hm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem initial_window {l : ℝ} (hl : 0 < l) (hG : G ≤ m) (hm : 0 ≤ m)
    (hs : 100 ≤ θ*H) : l*G ≤ m * (l*(θ*H/8)/6) := by
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hm) hl.le
  linarith only [mul_le_mul_of_nonneg_left hG hl.le, h, mul_nonneg hl.le hm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_window {cL : ℝ} (hJ : 1 ≤ J) (hθ : 0 < θ) (ht : θ ≤ 1)
    (ht' : 1 ≤ t) (hl : 8*J*t ≤ θ*k) (hu : 4*k ≤ J*cL)
    (hb : k/J - 1 ≤ b) (hb' : b ≤ k/J + 1) :
    2*t ≤ θ*b ∧ b ≤ cL/2 ∧ t ≤ cL/2 := by
  have hj : 0 < J := by linarith only [hJ]
  have h1 : 8*t ≤ θ*(k/J) := by
    rw [← mul_div_assoc, le_div_iff₀ hj]
    linarith only [hl]
  have h2 : 4 * (k/J) ≤ cL := by
    rw [← mul_div_assoc, div_le_iff₀ hj]
    linarith only [hu]
  have h3 : 0 ≤ k/J := by
    apply nonneg_of_mul_nonneg_right _ hθ
    linarith only [ht',h1]
  have h4 := mul_le_mul_of_nonneg_right ht h3
  exact ⟨by linarith only [h1, ht, ht', mul_le_mul_of_nonneg_left hb hθ.le],
    by linarith only [ht',h1,h2,h4,hb'], by linarith only [ht',h1,h2,h4]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_even {f : ℕ} (hf : 4 ∣ f) (hl : ρ / 2 ≤ p) (hu : p ≤ 1 - ρ / 2)
    (hρ : 0 < ρ) (hk : 0 < k) (ht : 0 ≤ t) (hsmall : 1 + (f:ℝ) + t < ρ*k/2) :
    ∃ D : ℤ, Even D ∧ |(D:ℝ) - p*(k+t)| ≤ 1 ∧ Even (D - (f:ℤ)/2) ∧
      0 < ((D - (f:ℤ)/2 : ℤ):ℝ) ∧ ((D - (f:ℤ)/2 : ℤ):ℝ) < k := by
  let D : ℤ := 2 * ⌊(p*(k+t)+1)/2⌋
  have hD : |(D:ℝ) - p*(k+t)| ≤ 1 := by
    unfold D
    push_cast
    apply abs_le.mpr
    constructor <;> linarith only [Int.floor_le ((p*(k+t)+1)/2),
      Int.lt_floor_add_one ((p*(k+t)+1)/2)]
  have de : Even D := even_two_mul _
  obtain ⟨a,rfl⟩ := hf
  have he : ((↑(4*a):ℤ)/2) = 2*(a:ℤ) := by push_cast; omega
  refine ⟨D, de, hD, ?_⟩
  rw [he]
  refine ⟨de.sub (even_two_mul _), ?_⟩
  have hp : 0 ≤ p := by linarith only [hρ,hl]
  have hp' : p ≤ 1 := by linarith only [hρ,hu]
  push_cast at hsmall ⊢
  have hh := abs_le.mp hD
  constructor
  · linarith only [hh.1, hsmall, mul_le_mul_of_nonneg_right hl hk.le,
      mul_nonneg hp ht, Nat.cast_nonneg (α:=ℝ) a, ht]
  · linarith only [hh.2, hsmall, mul_le_mul_of_nonneg_right hu hk.le,
      mul_le_mul_of_nonneg_right hp' ht, Nat.cast_nonneg (α:=ℝ) a]
end
end Bounty.Regular82.DirectScale
end SourceDirectScaleWindow
section SourceDirectScaleLocal
namespace Bounty.Regular82.DirectScale
open Real
variable {k θ H N T m U G b l : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_window
    (hθ : θ ≤ 1) (hs : 100 ≤ θ*H) (hl : 0 < l)
    (hH : 1 ≤ H) (hT : 10 ≤ T) (hN : T ≤ N)
    (hm : 0 ≤ m) (hU : 0 ≤ U) (hG : 1+2*m+H+U ≤ G)
    (hb : 0 ≤ b) (hb' : b ≤ k) (ht : 2*(N*H) ≤ θ*b) (hk : N*H ≤ k)
    (hsml : 10*k*G ≤ T^2) :
    let e := U+1+1+2*m
    let f := H*U
    let d := H*(1+m)+H^2
    (b*e + N*f)/T + 1 ≤ b ∧
    d + f + ((b*e + N*f)/T + 1) ≤ N ∧
    l*e ≤ T*(l*(θ*H/8)/6) ∧ 2*U ≤ θ*b := by
  intro e f d
  have hT' : 0 < T := by linarith only [hT]
  have hN' : 0 < N := hT'.trans_le hN
  have hH' : 0 < H := one_pos.trans_le hH
  have hTH := mul_le_mul_of_nonneg_right hN hH'.le
  have hNH : N ≤ N*H := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hH hN'.le
  have hGH : H ≤ G := by linarith only [hm,hU,hG]
  have hUG : U ≤ G := by linarith only [hm,hH,hG]
  have he : e ≤ G := by unfold e; linarith only [hG,hH]
  obtain ⟨hg,hshare,hfull⟩ := error_window hGH hH hT (hTH.trans hk)
    (mul_nonneg hN'.le hH'.le) hk hsml
  have h1 : (b*e + N*f)/T + 1 ≤ T/2 := by
    refine le_trans (add_le_add_left ?_ 1) hshare
    apply div_le_div_of_nonneg_right _ hT'.le
    have he' : 0 ≤ e := by unfold e; positivity
    apply add_le_add (mul_le_mul hb' he he' (hb.trans hb'))
    unfold f
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hUG (by positivity)
  have h2 : d + f ≤ T/2 := by
    unfold d f
    linarith only [hfull, mul_le_mul_of_nonneg_left hG hH'.le,
      mul_nonneg hH'.le hm, sq_nonneg H]
  refine ⟨by linarith only [h1,hT,hN,hNH,ht,mul_le_mul_of_nonneg_right hθ hb],
    by linarith only [h1,h2,hN], initial_window hl (he.trans hg) hT'.le hs,
    by linarith only [hUG,hg,hN,hNH,ht]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_error {p D d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hH : 0 ≤ H) (ht : |D - p*(k+N*H)| ≤ 1) (hd : |d-D| ≤ m) :
    |H*d - (p*H)*(k + H*(N-1))| ≤ H*(1+m)+H^2 := by
  have ht' := abs_le.mp ht
  have hd' := abs_le.mp hd
  have h1 := mul_le_mul_of_nonneg_left ht'.1 hH
  have h2 := mul_le_mul_of_nonneg_left ht'.2 hH
  have h3 := mul_le_mul_of_nonneg_left hd'.1 hH
  have h4 := mul_le_mul_of_nonneg_left hd'.2 hH
  exact abs_le.mpr ⟨by linarith only [h1,h3,mul_nonneg hp (sq_nonneg H),sq_nonneg H],
    by linarith only [h2,h4,mul_le_mul_of_nonneg_right hp' (sq_nonneg H)]⟩
end Bounty.Regular82.DirectScale
end SourceDirectScaleLocal
section SourceDirectScaleReady
namespace Bounty.Regular82.DirectScale
open Filter Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Ready (k J H R T f : ℕ) (θ C : ℝ) : Prop where
  theta : 0 < θ
  theta_le : θ ≤ 1
  groups : 10 ≤ T
  owners : 0 < J
  group_size : 0 < H
  sender_bound : (T*J)*H ≤ k
  tail : R ≤ T
  bank : f+1 ≤ T
  margin : 100 ≤ θ*H
  capacity : 8*(J:ℝ)*((T:ℝ)*J*H) ≤ θ*k
  errors : 10*(k:ℝ)*error C k H f ≤ (T:ℝ)^2
variable {A θ C : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ready_eventually (hA : 0 < A) (hθ : 0 < θ) (ht : θ ≤ 1) (hC : 0 < C)
    {J H F R : ℝ → ℕ} (hJ : Small J) (hH : Small H) (hf : Small F) (hr : Small R)
    (hj : ∀ᶠ L in atTop, 0 < J L) (hh : ∀ᶠ L in atTop, 0 < H L)
    (hm : ∀ᶠ L in atTop, 100 ≤ θ * H L) :
    ∀ᶠ L in atTop, Ready (original A L) (J L) (H L) (R L)
      (cycles (original A L) (J L) (H L)) (F L) θ C := by
  have hz := ((Tiny.const (show 0 ≤ 8/θ by positivity)).mul hJ.tiny)
  filter_upwards [hj,hh,hm,cycles_small hA hJ hH hj hh hz,
    cycles_small hA hJ hH hj hh (Tiny.const (show (0:ℝ) ≤ 1 by norm_num)),
    cycles_large hA hJ hH (Small.const 10) hj hh,cycles_large hA hJ hH hr hj hh,
    cycles_large hA hJ hH (hf.add (Small.const 1)) hj hh,
    cycles_error hA hC hJ hH hf hj hh] with L h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [one_mul] at h5
  refine ⟨hθ,ht,h6,h1,h2,by exact_mod_cast h5,h7,h8,h3,?_,h9⟩
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hθ] at h4
  simpa only [mul_comm θ] using h4
namespace Ready
variable {k J H R T f : ℕ} (h : Ready k J H R T f θ C)
include h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total : T ≤ T*J := by
  simpa using Nat.mul_le_mul_left T h.owners
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem senders : T*J ≤ T*J*H := by
  simpa using Nat.mul_le_mul_left (T*J) h.group_size
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count : 3 ≤ T*J := by
  have ht := h.groups
  exact le_trans (by omega) h.total
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem original_pos : 0 < k :=
  lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < 3) h.count) (h.senders.trans h.sender_bound)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owners_fit : J ≤ k := by
  have ht := h.groups
  have h' : 1 ≤ T := by omega
  exact (show J ≤ T*J by simpa using Nat.mul_le_mul_right J h').trans
    (h.senders.trans h.sender_bound)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split_point {ρ p : ℝ} (hr : θ ≤ ρ) (hf : 4 ∣ f)
    (hl : ρ/2 ≤ p) (hu : p ≤ 1-ρ/2) :
    ∃ D : ℤ, Even D ∧ |(D:ℝ) - p*(k + (↑(T*J):ℝ)*H)| ≤ 1 ∧
      Even (D-(f:ℤ)/2) ∧ 0 < ((D - (f:ℤ)/2 : ℤ):ℝ) ∧ ((D - (f:ℤ)/2 : ℤ):ℝ) < k := by
  have hk := h.original_pos
  apply choose_even hf hl hu (h.theta.trans_le hr) (by positivity) (by positivity)
  have hc := h.capacity
  have hj : 1 ≤ (J:ℝ) := by exact_mod_cast h.owners
  have ht : 3 ≤ (↑(T*J):ℝ)*H := by exact_mod_cast h.count.trans h.senders
  have hb : (f:ℝ)+1 ≤ (↑(T*J):ℝ)*H := by
    exact_mod_cast (h.bank.trans h.total).trans h.senders
  rw [Nat.cast_mul] at ht hb ⊢
  linarith only [hc,ht,hb,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ (T:ℝ)*J*H)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem by_block {b U m cL : ℝ} (hb : 0 ≤ b) (hb' : b ≤ k)
    (hsize : |b-k/(J:ℝ)| ≤ 1) (hcharge : 4*k ≤ (J:ℝ)*cL)
    (hu : 0 ≤ U) (hu' : U ≤ score C k) (hm : 0 ≤ m) (hm' : 2*m ≤ f) :
    let N := (↑(T*J):ℝ)
    let e := U+1+1+2*m
    let g := H*U
    let d := H*(1+m)+((H:ℝ)^2)
    let l := rate θ J H
    (b*e + N*g)/T + 1 ≤ b ∧
    d + g + ((b*e + N*g)/T + 1) ≤ N ∧
    l*e ≤ T*(l*(θ*H/8)/6) ∧ 2*U ≤ θ*b ∧ b + N*H ≤ cL := by
  intro N e g d l
  have hj : 1 ≤ (J:ℝ) := by exact_mod_cast h.owners
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast h.group_size
  have ht : 10 ≤ (T:ℝ) := by exact_mod_cast h.groups
  have hn : (T:ℝ) ≤ N := by unfold N; exact_mod_cast h.total
  have hs : 1 ≤ (T:ℝ)*J*H := by
    have h' := h.count.trans h.senders
    exact_mod_cast (le_trans (show 1 ≤ 3 by decide) h')
  obtain ⟨hs1,hs2,hs3⟩ := block_window hj h.theta h.theta_le hs h.capacity hcharge
    (by linarith only [(abs_le.mp hsize).1] : k/(J:ℝ)-1 ≤ b)
    (by linarith only [(abs_le.mp hsize).2])
  have hN : N = T*(J:ℝ) := Nat.cast_mul T J
  rw [← hN] at hs1 hs3
  have hl : 0 < l := (potential_window h.theta h.theta_le hj hh).1
  have hG : 1+2*m+H+U ≤ error C k H f := by
    unfold error
    linarith only [hu',hm']
  have hnk : N*H ≤ (k:ℝ) := by unfold N; exact_mod_cast h.sender_bound
  obtain ⟨a₁,a₂,a₃,a₄⟩ := local_window h.theta_le h.margin hl hh ht hn hm hu hG hb hb' hs1 hnk h.errors
  exact ⟨a₁,a₂,a₃,a₄,by linarith only [hs2,hs3]⟩
end Ready
end
end Bounty.Regular82.DirectScale
end SourceDirectScaleReady
section SourceDirectScaleMessage
namespace Bounty.Regular82.DirectScale
open Real Filter
noncomputable section
variable {A : ℝ} {H J : ℝ → ℕ} {Z : ℝ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_message_tiny (hA : 0 < A) (hH : Small H) :
    Tiny (fun L => log (1 + H L * (original A L:ℝ))) := by
  have ha : 0 ≤ log (A+1) := Real.log_nonneg (by linarith only [hA])
  have hb : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  have h := (Tiny.const hb).add ((Tiny.const (by norm_num : (0:ℝ) ≤ 2)).mul
    ((Tiny.const ha).add Tiny.log))
  apply h.mono
  filter_upwards [hH.tiny.original_le hA one_pos,original_bounds hA,
    eventually_gt_atTop (0:ℝ)] with L hh hk hl
  rw [Real.rpow_one] at hh
  have hp := hk.2.2
  have h₀ : 1 ≤ 1 + H L * (original A L:ℝ) :=
    le_add_of_nonneg_right (by positivity)
  refine ⟨Real.log_nonneg h₀,?_⟩
  have ht : 1 + H L * (original A L:ℝ) ≤ 2 * ((A+1)*L)^2 := by
    nlinarith only [hp, mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (original A L)),
      pow_le_pow_left₀ (by positivity) hk.2.1 2]
  apply (log_le_log (one_pos.trans_le h₀) ht).trans_eq
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_mul (by positivity) hl.ne']
  norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem message_bound (hA : 0 < A) (hJ : Small J) (hH : Small H)
    (hj : ∀ᶠ L in atTop, 0 < J L) (hh : ∀ᶠ L in atTop, 0 < H L)
    (hz : Tiny Z) (hz' : ∀ᶠ L in atTop, 0 < Z L) :
    ∀ᶠ L in atTop, let N := cycles (original A L) (J L) (H L) * J L
      (1 + H L * (original A L:ℝ))^(N*J L) ≤ exp ((Z L)⁻¹ * L) := by
  have hb := ((((Tiny.const (show 0 ≤ A+1 by positivity)).mul hz).mul hJ.tiny).mul
    (log_message_tiny hA hH))
  have ht := cycles_small hA hJ hH hj hh hb
  filter_upwards [ht,original_bounds hA,hh,hz'] with L ht hk hh hz
  intro N
  have hbase : 0 < 1 + H L * (original A L:ℝ) := by positivity
  have hl : 0 ≤ log (1 + H L * (original A L:ℝ)) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have h₁ : 1 ≤ (H L:ℝ) := by exact_mod_cast (show 1 ≤ H L from hh)
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow,Nat.cast_mul,inv_mul_eq_div]
  apply (le_div_iff₀ hz).mpr
  apply le_of_mul_le_mul_left _ (show 0 < A+1 by positivity)
  apply le_trans _ (ht.trans hk.2.1)
  have hn : (N:ℝ) = (cycles (original A L) (J L) (H L):ℝ)*J L := by
    unfold N
    rw [Nat.cast_mul]
  rw [hn]
  have hfac : 0 ≤ (A+1)*Z L*J L*log (1+H L*(original A L:ℝ)) *
      ((cycles (original A L) (J L) (H L):ℝ)*J L) := by positivity
  linarith only [mul_le_mul_of_nonneg_left h₁ hfac]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tiny_cost {B : ℝ → ℝ} (hb : Tiny B) (hz : Tiny Z)
    (hz' : ∀ᶠ L in atTop, 0 < Z L) :
    ∀ᶠ L in atTop, B L ≤ (Z L)⁻¹*L := by
  filter_upwards [(hb.mul hz) 1 one_pos,hz'] with L h hz
  rw [inv_mul_eq_div,le_div_iff₀ hz]
  simpa using h.2
end
end Bounty.Regular82.DirectScale
end SourceDirectScaleMessage
