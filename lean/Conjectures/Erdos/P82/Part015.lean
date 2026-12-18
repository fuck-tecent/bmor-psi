import Conjectures.Erdos.P82.Part014

section SourcePoolProof
namespace Bounty.Regular82.Pool
open Real Filter
open scoped Classical
noncomputable section
variable {n w : ℕ} {σ ρ C M B D : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_split {V : Type} [Fintype V] {G : SimpleGraph V} {R W : Set V}
    (hB : 0 < B) (hD : 0 < D)
    (hs : LocalSplits C ρ σ (M+2) D (tau B) n)
    (hb : (2:ℝ)^(B+4) ≤ log (log n)^2)
    (hstep : 6 * power n (step B n) ≤ power n (step B n/2))
    (hn : 2 ≤ log (log n))
    (hR : Context G R n C ρ σ) (hw : W ⊆ R) (hW : wide n σ ≤ W.ncard)
    (hw' : 4 ≤ (W.ncard : ℝ))
    (he : 2000 * err W.ncard (M+2) ≤ err n M ^ 3 ∧ err n M ≤ 1 ∧
      log (log n) ≤ 2 * log (log W.ncard) ∧ 1 ≤ log (log W.ncard)) :
    HasSplit G W (power n (step B n)) (allowance D B n) (err n M ^ 3 / 2000) := by
  have hwn : W.ncard ≤ n := (Set.ncard_le_ncard hw).trans_eq hR.size
  have h := hs G R hR.size hR.rich hR.bound W hw (by rw [hR.size]; exact hW)
  obtain ⟨h₁,_,h₂,h₃⟩ := he
  have ht := tau_le_step hB h₃ (by linarith) h₂ hb
  have ht' : 0 < tau B W.ncard := by
    have : 0 < log (log W.ncard) := by linarith
    unfold tau
    positivity
  have ht'' : tau B W.ncard ≤ 1 := by
    unfold tau
    exact Real.rpow_le_one_of_one_le_of_nonpos h₃ (by linarith)
  have h₆ := side_compare (κ := step B n/2) (d := tau B W.ncard/64) hw' hwn
    (by positivity) (by linarith) (by linarith)
  have h₇ := side_compare (κ := step B n/2) (d := tau B W.ncard/16) hw' hwn
    (by positivity) (by linarith) (by linarith)
  have hc := mul_le_mul_of_nonneg_right hstep (show 0 ≤ (W.ncard : ℝ) by positivity)
  rw [mul_assoc] at hc
  refine ⟨_,_,h₆.1,h₇.1,hc.trans h₆.2,hc.trans h₇.2,?_⟩
  obtain ⟨X,Y,hX,hY,hx,hy,A,hr,hE⟩ := h
  refine ⟨X,Y,hX,hY,hx,hy,A,hr.mono (rank_cost hB hD h₃ hw' hwn),?_⟩
  exact le_trans hE (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show err W.ncard (M+2) ≤ err n M ^ 3 / 2000 by linarith) (by positivity)) (by positivity))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem density_wide {V : Type} [Fintype V] {S : Set V}
    (hn : 1 < n) (hB : 0 < B) (h : 2 ≤ log (log n))
    (hc : (log (log n))⁻¹ ≤ σ/32)
    (hS : (n : ℝ) ^ (1 - σ/32) ≤ (S.ncard : ℝ)) :
    wide n σ ≤ power n (step B n)^⌈(log (log n))^B⌉₊ * S.ncard := by
  calc
    _ ≤ (n : ℝ) ^ (1 - ((log (log n))⁻¹ + σ/32)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.le) (by linarith)
    _ = power n (log (log n))⁻¹ * (n : ℝ) ^ (1 - σ/32) := (power_mul hn _ _).symm
    _ = exp (-(log n / log (log n))) * (n : ℝ) ^ (1 - σ/32) := by
      unfold power
      rw [div_eq_mul_inv (log (n : ℝ)) (log (log n)),neg_mul,mul_comm _ (log (n : ℝ))]
    _ ≤ _ := mul_le_mul (total_cost hn hB h) hS (by positivity)
      (pow_nonneg (power_pos _ _).le _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem get_ordinary (split : SplitLemma) (reassemble : Reassembly)
    (hC : 0 < C) (hρ : 0 < ρ) (hρ' : ρ < 1/4) (hσ : 0 < σ) (hσ' : σ < 1/4)
    (hM : 0 < M) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (R : Set V),
      Context G R n C ρ σ → ∀ S ⊆ R, (n : ℝ) ^ (1 - σ/32) ≤ (S.ncard : ℝ) →
      Ordinary G S ⌈(log (log n))^B⌉₊ (exp (-(log n / log (log n))) * S.ncard)
        (err n M) := by
  obtain ⟨D,hD,hs⟩ := local_splits (τ := tau B) split hC hρ hρ' hσ hσ'
    (show 0 < M+2 by positivity) (Or.inr ⟨B+4,by positivity,fun _ => rfl⟩)
  have ha := reassemble ρ σ M (D * (1 + (B+4))) hρ hρ' hσ hσ' hM (by positivity)
  filter_upwards [hs,ha,step_cost B,error_window hσ' hM,eventually_gt_atTop (1:ℕ),
    (wide_lim hσ').eventually (eventually_ge_atTop 4),
    loglog_lim.eventually (eventually_ge_atTop 2),
    loglog_lim.eventually (eventually_ge_atTop ((σ/32)⁻¹)),
    loglog_lim.eventually (eventually_ge_atTop (√((2:ℝ)^(B+4))))] with
    n hs' ha' hc he hn hw h h₁ h₂
  intro V _ G R hR S hS hS'
  have hbig : (2:ℝ)^(B+4) ≤ log (log n)^2 := (Real.sq_sqrt (show (0:ℝ) ≤ (2:ℝ)^(B+4) by positivity)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₂ 2)
  have hlog : 0 < log (log n) := lt_of_lt_of_le (by norm_num) h
  have hstep : 0 < step B n := by unfold step; positivity
  have hex : (log (log n))⁻¹ ≤ σ/32 := by
    exact (inv_le_comm₀ hlog (by positivity)).mpr h₁
  have hwide := density_wide hn hB h hex hS'
  have hc' := iter_classes (power_pos n (step B n)) (power_le_one hn hstep.le)
    (show 0 < err n M ^ 3 / 2000 by have := err_pos n M; positivity)
    (fun W hW hsize => ordinary_split hB hD hs' hbig hc h hR hW hsize
      (hw.trans hsize) (he W.ncard hsize)) hS hwide
  refine Family.mono hc' (mul_le_mul_of_nonneg_right (total_cost hn hB h) (by positivity)) ?_
  rintro X hX Y hY hd hx hy ⟨A,hr,hE⟩
  have hδ := err_pos n M
  have hE' : MeanLE G X Y A (err n M ^ 3 / 64) := by
    exact le_trans hE (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 18 * (err n M ^ 3 / 2000) ≤ err n M ^ 3 / 64 by linarith [pow_pos hδ 3])
      (by positivity)) (by positivity))
  have hn' := ha' G R X Y A hR.size hR.rich (hX.trans hS) (hY.trans hS) hd
    (hwide.trans hx) (hwide.trans hy) hr hE'
  have h₁' := (he n (by
    unfold wide
    exact Real.rpow_le_self_of_one_le (by exact_mod_cast hn.le) (by linarith))).2.1
  have hE'' : MeanLE G X Y A (err n M ^ 2 / 16) := by
    exact le_trans hE' (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show err n M ^ 3 / 64 ≤ err n M ^ 2 / 16 by
        nlinarith [mul_le_mul_of_nonneg_left h₁' (sq_nonneg (err n M))])
      (by positivity)) (by positivity))
  apply (hn'.actual (by positivity) hE'').mono
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq hδ.le,
    (show √(16 : ℝ) = 4 by norm_num)]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pool_lemma (split : SplitLemma) (extract : Extraction) (reassemble : Reassembly) :
    PoolLemma := by
  intro C ρ σ M B hC hρ hρ' hσ hσ' hM hB
  have h := fun a : ℝ => get_blocks (α := a) split extract hC hρ hρ' hσ hσ' hM
  obtain ⟨D,ξ,hD,hξ,hsm⟩ := get_smalls h (show 3 ≤ (3:ℕ) by rfl)
    (show 0 < σ/1024 by positivity)
  refine ⟨D,ξ,hD,hξ,?_⟩
  filter_upwards [hsm,get_ordinary split reassemble hC hρ hρ' hσ hσ' hM hB,
    eventually_gt_atTop (1:ℕ)] with n hsm' hord hn
  intro V _ G R hR hr hb
  have hctx : Context G R n C ρ σ := ⟨hR,hr,hb⟩
  constructor
  · have ht : wide n σ ≤ power n (σ/1024) * R.ncard := by
      rw [hR,power_mul_card hn]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.le) (by linarith)
    have hfour := hsm' G R hctx R (Set.Subset.refl _) ht
    unfold Small at hfour
    rw [hR,power_mul_card hn] at hfour
    rw [hR]
    exact hfour
  · rw [hR]
    exact hord G R hctx
end
end Bounty.Regular82.Pool
end SourcePoolProof
section SourcePoolDivision
namespace Bounty.Regular82.Pool
open Real Function
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S T : Set V}
  {A : V → V → ZMod 2} {K : V → V → ℝ} {ε δ η κ s : ℝ}
  {I J : Type} [Fintype I] [Fintype J] {X : I → Set V} {Y : J → Set V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Division (S : Set V) (X : I → Set V) : Prop where
  sub : ∀ i, X i ⊆ S
  sum : ∀ f : V → ℝ, (∑ i, ∑ x ∈ (X i).toFinset, f x) = ∑ x ∈ S.toFinset, f x
end
end Bounty.Regular82.Pool
end SourcePoolDivision
section SourcePoolTiles
namespace Bounty.Regular82.Pool
open Real Function
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S T : Set V}
  {A : V → V → ZMod 2} {K : V → V → ℝ} {ε δ η κ s : ℝ}
  {I J : Type} [Fintype I] [Fintype J] {X : I → Set V} {Y : J → Set V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Division.card (h : Division S X) : ∑ i, ((X i).ncard : ℝ) = S.ncard := by
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card'] using
    h.sum (fun _ => 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Division.grid (h : Division S X) (h' : Division T Y) (f : V → V → ℝ) :
    (∑ p : I × J, ∑ x ∈ (X p.1).toFinset, ∑ y ∈ (Y p.2).toFinset, f x y) =
    ∑ x ∈ S.toFinset, ∑ y ∈ T.toFinset, f x y := by
  rw [Fintype.sum_prod_type, ← h.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j, ∑ x ∈ (X i).toFinset, ∑ y ∈ (Y j).toFinset, f x y) = _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => h'.sum (f x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mass (X : I → Set V) (Y : J → Set V) (p : I × J) : ℝ :=
  (X p.1).ncard * ((Y p.2).ncard : ℝ)
omit [Fintype V] [Fintype I] [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_nonneg (X : I → Set V) (Y : J → Set V) (p : I × J) : 0 ≤ mass X Y p := by
  unfold mass
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Division.mass_sum (h : Division S X) (h' : Division T Y) :
    ∑ p, mass X Y p = S.ncard * (T.ncard : ℝ) := by
  simp only [mass,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,h.card,h'.card]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Tiles (S T : Set V) (K : V → V → ℝ) (s ε κ : ℝ) : Prop :=
  ∃ (m n : ℕ) (X : Fin m → Set V) (Y : Fin n → Set V) (d : Fin m × Fin n → ℝ),
    Division S X ∧ Division T Y ∧ (∀ p, 0 ≤ d p) ∧
    (∑ p, d p) ≤ κ * S.ncard * T.ncard ∧
    ∀ p, (s ≤ ((X p.1).ncard : ℝ) ∧ s ≤ ((Y p.2).ncard : ℝ) ∧
      NormLE (X p.1) (Y p.2) K ε) ∨ mass X Y p ≤ d p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tiles.of_parts {m n : ℕ} {X : Fin (m+1) → Set V} {Y : Fin (n+1) → Set V} {p ρ : ℝ}
    (hX : Division S X) (hY : Division T Y)
    (hp : ((X 0).ncard : ℝ) ≤ p * S.ncard) (hp' : ((Y 0).ncard : ℝ) ≤ p * T.ncard)
    (hx : ∀ i, i ≠ 0 → s ≤ ((X i).ncard : ℝ)) (hy : ∀ j, j ≠ 0 → s ≤ ((Y j).ncard : ℝ))
    (he : MeanLE G S T A δ) (hρ : 0 < ρ) (hc : 2*p + (4/ρ)*δ ≤ κ)
    (h : ∀ i, i ≠ 0 → ∀ j, j ≠ 0 →
      ρ/4 * (X i).ncard * (Y j).ncard ≤
        ∑ x ∈ (X i).toFinset, ∑ y ∈ (Y j).toFinset, error G A x y ∨
      NormLE (X i) (Y j) (sign A) ε) :
    Tiles S T (sign A) s ε κ := by
  let E (q : Fin (m+1) × Fin (n+1)) :=
    ∑ x ∈ (X q.1).toFinset, ∑ y ∈ (Y q.2).toFinset, error G A x y
  let a (q : Fin (m+1) × Fin (n+1)) := if q.1 = 0 then mass X Y q else 0
  let b (q : Fin (m+1) × Fin (n+1)) := if q.2 = 0 then mass X Y q else 0
  have ha : ∀ q, 0 ≤ a q := by intro q; unfold a; split; exact mass_nonneg _ _ _; exact le_rfl
  have hb : ∀ q, 0 ≤ b q := by intro q; unfold b; split; exact mass_nonneg _ _ _; exact le_rfl
  have hE : ∀ q, 0 ≤ 4/ρ * E q := fun q =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => error_nonneg G A x y)
  refine ⟨m+1,n+1,X,Y,fun q => a q + b q + 4/ρ * E q,hX,hY,
    fun q => add_nonneg (add_nonneg (ha q) (hb q)) (hE q),?_,?_⟩
  · have ha' : ∑ q, a q = (X 0).ncard * (T.ncard : ℝ) := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      simp [a,mass,← Finset.mul_sum,hY.card]
    have hb' : ∑ q, b q = S.ncard * ((Y 0).ncard : ℝ) := by
      simp [b,mass,Fintype.sum_prod_type,← Finset.sum_mul,hX.card]
    have hE' : (∑ q, E q) ≤ δ * S.ncard * T.ncard := by
      unfold E
      rw [hX.grid hY]
      exact he
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,ha',hb']
    calc
      _ ≤ p * S.ncard * T.ncard + S.ncard * (p * T.ncard) +
          4/ρ * (δ * S.ncard * T.ncard) := by gcongr
      _ = (2*p + (4/ρ)*δ) * S.ncard * T.ncard := by ring
      _ ≤ _ := by gcongr
  · intro q
    by_cases h₁ : q.1 = 0
    · right
      have ha' : a q = mass X Y q := ite_eq_left h₁
      linarith [hb q,hE q]
    by_cases h₂ : q.2 = 0
    · right
      have hb' : b q = mass X Y q := ite_eq_left h₂
      linarith [ha q,hE q]
    rcases h _ h₁ _ h₂ with h₃|h₃
    · right
      refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (ha q) (hb q)))
      rw [div_mul_eq_mul_div,le_div_iff₀ hρ]
      unfold mass E
      linarith
    · exact Or.inl ⟨hx _ h₁,hy _ h₂,h₃⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tiles.select (h : Tiles S T (sign A) s ε (1/2)) (he : MeanLE G S T A (δ/4))
    (hδ : 0 < δ) (hs : 0 < (S.ncard : ℝ)) (ht : 0 < (T.ncard : ℝ)) :
    ∃ X Y : Set V, X ⊆ S ∧ Y ⊆ T ∧ s ≤ X.ncard ∧ s ≤ Y.ncard ∧
      NormLE X Y (sign A) ε ∧ MeanLE G X Y A δ := by
  obtain ⟨m,n,X,Y,d,hX,hY,hd,hbudget,hgood⟩ := h
  by_contra hh
  have hc : ∀ q : Fin m × Fin n, δ * mass X Y q ≤ δ * d q +
      ∑ x ∈ (X q.1).toFinset, ∑ y ∈ (Y q.2).toFinset, error G A x y := by
    intro q
    rcases hgood q with ⟨hx,hy,hn⟩|hbad
    · have ht' : ¬ MeanLE G (X q.1) (Y q.2) A δ :=
        fun ht' => hh ⟨_,_,hX.sub _,hY.sub _,hx,hy,hn,ht'⟩
      exact le_trans (by rw [mass,← mul_assoc]; exact (not_le.mp ht').le)
        (le_add_of_nonneg_left (mul_nonneg hδ.le (hd q)))
    · exact le_trans (mul_le_mul_of_nonneg_left hbad hδ.le) (le_add_of_nonneg_right
        (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => error_nonneg G A x y))
  have ht' := Finset.sum_le_sum (s := Finset.univ) (fun q _ => hc q)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hX.mass_sum hY,
    hX.grid hY] at ht'
  unfold MeanLE at he
  linarith [mul_le_mul_of_nonneg_left hbudget hδ.le,mul_pos (mul_pos hδ hs) ht]
end
end Bounty.Regular82.Pool
end SourcePoolTiles
section SourcePoolTileNorm
namespace Bounty.Regular82.Pool
open Real Function
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S T : Set V}
  {A : V → V → ZMod 2} {K : V → V → ℝ} {ε δ η κ s : ℝ}
  {I J : Type} [Fintype I] [Fintype J] {X : I → Set V} {Y : J → Set V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sign_sq (A : V → V → ZMod 2) (x y : V) : (sign A x y)^2 = 1 := by
  unfold sign
  split <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sign_trivial (S T : Set V) (A : V → V → ZMod 2) :
    NormLE S T (sign A) 1 := by
  apply normLE_of_sq (by norm_num)
  simp only [sign_sq,Finset.sum_const,nsmul_eq_mul,mul_one,one_pow,one_mul,
    ← Set.ncard_eq_toFinset_card',le_refl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_cs (h : Division S X) (h' : Division T Y)
    (f g : V → ℝ) (d : I × J → ℝ) (hd : ∀ p, 0 ≤ d p) :
    (∑ p, √(d p) * √(∑ x ∈ (X p.1).toFinset, (f x)^2) *
      √(∑ y ∈ (Y p.2).toFinset, (g y)^2)) ≤
    √(∑ p, d p) * √(∑ x ∈ S.toFinset, (f x)^2) * √(∑ y ∈ T.toFinset, (g y)^2) := by
  let u i := ∑ x ∈ (X i).toFinset, (f x)^2
  let v j := ∑ y ∈ (Y j).toFinset, (g y)^2
  have hu : ∀ i, 0 ≤ u i := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : ∀ j, 0 ≤ v j := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu' : ∑ i, u i = ∑ x ∈ S.toFinset, (f x)^2 := h.sum (fun x => (f x)^2)
  have hv' : ∑ j, v j = ∑ y ∈ T.toFinset, (g y)^2 := h'.sum (fun y => (g y)^2)
  have hc := Real.sum_sqrt_mul_sqrt_le (g := fun p : I × J => u p.1 * v p.2) Finset.univ hd
    (fun p => mul_nonneg (hu p.1) (hv p.2))
  have he : (∑ p : I × J, u p.1 * v p.2) = (∑ i, u i) * (∑ j, v j) := by
    simp only [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]
  rw [he,Real.sqrt_mul (Finset.sum_nonneg fun i _ => hu i),hu',hv',← mul_assoc] at hc
  refine le_trans ?_ hc
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Real.sqrt_mul (hu _),← mul_assoc]
  <;> exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tiles.norm (h : Tiles S T (sign A) s ε κ) (hε : 0 ≤ ε) (hκ : 0 ≤ κ) :
    NormLE S T (sign A) (ε + √κ) := by
  obtain ⟨m,n,X,Y,d,hX,hY,hd,hbudget,hgood⟩ := h
  intro f g
  let u i := √(∑ x ∈ (X i).toFinset, (f x)^2)
  let v j := √(∑ y ∈ (Y j).toFinset, (g y)^2)
  let U := √(∑ x ∈ S.toFinset, (f x)^2)
  let W := √(∑ y ∈ T.toFinset, (g y)^2)
  let B (p : Fin m × Fin n) := ∑ x ∈ (X p.1).toFinset, ∑ y ∈ (Y p.2).toFinset,
    f x * sign A x y * g y
  have hb : ∀ p, |B p| ≤ ε * (√(mass X Y p) * u p.1 * v p.2) +
      √(d p) * u p.1 * v p.2 := by
    intro p
    have hu : 0 ≤ u p.1 := Real.sqrt_nonneg _
    have hv : 0 ≤ v p.2 := Real.sqrt_nonneg _
    rcases hgood p with ⟨_,_,hp⟩|hp
    · refine (hp f g).trans ?_
      unfold u v mass
      simp only [mul_assoc]
      exact le_add_of_nonneg_right (by positivity)
    · have ht := sign_trivial (X p.1) (Y p.2) A f g
      rw [one_mul] at ht
      refine ht.trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp) hu) hv
  have hc := grid_cs hX hY f g (mass X Y) (mass_nonneg X Y)
  rw [hX.mass_sum hY] at hc
  have hc' := grid_cs hX hY f g d hd
  have hq : √(∑ p, d p) ≤ √κ * √(S.ncard * (T.ncard : ℝ)) := by
    rw [← Real.sqrt_mul hκ, ← mul_assoc]
    exact Real.sqrt_le_sqrt hbudget
  rw [← hX.grid hY (fun x y => f x * sign A x y * g y)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun p _ => hb p)).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hc hε) hc').trans ?_
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq (show 0 ≤ U by unfold U; positivity))
    (show 0 ≤ W by unfold W; positivity)
  unfold U W at hh
  simp only [add_mul,mul_assoc] at hh ⊢
  exact add_le_add le_rfl hh
end
end Bounty.Regular82.Pool
end SourcePoolTileNorm
section SourcePairEstimate
namespace Bounty.Regular82.Pairing
open Finset Ent Real
open scoped Classical ComplexConjugate
noncomputable section
variable {X Y F G : Type} [Fintype X] [Fintype Y]
variable [AddCommGroup F] [AddCommGroup G] [Fintype F] [Fintype G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bil_eq (J : X → Y → ℂ) (a : X → ℂ) (b : Y → ℂ) :
    bil J a b = ∑ y, b y * fourier J a y := by
  unfold bil fourier
  rw [sum_comm]
  simp_rw [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bil_trans (J : X → Y → ℂ) (a : X → ℂ) (b : Y → ℂ) :
    bil J a b = bil (trans J) b a := by
  unfold bil trans
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bil_le_major {b : Y → ℂ} {q : Y → ℝ} (hb : ∀ y, ‖b y‖ ≤ q y)
    (J : X → Y → ℂ) (a : X → ℂ) : ‖bil J a b‖ ≤ major J a q := by
  rw [bil_eq]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def phase (z : ℂ) : ℂ := (‖z‖ : ℂ) / z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem phase_mul (z : ℂ) : phase z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  exact div_mul_cancel₀ _ hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem phase_le (z : ℂ) : ‖phase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [phase, hz]
  rw [phase, norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem major_switch {p : X → ℝ} {q : Y → ℝ} (hq : Prob q) {a : X → ℂ}
    (ha : ∀ x, ‖a x‖ ≤ p x) (J : X → Y → ℂ) :
    ∃ b : Y → ℂ, (∀ y, ‖b y‖ ≤ q y) ∧ major J a q ≤ major (trans J) b p := by
  let b := fun y => (q y : ℂ) * phase (fourier J a y)
  refine ⟨b, fun y => ?_, ?_⟩
  · dsimp [b]
    rw [norm_mul, Complex.norm_of_nonneg (hq.1 _)]
    exact mul_le_of_le_one_right (hq.1 _) (phase_le _)
  have he : bil J a b = (major J a q : ℂ) := by
    rw [bil_eq]
    simp only [b, mul_assoc, phase_mul, major, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [← Complex.norm_of_nonneg (major_nn hq J a), ← he, bil_trans]
  exact bil_le_major ha _ _
variable {K : F → G → ℂ} {p : F → ℝ} {q : G → ℝ} {a : F → ℂ} {b : G → ℂ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem major_sq (h : Bichar K) (hs : Separates K) (p : F → ℝ)
    (hb : ∀ y, ‖b y‖ ≤ q y) :
    major (trans K) b p ^ 2 ≤ energy p * ((Fintype.card F : ℝ) * energy q) := by
  refine (sum_mul_sq_le_sq_mul_sq univ p (fun x => ‖fourier (trans K) b x‖)).trans ?_
  rw [parseval h hs]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun x _ => sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hb y) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bil_power (h : Bichar K) (hs : Separates K) (hp : Prob p) (hq : Prob q)
    (ha : ∀ x, ‖a x‖ ≤ p x) (hb : ∀ y, ‖b y‖ ≤ q y) (i j : ℕ) :
    ((‖bil K a b‖ ^ (2 ^ i)) ^ (2 ^ j)) ^ 2 ≤
      energy (dyad p i) * ((Fintype.card F : ℝ) * energy (dyad q j)) := by
  obtain ⟨c, hc, hsw⟩ := major_switch hq (iter_le ha i) K
  have h₁ := (pow_le_pow_left₀ (norm_nonneg _) (bil_le_major hb K a) (2 ^ i)).trans
    ((major_pow h hq a i).trans hsw)
  have h₂ := (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) h₁ (2 ^ j)).trans
    (major_pow h.transpose (prob_dyad hp i) c j)
  exact (pow_le_pow_left₀ (pow_nonneg (pow_nonneg (norm_nonneg _) _) _) h₂ 2).trans
    (major_sq h hs _ (iter_le hc j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem power_to_exp {u R : ℝ} (j : ℕ)
    (hu : ((u ^ (2 ^ j)) ^ (2 ^ j)) ^ 2 ≤ exp (-3 * R / 4) * (exp R * exp (-3 * R / 4))) :
    u ≤ exp (-R / (4 * (2 : ℝ) ^ (2 * j))) := by
  refine le_of_pow_le_pow_left₀ (n := 2 ^ j) (by positivity) (by positivity) ?_
  refine le_of_pow_le_pow_left₀ (n := 2 ^ j) (by positivity) (by positivity) ?_
  refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) (hu.trans ?_)
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  push_cast
  rw [two_mul j, pow_add]
  apply le_of_eq
  field_simp
  <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rate (R : ℝ) (j : ℕ) : ℝ := exp (-R / (4 * (2 : ℝ) ^ (2 * j)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bil_le (h : Bichar K) (hs : Separates K) (hp : Prob p) (hq : Prob q)
    (ha : ∀ x, ‖a x‖ ≤ p x) (hb : ∀ y, ‖b y‖ ≤ q y) {j : ℕ} {R : ℝ}
    (hR : (Fintype.card F : ℝ) = exp R)
    (hep : energy (dyad p j) ≤ exp (-3 * R / 4))
    (heq : energy (dyad q j) ≤ exp (-3 * R / 4)) :
    ‖bil K a b‖ ≤ rate R j := by
  apply power_to_exp
  refine (bil_power h hs hp hq ha hb j j).trans ?_
  rw [hR]
  have he0 : 0 ≤ energy (dyad q j) := sum_nonneg fun y _ => sq_nonneg _
  exact mul_le_mul hep (mul_le_mul_of_nonneg_left heq (exp_pos R).le)
    (mul_nonneg (exp_pos R).le he0) (exp_pos _).le
end
end Bounty.Regular82.Pairing
end SourcePairEstimate
section SourcePairNorm
namespace Bounty.Regular82.Pairing
open Finset Ent Real
open scoped Classical
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def weighted (p : X → ℝ) (f : X → ℂ) (x : X) : ℂ := (p x : ℂ) * f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def avg (p : X → ℝ) (q : Y → ℝ) (J : X → Y → ℂ) (f : X → ℂ) (g : Y → ℂ) : ℂ :=
  bil J (weighted p f) (weighted q g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def l1 (p : X → ℝ) (f : X → ℂ) : ℝ := ∑ x, p x * ‖f x‖
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def l2 (p : X → ℝ) (f : X → ℂ) : ℝ := √(∑ x, p x * ‖f x‖ ^ 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def clip (A : ℝ) (f : X → ℂ) (x : X) : ℂ := if ‖f x‖ ≤ A then f x else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tail (A : ℝ) (f : X → ℂ) (x : X) : ℂ := f x - clip A f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def opRate (R : ℝ) (j : ℕ) : ℝ := 3 * exp (-R / (16 * (2 : ℝ) ^ (2 * j)))
variable {p : X → ℝ} {q : Y → ℝ} {J : X → Y → ℂ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem l1_nn (hp : Prob p) (f : X → ℂ) : 0 ≤ l1 p f :=
  sum_nonneg fun x _ => mul_nonneg (hp.1 x) (norm_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem l2_nn (p : X → ℝ) (f : X → ℂ) : 0 ≤ l2 p f := sqrt_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem l2_sq (hp : Prob p) (f : X → ℂ) : l2 p f ^ 2 = ∑ x, p x * ‖f x‖ ^ 2 :=
  sq_sqrt (sum_nonneg fun x _ => mul_nonneg (hp.1 x) (sq_nonneg _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem l1_le_l2 (hp : Prob p) (f : X → ℂ) : l1 p f ≤ l2 p f := by
  apply le_of_sq_le_sq _ (l2_nn p f)
  rw [l2_sq hp]
  exact jensen hp (fun x => ‖f x‖)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem avg_le_l1 (hp : Prob p) (hq : Prob q) (hJ : ∀ x y, ‖J x y‖ ≤ 1)
    (f : X → ℂ) (g : Y → ℂ) : ‖avg p q J f g‖ ≤ l1 p f * l1 q g := by
  unfold avg bil l1
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  simp only [weighted, norm_mul, Complex.norm_of_nonneg (hp.1 x),
    Complex.norm_of_nonneg (hq.1 y)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (mul_nonneg (hp.1 _) (norm_nonneg _)) (hJ x y))
    (mul_nonneg (hq.1 _) (norm_nonneg _))
omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clip_le (A : ℝ) (f : X → ℂ) (x : X) : ‖clip A f x‖ ≤ ‖f x‖ := by
  unfold clip
  split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem l1_clip (hp : Prob p) (A : ℝ) (f : X → ℂ) : l1 p (clip A f) ≤ l2 p f := by
  refine le_trans ?_ (l1_le_l2 hp f)
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (clip_le A f x) (hp.1 _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem l1_tail (hp : Prob p) {B : ℝ} (hB : 0 < B) (f : X → ℂ) :
    l1 p (tail (B * l2 p f) f) ≤ B⁻¹ * l2 p f := by
  rcases (l2_nn p f).eq_or_lt with hz | hz
  · have hf : l1 p (tail (B * l2 p f) f) ≤ l1 p f := by
      refine sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (hp.1 _))
      unfold tail clip
      split <;> simp
    exact hf.trans ((l1_le_l2 hp f).trans (by rw [← hz, mul_zero]))
  apply le_of_mul_le_mul_left _ (mul_pos hB hz)
  rw [show B * l2 p f * (B⁻¹ * l2 p f) = l2 p f ^ 2 by field_simp, l2_sq hp]
  unfold l1
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hp.1 _)
  unfold tail clip
  split
  · simp [sq_nonneg]
  · next hx =>
    rw [sub_zero, sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge hx) (norm_nonneg _)
omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clip_factor {A : ℝ} (hA : 0 ≤ A) (f : X → ℂ) :
    ∃ a : X → ℂ, (∀ x, ‖a x‖ ≤ 1) ∧ clip A f = fun x => (A : ℂ) * a x := by
  rcases hA.eq_or_lt with he | he
  · subst A
    refine ⟨fun _ => 0, fun _ => by simp, ?_⟩
    funext x
    unfold clip
    split
    · next hx => simp [norm_le_zero_iff.mp hx]
    · simp
  refine ⟨fun x => clip A f x / A, fun x => ?_, ?_⟩
  · rw [norm_div, Complex.norm_of_nonneg hA, div_le_iff₀ he, one_mul]
    unfold clip
    split
    · assumption
    · simpa
  funext x
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr he.ne')]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem avg_clip {ε A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ a b, (∀ x, ‖a x‖ ≤ 1) → (∀ y, ‖b y‖ ≤ 1) → ‖avg p q J a b‖ ≤ ε)
    (f : X → ℂ) (g : Y → ℂ) :
    ‖avg p q J (clip A f) (clip C g)‖ ≤ A * C * ε := by
  obtain ⟨a, ha, hea⟩ := clip_factor hA f
  obtain ⟨b, hb, heb⟩ := clip_factor hC g
  have he : avg p q J (clip A f) (clip C g) = (A : ℂ) * C * avg p q J a b := by
    rw [hea, heb]
    simp only [avg, bil, weighted, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he, norm_mul, norm_mul, Complex.norm_of_nonneg hA, Complex.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_left (h a b ha hb) (mul_nonneg hA hC)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem avg_split (p : X → ℝ) (q : Y → ℝ) (J : X → Y → ℂ) (A C : ℝ)
    (f : X → ℂ) (g : Y → ℂ) :
    avg p q J f g = avg p q J (clip A f) (clip C g) +
      avg p q J (tail A f) g + avg p q J (clip A f) (tail C g) := by
  simp only [avg, bil, weighted, tail, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem avg_truncate (hp : Prob p) (hq : Prob q) (hJ : ∀ x y, ‖J x y‖ ≤ 1)
    {ε B : ℝ} (hB : 0 < B)
    (h : ∀ a b, (∀ x, ‖a x‖ ≤ 1) → (∀ y, ‖b y‖ ≤ 1) → ‖avg p q J a b‖ ≤ ε)
    (f : X → ℂ) (g : Y → ℂ) :
    ‖avg p q J f g‖ ≤ (B^2 * ε + 2 * B⁻¹) * l2 p f * l2 q g := by
  let A := B * l2 p f
  let C := B * l2 q g
  have h₁ := avg_clip (mul_nonneg hB.le (l2_nn p f)) (mul_nonneg hB.le (l2_nn q g)) h f g
  have h₂ := (avg_le_l1 hp hq hJ (tail A f) g).trans
    (mul_le_mul (l1_tail hp hB f) (l1_le_l2 hq g) (l1_nn hq g)
      (mul_nonneg (inv_nonneg.mpr hB.le) (l2_nn p f)))
  have h₃ := (avg_le_l1 hp hq hJ (clip A f) (tail C g)).trans
    (mul_le_mul (l1_clip hp A f) (l1_tail hq hB g) (l1_nn hq _) (l2_nn p f))
  rw [avg_split p q J A C f g]
  refine (norm_add_le _ _).trans (le_trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃) ?_)
  exact le_of_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem truncate_rate {R : ℝ} (hR : 0 ≤ R) (j : ℕ) :
    exp (R / (16 * (2 : ℝ) ^ (2 * j))) ^ 2 * rate R j +
      2 * (exp (R / (16 * (2 : ℝ) ^ (2 * j))))⁻¹ ≤ opRate R j := by
  have he : exp (R / (16 * (2 : ℝ) ^ (2 * j))) ^ 2 * rate R j ≤
      exp (-R / (16 * (2 : ℝ) ^ (2 * j))) := by
    rw [rate, sq, ← exp_add, ← exp_add, exp_le_exp]
    field_simp
    linarith
  unfold opRate
  rw [← exp_neg, ← neg_div]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem avg_operator (hp : Prob p) (hq : Prob q) (hJ : ∀ x y, ‖J x y‖ ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) {j : ℕ}
    (h : ∀ a b, (∀ x, ‖a x‖ ≤ 1) → (∀ y, ‖b y‖ ≤ 1) → ‖avg p q J a b‖ ≤ rate R j)
    (f : X → ℂ) (g : Y → ℂ) :
    ‖avg p q J f g‖ ≤ opRate R j * l2 p f * l2 q g := by
  refine (avg_truncate hp hq hJ (exp_pos (R / (16 * (2 : ℝ) ^ (2 * j)))) h f g).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (truncate_rate hR j) (l2_nn p f)) (l2_nn q g)
end
end Bounty.Regular82.Pairing
end SourcePairNorm
section SourceResidueRich
namespace Bounty.Regular82.Residue
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} [NeZero m] {X Y K : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def err (z w : ZMod m) : ℝ := if z = w then 0 else 1
omit [NeZero m] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem err_nonneg (z w : ZMod m) : 0 ≤ err z w := by
  unfold err
  split <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def RichOn (A : Y → X → ZMod m) (S : Finset X) (T : Finset Y) (ρ M E : ℝ) : Prop :=
  ∀ U ⊆ T, M ≤ U.card → ∃ B : Finset X, (B.card : ℝ) ≤ E ∧
    ∀ x ∈ S, x ∉ B → ∀ z : ZMod m, ρ * U.card ≤ ∑ y ∈ U, err (A y x) z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem large_slice (g : Y → ZMod m) (T : Finset Y) :
    ∃ (U : Finset Y) (z : ZMod m), U ⊆ T ∧ (T.card : ℝ) / m ≤ U.card ∧
      ∀ y ∈ U, g y = z := by
  let n := fun z => (T.filter fun t => g t = z).card
  obtain ⟨z,-,hz⟩ := univ.exists_max_image n univ_nonempty
  refine ⟨T.filter (fun t => g t = z), z, filter_subset _ _, ?_,
    fun y hy => (mem_filter.mp hy).2⟩
  have hc : T.card = ∑ z, n z := card_eq_sum_card_fiberwise (fun t _ => mem_univ (g t))
  have hs := sum_le_sum hz
  rw [← hc, sum_const, card_univ, ZMod.card, smul_eq_mul, mul_comm] at hs
  rw [div_le_iff₀ (by exact_mod_cast NeZero.pos m : 0 < (m : ℝ))]
  exact_mod_cast hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem few_patterns [Fintype K] {A : Y → X → ZMod m} (B : Y → X → ZMod m)
    {S : Finset X} {T : Finset Y} {ρ M E : ℝ}
    (hr : RichOn A S T ρ M E) (hρ : 0 ≤ ρ)
    (typeOfRow : X → K) (pattern : K → Y → ZMod m) (shift : X → ZMod m)
    (he : ∀ x ∈ S, ∀ y ∈ T, B y x = pattern (typeOfRow x) y + shift x)
    (hm : M ≤ (T.card : ℝ) / m)
    (hk : (Fintype.card K : ℝ) * E ≤ S.card / 2) :
    ρ / (2 * m) * S.card * T.card ≤
      ∑ x ∈ S, ∑ y ∈ T, err (A y x) (B y x) := by
  choose U z hu hsize hval using fun k => large_slice (pattern k) T
  choose J hJ hg using fun k => hr (U k) (hu k) (hm.trans (hsize k))
  let D := univ.biUnion J
  have hD : (D.card : ℝ) ≤ S.card / 2 := by
    calc
      _ ≤ ∑ k, ((J k).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _ : K, E := sum_le_sum (fun k _ => hJ k)
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul, card_univ]; exact hk
  have hs : (S.card : ℝ) / 2 ≤ ((S \ D).card : ℝ) := by
    have h : (S.card : ℝ) ≤ ((S \ D).card : ℝ) + D.card :=
      by exact_mod_cast (card_le_card_sdiff_add_card : S.card ≤ (S \ D).card + D.card)
    linarith
  have hrow (x : X) (hx : x ∈ S \ D) :
      ρ * ((T.card : ℝ) / m) ≤ ∑ y ∈ T, err (A y x) (B y x) := by
    obtain ⟨hS,hD⟩ := mem_sdiff.mp hx
    let k := typeOfRow x
    have hj : x ∉ J k := fun h => hD (mem_biUnion.mpr ⟨k,mem_univ _,h⟩)
    apply (mul_le_mul_of_nonneg_left (hsize k) hρ).trans
    apply (hg k x hS hj (z k + shift x)).trans
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (hu k) (fun _ _ _ => err_nonneg _ _))
    apply sum_le_sum
    intro y hy
    rw [he x hS y (hu k hy), hval k y hy]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := S) (t := D))
    (fun _ _ _ => sum_nonneg fun _ _ => err_nonneg _ _))
  apply le_trans _ (sum_le_sum hrow)
  rw [sum_const, nsmul_eq_mul]
  exact le_trans (le_of_eq (by ring :
    ρ / (2 * m) * S.card * T.card = S.card / 2 * (ρ * ((T.card : ℝ) / m))))
    (mul_le_mul_of_nonneg_right hs (by positivity))
variable {V : Type} [Fintype V] {G : SimpleGraph V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def incidence (G : SimpleGraph V) (m : ℕ) (y x : V) : ZMod m :=
  if G.Adj x y then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_graph {R : Set V} {ρ σ : ℝ} (h : Rich.IsRich G R ρ σ) (hm : 2 ≤ m)
    {S T : Finset V} (hS : (S : Set V) ⊆ R) (hT : (T : Set V) ⊆ R) :
    RichOn (incidence G m) S T ρ ((R.ncard : ℝ) ^ (1 - σ))
      ((R.ncard : ℝ) ^ (1 / 8 : ℝ)) := by
  intro U hU hsize
  have hu : (U : Set V) ⊆ R := fun x hx => hT (hU hx)
  have he := h U hu (by simpa using hsize)
  rw [Set.ncard_coe_finset] at he
  let B : Set V := {x | x ∈ R ∧ ((degIn G U x : ℝ) < ρ * U.card ∨
    (U.card : ℝ) - degIn G U x < ρ * U.card)}
  refine ⟨B.toFinset, by rw [← Set.ncard_coe_finset, Set.coe_toFinset]; exact he, ?_⟩
  intro x hx hb z
  have hb' : x ∉ B := by simpa using hb
  have hboth : ρ * U.card ≤ (degIn G U x : ℝ) ∧
      ρ * U.card ≤ (U.card : ℝ) - degIn G U x := by
    simp only [B, Set.mem_ofPred_eq, hS hx, true_and, not_or, not_lt] at hb'
    exact hb'
  have hdeg : degIn G U x = (U.filter (G.Adj x)).card := by
    rw [degIn, ← Set.ncard_coe_finset]
    congr 1
    ext
    simp
  rw [hdeg] at hboth
  have : Fact (1 < m) := ⟨hm⟩
  by_cases hz : z = 0
  · subst z
    apply hboth.1.trans
    rw [card_filter, Nat.cast_sum]
    apply sum_le_sum
    intro y _
    by_cases hy : G.Adj x y <;> simp [incidence, err, hy]
  · have hsum := card_filter_add_card_filter_not (s := U) (G.Adj x)
    have hcast : (((U.filter fun y => ¬G.Adj x y).card : ℝ)) =
        (U.card : ℝ) - (U.filter (G.Adj x)).card :=
      by rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast hsum
    apply hboth.2.trans
    rw [← hcast, card_filter, Nat.cast_sum]
    apply sum_le_sum
    intro y _
    by_cases hy : G.Adj x y
    · simp only [hy, not_true_eq_false, ↓reduceIte, Nat.cast_zero]
      exact err_nonneg _ _
    · simp [incidence, err, hy, Ne.symm hz]
end
end Bounty.Regular82.Residue
end SourceResidueRich
section SourcePairQuot
namespace Bounty.Regular82.Pairing
open Finset Ent Real
open scoped Classical ComplexConjugate
noncomputable section
variable {F G : Type} [AddCommGroup F] [AddCommGroup G] {K : F → G → ℂ}
namespace Bichar
variable (h : Bichar K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restrict (U : AddSubgroup F) (V : AddSubgroup G) (h : Bichar K) :
    Bichar (fun x : U => fun y : V => K x y) :=
  ⟨fun _ _ => h.norm _ _, fun _ _ _ => h.left _ _ _, fun _ _ _ => h.right _ _ _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero_right (h : Bichar K) (x : F) : K x 0 = 1 := by
  simpa only [sub_self, h.conj] using h.sub x 0 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero_left (h : Bichar K) (y : G) : K 0 y = 1 := h.transpose.zero_right y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rightKernel (h : Bichar K) : AddSubgroup G where
  carrier := {y | ∀ x, K x y = 1}
  zero_mem' := fun x => h.zero_right x
/-
-/add_mem' := by
    intro y z hy hz x
    rw [h.right, hy x, hz x, mul_one]
  neg_mem' := by
    intro y hy x
    have he := h.right x y (-y)
    rw [add_neg_cancel, h.zero_right, hy x, one_mul] at he
    exact he.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def leftKernel (h : Bichar K) : AddSubgroup F := h.transpose.rightKernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eq_right (h : Bichar K) {y z : G}
    (hy : QuotientAddGroup.mk' h.rightKernel y = QuotientAddGroup.mk' h.rightKernel z)
    (x : F) : K x y = K x z := by
  have hu : y - z ∈ h.rightKernel := QuotientAddGroup.eq_iff_sub_mem.mp hy
  calc
    _ = K x ((y-z)+z) := by rw [sub_add_cancel]
    _ = _ := by rw [h.right, hu x, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eq_left (h : Bichar K) {x u : F}
    (hx : QuotientAddGroup.mk' h.leftKernel x = QuotientAddGroup.mk' h.leftKernel u)
    (y : G) : K x y = K u y := h.transpose.eq_right hx y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rep (U : AddSubgroup F) (x : F ⧸ U) : F := (QuotientAddGroup.mk'_surjective U x).choose
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mk_rep (U : AddSubgroup F) (x : F ⧸ U) : QuotientAddGroup.mk' U (rep U x) = x :=
  (QuotientAddGroup.mk'_surjective U x).choose_spec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def descend (h : Bichar K) (x : F ⧸ h.leftKernel) (y : G ⧸ h.rightKernel) : ℂ :=
  K (rep h.leftKernel x) (rep h.rightKernel y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem descend_mk (h : Bichar K) (x : F) (y : G) :
    h.descend (QuotientAddGroup.mk' h.leftKernel x) (QuotientAddGroup.mk' h.rightKernel y) =
    K x y := by
  unfold descend
  rw [h.eq_left (mk_rep _ _), h.eq_right (mk_rep _ _)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem descend_bichar (h : Bichar K) : Bichar h.descend := by
  constructor
  · exact fun _ _ => h.norm _ _
  · intro x u y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective h.leftKernel x
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective h.leftKernel u
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective h.rightKernel y
    rw [← map_add, h.descend_mk, h.descend_mk, h.descend_mk, h.left]
  · intro x y z
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective h.leftKernel x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective h.rightKernel y
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective h.rightKernel z
    rw [← map_add, h.descend_mk, h.descend_mk, h.descend_mk, h.right]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem descend_separates (h : Bichar K) : Separates h.descend := by
  intro y hy
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective h.rightKernel y
  rw [← map_zero (QuotientAddGroup.mk' h.rightKernel)]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [sub_zero]
  intro x
  rw [← h.descend_mk x y]
  exact hy _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem descend_separates_left (h : Bichar K) : Separates (trans h.descend) :=
  h.transpose.descend_separates
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate (h : Bichar K) (x₀ x : F) (y₀ y : G) :
    K (x₀ + x) (y₀ + y) = (K x₀ y₀ * K x y₀) * K x y * K x₀ y := by
  rw [h.left, h.right, h.right]
  ring
variable [Fintype F] [Fintype G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_le (h : Bichar K) (hs : Separates K) : Nat.card G ≤ Nat.card F := by
  let f : F → ℝ := fun x => ‖fourier (trans K) (fun _ => 1) x‖ ^ 2
  have h₀ : f 0 = (Fintype.card G : ℝ) ^ 2 := by
    simp [f, fourier, trans, h.zero_left]
  have h₁ : (∑ x, f x) = (Fintype.card F : ℝ) * Fintype.card G := by
    simpa [f] using parseval h hs (fun _ => 1)
  have h₂ : f 0 ≤ ∑ x, f x := single_le_sum (f := f) (fun x _ => sq_nonneg _) (mem_univ _)
  rw [h₀, h₁, sq] at h₂
  have h₃ := le_of_mul_le_mul_right h₂ (by positivity)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact_mod_cast h₃
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem descend_card (h : Bichar K) :
    Nat.card (F ⧸ h.leftKernel) = Nat.card (G ⧸ h.rightKernel) :=
  le_antisymm (h.descend_bichar.transpose.card_le h.descend_separates_left)
    (h.descend_bichar.card_le h.descend_separates)
end Bichar
variable [Fintype F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cap_quotient {p : F → ℝ} {l : ℝ} (hc : Cap p l) (U : AddSubgroup F) :
    Cap (push p (QuotientAddGroup.mk' U)) l := by
  intro V z
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective V z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective U y
  rw [← mass_eq_push, mass_push, mass_eq_push]
  have h := hc (V.comap (QuotientAddGroup.mk' U))
    (QuotientAddGroup.mk' (V.comap (QuotientAddGroup.mk' U)) x)
  have he : log (Nat.card F) = log (Nat.card (F ⧸ U)) + log (Nat.card U) := by
    have e := U.index_mul_card
    rw [AddSubgroup.index_eq_card] at e
    rw [← e, Nat.cast_mul, log_mul]
    · exact_mod_cast (Nat.card_pos (α := F ⧸ U)).ne'
    · exact_mod_cast (Nat.card_pos (α := U)).ne'
  rw [quotient_log, he, add_sub_add_right_eq_sub] at h
  exact h
end
end Bounty.Regular82.Pairing
end SourcePairQuot
section SourceResidueLow
namespace Bounty.Regular82.Residue
open Finset Pairing
open scoped Classical
noncomputable section
variable {m d : ℕ} [NeZero m] {X Y : Type} {S : Finset X} {T : Finset Y}
variable {U V : AddSubgroup (Fin d → ZMod m)}
variable {a : X → Fin d → ZMod m} {b : Y → Fin d → ZMod m}
variable {a₀ b₀ : Fin d → ZMod m} {φ : X → U} {ψ : Y → V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem low_order {A : Y → X → ZMod m} {ρ M E : ℝ}
    (hr : RichOn A S T ρ M E) (hρ : 0 ≤ ρ)
    (ha : ∀ x ∈ S, a x = (φ x).val + a₀) (hb : ∀ y ∈ T, b y = (ψ y).val + b₀)
    (hm : M ≤ (T.card : ℝ) / m)
    (hk : (Nat.card (U ⧸ ((dotChar_bichar m d).restrict U V).leftKernel) : ℝ) * E ≤
      S.card / 2) :
    ρ / (2 * m) * S.card * T.card ≤
      ∑ x ∈ S, ∑ y ∈ T, err (A y x) (∑ i, a x i * b y i) := by
  let h := (dotChar_bichar m d).restrict U V
  let K := U ⧸ h.leftKernel
  let c : X → K := fun x => QuotientAddGroup.mk' h.leftKernel (φ x)
  let rep : K → U := Bichar.rep h.leftKernel
  let P : K → Y → ZMod m := fun k y => ∑ i, ((rep k).val i + a₀ i) * (ψ y).val i
  let δ : X → ZMod m := fun x => ∑ i, a x i * b₀ i
  refine few_patterns (fun y x => ∑ i, a x i * b y i) hr hρ c P δ ?_ hm ?_
  · intro x hx y hy
    have h1 : dotChar (φ x).val (ψ y).val = dotChar (rep (c x)).val (ψ y).val :=
      h.eq_left (Bichar.mk_rep h.leftKernel (c x)).symm (ψ y)
    have h2 : ∑ i, (φ x).val i * (ψ y).val i =
        ∑ i, (rep (c x)).val i * (ψ y).val i := ZMod.injective_stdAddChar h1
    rw [hb y hy]
    simp only [P, δ, ha x hx, Pi.add_apply, mul_add, add_mul, sum_add_distrib, h2]
  · rw [← Nat.card_eq_fintype_card]
    exact hk
end
end Bounty.Regular82.Residue
end SourceResidueLow
section SourcePairVertex
namespace Bounty.Regular82.Pairing
open Finset Ent Real
open scoped Classical
noncomputable section
variable {X Y U F G : Type} [Fintype X] [Fintype Y] [Fintype U]
variable [AddCommGroup F] [AddCommGroup G] [Fintype F] [Fintype G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pushC (a : X → ℂ) (φ : X → U) (u : U) := ∑ x, if φ x = u then a x else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_pushC (a : X → ℂ) (φ : X → U) (k : U → ℂ) :
    ∑ u, pushC a φ u * k u = ∑ x, a x * k (φ x) := by
  unfold pushC
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp
omit [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pushC_le {p : X → ℝ} (hp : Prob p) {f : X → ℂ} (hf : ∀ x, 0 < p x → ‖f x‖ ≤ 1)
    (φ : X → U) (u : U) : ‖pushC (weighted p f) φ u‖ ≤ push p φ u := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  by_cases hx : φ x = u
  · simp only [hx, ↓reduceIte, weighted, norm_mul, Complex.norm_of_nonneg (hp.1 _)]
    rcases (hp.1 x).eq_or_lt with he | he
    · rw [← he, zero_mul]
    exact mul_le_of_le_one_right he.le (hf x he)
  · simp [hx]
omit [AddCommGroup F] [AddCommGroup G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bil_pushC (J : F → G → ℂ) (a : X → ℂ) (b : Y → ℂ) (φ : X → F) (ψ : Y → G) :
    bil J (pushC a φ) (pushC b ψ) = bil (fun x y => J (φ x) (ψ y)) a b := by
  rw [bil_eq, bil_eq, sum_pushC]
  unfold fourier
  simp_rw [sum_pushC]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def uniform (S : Finset X) (x : X) : ℝ :=
  if x ∈ S then (S.card : ℝ)⁻¹ else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_uniform {S : Finset X} (hS : S.Nonempty) : Prob (uniform S) := by
  have hp := card_pos.mpr hS
  constructor
  · exact fun x => ite_nonneg (by positivity) le_rfl
  unfold uniform
  rw [← sum_filter]
  simp [hp.ne']
omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_of_uniform_pos {S : Finset X} {x : X} (h : 0 < uniform S x) : x ∈ S := by
  by_contra hn
  simp [uniform, hn] at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_uniform (S : Finset X) (φ : X → ℝ) :
    ∑ x, uniform S x * φ x = (∑ x ∈ S, φ x) / S.card := by
  simp only [uniform, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter,
    div_eq_inv_mul, mul_sum]
omit [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_uniform (S : Finset X) (φ : X → U) (u : U) :
    push (uniform S) φ u = ((S.filter fun x => φ x = u).card : ℝ) / S.card := by
  simpa [push, mul_ite, ← sum_filter] using sum_uniform S (fun x => if φ x = u then 1 else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem avg_uniform (S : Finset X) (T : Finset Y) (J : X → Y → ℂ) (f : X → ℂ) (g : Y → ℂ) :
    avg (uniform S) (uniform T) J f g =
    (∑ x ∈ S, ∑ y ∈ T, f x * J x y * g y) / (S.card : ℂ) / (T.card : ℂ) := by
  unfold avg bil weighted uniform
  simp only [apply_ite (Complex.ofReal), Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_zero, ite_mul, mul_ite, zero_mul, mul_zero,
    ← sum_filter, filter_mem_eq_inter, univ_inter, div_eq_mul_inv, sum_mul]
  rw [← sum_subset (subset_univ S) (by intro x _ hx; simp [hx])]
  refine sum_congr rfl fun x hx => ?_
  simp only [hx, filter_true]
  exact sum_congr rfl fun _ _ => by ring
variable {K : F → G → ℂ} {p : X → ℝ} {q : Y → ℝ} {φ : X → F} {ψ : Y → G}
variable {j : ℕ} {R : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem vertex_le (h : Bichar K) (hs : Separates K) (hp : Prob p) (hq : Prob q)
    (hR : (Fintype.card F : ℝ) = exp R)
    (hep : energy (dyad (push p φ) j) ≤ exp (-3 * R / 4))
    (heq : energy (dyad (push q ψ) j) ≤ exp (-3 * R / 4))
    {f : X → ℂ} {g : Y → ℂ} (hf : ∀ x, 0 < p x → ‖f x‖ ≤ 1) (hg : ∀ y, 0 < q y → ‖g y‖ ≤ 1) :
    ‖avg p q (fun x y => K (φ x) (ψ y)) f g‖ ≤ rate R j := by
  unfold avg
  rw [← bil_pushC]
  exact bil_le h hs (prob_push hp φ) (prob_push hq ψ)
    (pushC_le hp hf φ) (pushC_le hq hg ψ) hR hep heq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem vertex_operator (h : Bichar K) (hs : Separates K) (hp : Prob p) (hq : Prob q)
    (hR : (Fintype.card F : ℝ) = exp R)
    (hep : energy (dyad (push p φ) j) ≤ exp (-3 * R / 4))
    (heq : energy (dyad (push q ψ) j) ≤ exp (-3 * R / 4))
    (f : X → ℂ) (g : Y → ℂ) :
    ‖avg p q (fun x y => K (φ x) (ψ y)) f g‖ ≤ opRate R j * l2 p f * l2 q g := by
  have hR' : 0 ≤ R := by
    rw [← exp_le_exp, exp_zero, ← hR]
    exact_mod_cast Fintype.card_pos (α := F)
  exact avg_operator hp hq (fun x y => (h.norm _ _).le) hR'
    (fun _ _ hf hg => vertex_le h hs hp hq hR hep heq (fun x _ => hf x) (fun y _ => hg y)) f g
variable {S : Finset X} {T : Finset Y}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem avg_uniform_norm (hS : S.Nonempty) (hT : T.Nonempty)
    (J : X → Y → ℂ) (f : X → ℂ) (g : Y → ℂ) :
    ‖∑ x ∈ S, ∑ y ∈ T, f x * J x y * g y‖ =
      ‖avg (uniform S) (uniform T) J f g‖ * S.card * T.card := by
  have hs : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hS).ne'
  have ht : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hT).ne'
  rw [avg_uniform, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_le (h : Bichar K) (hs : Separates K) (hS : S.Nonempty) (hT : T.Nonempty)
    (hR : (Fintype.card F : ℝ) = exp R)
    (hep : energy (dyad (push (uniform S) φ) j) ≤ exp (-3 * R / 4))
    (heq : energy (dyad (push (uniform T) ψ) j) ≤ exp (-3 * R / 4))
    {f : X → ℂ} {g : Y → ℂ} (hf : ∀ x ∈ S, ‖f x‖ ≤ 1) (hg : ∀ y ∈ T, ‖g y‖ ≤ 1) :
    ‖∑ x ∈ S, ∑ y ∈ T, f x * K (φ x) (ψ y) * g y‖ ≤ rate R j * S.card * T.card := by
  have hv := vertex_le h hs (prob_uniform hS) (prob_uniform hT) hR hep heq
    (fun x hx => hf x (mem_of_uniform_pos hx)) (fun y hy => hg y (mem_of_uniform_pos hy))
  rw [avg_uniform_norm hS hT (fun x y => K (φ x) (ψ y))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
end
end Bounty.Regular82.Pairing
end SourcePairVertex
section SourceResidueCoset
namespace Bounty.Regular82.Residue
open Finset Real Ent Pairing
open scoped Classical
noncomputable section
variable {F X : Type} [AddCommGroup F] [Fintype F] [Fintype X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CappedPiece (f : X → F) (l : ℝ) (S : Finset X) : Prop :=
  S.Nonempty ∧ ∃ (H : AddSubgroup F) (a : F) (φ : X → H),
    (∀ x ∈ S, f x = (φ x).val + a) ∧ Cap (push (uniform S) φ) l
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pieceSize (F : Type) [Fintype F] (l : ℝ) (S : Finset X) : ℝ :=
  S.card / 2 * exp (-(l * log (Nat.card F)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cosetSet (f : X → F) (T : Finset X) (H : AddSubgroup F) (a : F) : Finset X :=
  T.filter fun x => f x - a ∈ H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem capped_maximizer (f : X → F) (T : Finset X) (l : ℝ)
    (H : AddSubgroup F) (a : F) (hS : (cosetSet f T H a).Nonempty)
    (hmax : ∀ (V : AddSubgroup F) (b : F),
      (cosetSet f T V b).card * exp (-(l * log (Nat.card V))) ≤
        (cosetSet f T H a).card * exp (-(l * log (Nat.card H)))) :
    CappedPiece f l (cosetSet f T H a) := by
  let S := cosetSet f T H a
  let φ : X → H := fun x => if h : f x - a ∈ H then ⟨f x - a,h⟩ else 0
  have hφ (x : X) (hx : x ∈ S) : (φ x).val = f x - a := by
    have hm : f x - a ∈ H := (mem_filter.mp hx).2
    simp [φ, hm]
  refine ⟨hS,H,a,φ,fun x hx => by rw [hφ x hx, sub_add_cancel], ?_⟩
  intro V z
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective V z
  rw [push_comp, push_uniform]
  let C := S.filter fun x => (QuotientAddGroup.mk' V ∘ φ) x = QuotientAddGroup.mk' V b
  have hsub : C ⊆ cosetSet f T (V.map H.subtype) (b.val + a) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have hm : φ x - b ∈ V := QuotientAddGroup.eq_iff_sub_mem.mp he
    refine mem_filter.mpr ⟨(mem_filter.mp hx).1, φ x - b, hm, ?_⟩
    change (φ x).val - b.val = f x - (b.val + a)
    rw [hφ x hx]
    abel
  have hc : (C.card : ℝ) ≤ (cosetSet f T (V.map H.subtype) (b.val + a)).card :=
    by exact_mod_cast card_le_card hsub
  have hh := hmax (V.map H.subtype) (b.val + a)
  rw [AddSubgroup.card_map_of_injective H.subtype_injective] at hh
  have hu := (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans hh
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  rw [filter_congr_decidable S
    (fun x => (QuotientAddGroup.mk' V ∘ φ) x = QuotientAddGroup.mk' V b) _]
  change (C.card : ℝ) / S.card ≤ _
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_right _ (exp_pos (-(l * log (Nat.card V))))
  apply hu.trans
  rw [mul_comm _ (S.card : ℝ), mul_assoc, ← exp_add]
  apply le_of_eq
  congr 2
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem greedy_piece (f : X → F) (T : Finset X) (hT : T.Nonempty) (l : ℝ) (hl : 0 ≤ l) :
    ∃ S ⊆ T, CappedPiece f l S ∧
      T.card * exp (-(l * log (Nat.card F))) ≤ S.card := by
  have : Finite (AddSubgroup F) :=
    Finite.of_injective (fun H : AddSubgroup F => (H : Set F)) SetLike.coe_injective
  let := Fintype.ofFinite (AddSubgroup F)
  let score : AddSubgroup F × F → ℝ := fun z =>
    (cosetSet f T z.1 z.2).card * exp (-(l * log (Nat.card z.1)))
  obtain ⟨⟨H,a⟩, -, hmax⟩ := univ.exists_max_image score univ_nonempty
  let S := cosetSet f T H a
  have hlb : T.card * exp (-(l * log (Nat.card F))) ≤ (S.card : ℝ) := by
    have htop : score (⊤,0) = T.card * exp (-(l * log (Nat.card F))) := by
      simp [score, cosetSet]
    rw [← htop]
    apply (hmax _ (mem_univ _)).trans
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hl (log_nat_card_nn H))))
  have hs : S.Nonempty := by
    have ht := card_pos.mpr hT
    have : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hlb
    exact card_pos.mp (by exact_mod_cast this)
  exact ⟨S, filter_subset _ _, capped_maximizer f T l H a hs
    (fun V b => hmax (V,b) (mem_univ _)), hlb⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_over_pieces (f : X → F) (S : Finset X) {l c : ℝ} (hl : 0 ≤ l)
    (hc : 0 ≤ c) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hpart : ∀ P ⊆ S, CappedPiece f l P → pieceSize F l S ≤ P.card →
      c * P.card ≤ ∑ x ∈ P, w x) :
    c * (S.card / 2) ≤ ∑ x ∈ S, w x := by
  have main (T : Finset X) : T ⊆ S → c * ((T.card : ℝ) - S.card / 2) ≤ ∑ x ∈ T, w x := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro ht
      by_cases hbig : (T.card : ℝ) ≤ S.card / 2
      · exact (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hbig)).trans
          (sum_nonneg fun x _ => hw x)
      have htn : T.Nonempty := card_pos.mp (by
        have h : 0 < (T.card : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
        exact_mod_cast h)
      obtain ⟨P,hP,hcP,hsize⟩ := greedy_piece f T htn l hl
      have hsmall : T \ P ⊂ T := sdiff_ssubset hP hcP.1
      have hrem := ih _ hsmall (hsmall.subset.trans ht)
      have hp := hpart P (hP.trans ht) hcP
        ((mul_le_mul_of_nonneg_right (le_of_not_ge hbig) (exp_pos _).le).trans hsize)
      rw [card_sdiff_of_subset hP, Nat.cast_sub (card_le_card hP)] at hrem
      rw [← sum_sdiff hP]
      linarith
  simpa only [show (S.card : ℝ) - S.card / 2 = S.card / 2 by ring] using main S Subset.rfl
end
end Bounty.Regular82.Residue
end SourceResidueCoset
section SourcePairPool
namespace Bounty.Regular82.Pairing
open Finset Ent Real
open scoped Classical
noncomputable section
variable {X Y V F G : Type} [Fintype X] [Fintype Y] [Fintype V]
variable [AddCommGroup F] [AddCommGroup G] [Fintype F] [Fintype G]
variable {K : F → G → ℂ} {φ : X → F} {ψ : Y → G} {j : ℕ} {R : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem l2_uniform_card {S : Finset X} (hS : S.Nonempty) (f : X → ℂ) :
    l2 (uniform S) f * S.card = √(S.card : ℝ) * √(∑ x ∈ S, ‖f x‖ ^ 2) := by
  have h : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  unfold l2
  rw [sum_uniform, sqrt_div (by positivity)]
  have he := sq_sqrt h.le
  have hn := (sqrt_pos.mpr h).ne'
  field_simp
  rw [he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_operator {S : Finset X} {T : Finset Y}
    (h : Bichar K) (hs : Separates K) (hS : S.Nonempty) (hT : T.Nonempty)
    (hR : (Fintype.card F : ℝ) = exp R)
    (hep : energy (dyad (push (uniform S) φ) j) ≤ exp (-3 * R / 4))
    (heq : energy (dyad (push (uniform T) ψ) j) ≤ exp (-3 * R / 4))
    (f : X → ℂ) (g : Y → ℂ) :
    ‖∑ x ∈ S, ∑ y ∈ T, f x * K (φ x) (ψ y) * g y‖ ≤
      opRate R j * √(S.card * (T.card : ℝ)) *
        √(∑ x ∈ S, ‖f x‖ ^ 2) * √(∑ y ∈ T, ‖g y‖ ^ 2) := by
  have he := vertex_operator h hs (prob_uniform hS) (prob_uniform hT) hR hep heq f g
  rw [avg_uniform_norm hS hT (fun x y => K (φ x) (ψ y))]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) ?_
  rw [sqrt_mul (Nat.cast_nonneg _)]
  apply le_of_eq
  calc
    _ = opRate R j * (l2 (uniform S) f * S.card) * (l2 (uniform T) g * T.card) := by ring
    _ = _ := by rw [l2_uniform_card hS, l2_uniform_card hT]; ring
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem phase_l2 {S : Finset V} {a : V → ℂ} (ha : ∀ x ∈ S, ‖a x‖ ≤ 1) (f : V → ℝ) :
    √(∑ x ∈ S, ‖(f x : ℂ) * a x‖ ^ 2) ≤ √(∑ x ∈ S, (f x)^2) := by
  refine sqrt_le_sqrt (sum_le_sum fun x hx => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (ha x hx))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pool_norm {S T : Set V} {u : V → F} {v : V → G} {A : V → V → ℝ}
    {a b : V → ℂ} (h : Bichar K) (hs : Separates K)
    (hS : S.Nonempty) (hT : T.Nonempty) (hR : (Fintype.card F : ℝ) = exp R)
    (hep : energy (dyad (push (uniform S.toFinset) u) j) ≤ exp (-3 * R / 4))
    (heq : energy (dyad (push (uniform T.toFinset) v) j) ≤ exp (-3 * R / 4))
    (ha : ∀ x ∈ S, ‖a x‖ ≤ 1) (hb : ∀ y ∈ T, ‖b y‖ ≤ 1)
    (hA : ∀ x ∈ S, ∀ y ∈ T, (A x y : ℂ) = a x * K (u x) (v y) * b y) :
    Pool.NormLE S T A (opRate R j) := by
  intro f g
  have hS' : S.toFinset.Nonempty := by simpa using hS
  have hT' : T.toFinset.Nonempty := by simpa using hT
  have h₀ := uniform_operator h hs hS' hT' hR hep heq
    (fun x => (f x : ℂ) * a x) (fun y => (g y : ℂ) * b y)
  have he : ((∑ x ∈ S.toFinset, ∑ y ∈ T.toFinset, f x * A x y * g y : ℝ) : ℂ) =
      ∑ x ∈ S.toFinset, ∑ y ∈ T.toFinset,
        (f x : ℂ) * a x * K (u x) (v y) * ((g y : ℂ) * b y) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    rw [hA x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy)]
    ring
  rw [← he, Complex.norm_real, Real.norm_eq_abs] at h₀
  have h₁ := phase_l2 (S := S.toFinset) (a := a) (fun x hx => ha x (Set.mem_toFinset.mp hx)) f
  have h₂ := phase_l2 (S := T.toFinset) (a := b) (fun y hy => hb y (Set.mem_toFinset.mp hy)) g
  have h₃ : 0 ≤ opRate R j := by unfold opRate; positivity
  have hSC : S.toFinset.card = S.ncard := (Set.ncard_eq_toFinset_card' S).symm
  have hTC : T.toFinset.card = T.ncard := (Set.ncard_eq_toFinset_card' T).symm
  rw [hSC, hTC] at h₀
  refine h₀.trans (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂
    (sqrt_nonneg _) (by positivity))
end
end Bounty.Regular82.Pairing
end SourcePairPool
section SourcePairCap
namespace Bounty.Regular82.Pairing
open Finset Ent Real
open scoped Classical
noncomputable section
variable {X Y W F G : Type} [Fintype X] [Fintype Y] [Fintype W]
variable [AddCommGroup F] [AddCommGroup G] [Fintype F] [Fintype G]
variable {m j : ℕ} {C l : ℝ} {K : F → G → ℂ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cap_sign_moment (hg : GGMT m C) (hC : 1 ≤ C) (hm : ∀ y : G, m • y = 0)
    {p : G → ℝ} (hp : Prob p) (hc : Cap p l) (hl : 0 < l) (hl' : l ≤ 1)
    {s : F → G → ℝ} (h : Bichar (fun x y => (s x y : ℂ)))
    (hs : Separates (fun x y => (s x y : ℂ))) (he : Nat.card F = Nat.card G) (j : ℕ) :
    log (∑ x, |∑ y, p y * s x y| ^ (2 ^ (j + 1))) ≤
      2 * log (Nat.card G) * exp (-(1/(100 * C)) * l * j) := by
  rw [log_sign_moment h hs hp, he]
  exact cap_decay hg hC hm hp hc hl hl' j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cap_quotient_energy (hg : GGMT m C) (hC : 1 ≤ C) (hm : ∀ x : F, m • x = 0)
    (hl : 0 < l) (hl' : l ≤ 1) (hj : 100 * C * log 8 ≤ l * j)
    {p : X → ℝ} {φ : X → F} (hp : Prob p) (hc : Cap (push p φ) l) (U : AddSubgroup F) :
    energy (dyad (push p (QuotientAddGroup.mk' U ∘ φ)) j) ≤
      exp (-3 * log (Nat.card (F ⧸ U)) / 4) := by
  rw [← push_comp]
  exact cap_energy hg hC (quotient_exp hm U) (prob_push (prob_push hp φ) _)
    (cap_quotient hc U) hl hl' hj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_exp (F : Type) [Fintype F] [Nonempty F] :
    (Fintype.card F : ℝ) = exp (log (Nat.card F)) := by
  rw [Nat.card_eq_fintype_card, exp_log (by positivity)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cap_vertex_le (h : Bichar K) (hg : GGMT m C) (hC : 1 ≤ C)
    (hm : ∀ x : F, m • x = 0) (hm' : ∀ y : G, m • y = 0)
    (hl : 0 < l) (hl' : l ≤ 1) (hj : 100 * C * log 8 ≤ l * j)
    {p : X → ℝ} {q : Y → ℝ} {φ : X → F} {ψ : Y → G}
    (hp : Prob p) (hq : Prob q) (hcφ : Cap (push p φ) l) (hcψ : Cap (push q ψ) l)
    {f : X → ℂ} {g : Y → ℂ} (hf : ∀ x, 0 < p x → ‖f x‖ ≤ 1) (hfg : ∀ y, 0 < q y → ‖g y‖ ≤ 1) :
    ‖avg p q (fun x y => K (φ x) (ψ y)) f g‖ ≤ rate (log (Nat.card (F ⧸ h.leftKernel))) j := by
  have h₁ := cap_quotient_energy hg hC hm hl hl' hj hp hcφ h.leftKernel
  have h₂ := cap_quotient_energy hg hC hm' hl hl' hj hq hcψ h.rightKernel
  rw [← h.descend_card] at h₂
  simpa only [Function.comp_apply, h.descend_mk] using
    vertex_le h.descend_bichar h.descend_separates hp hq (card_exp _) h₁ h₂ hf hfg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cap_uniform_le (h : Bichar K) (hg : GGMT m C) (hC : 1 ≤ C)
    (hm : ∀ x : F, m • x = 0) (hm' : ∀ y : G, m • y = 0)
    (hl : 0 < l) (hl' : l ≤ 1) (hj : 100 * C * log 8 ≤ l * j)
    {S : Finset X} {T : Finset Y} {φ : X → F} {ψ : Y → G}
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hcφ : Cap (push (uniform S) φ) l) (hcψ : Cap (push (uniform T) ψ) l)
    {f : X → ℂ} {g : Y → ℂ} (hf : ∀ x ∈ S, ‖f x‖ ≤ 1) (hfg : ∀ y ∈ T, ‖g y‖ ≤ 1) :
    ‖∑ x ∈ S, ∑ y ∈ T, f x * K (φ x) (ψ y) * g y‖ ≤
      rate (log (Nat.card (F ⧸ h.leftKernel))) j * S.card * T.card := by
  have hv := cap_vertex_le h hg hC hm hm' hl hl' hj (prob_uniform hS) (prob_uniform hT)
    hcφ hcψ (fun x hx => hf x (mem_of_uniform_pos hx)) (fun y hy => hfg y (mem_of_uniform_pos hy))
  rw [avg_uniform_norm hS hT (fun x y => K (φ x) (ψ y))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cap_pool_norm (h : Bichar K) (hg : GGMT m C) (hC : 1 ≤ C)
    (hm : ∀ x : F, m • x = 0) (hm' : ∀ y : G, m • y = 0)
    (hl : 0 < l) (hl' : l ≤ 1) (hj : 100 * C * log 8 ≤ l * j)
    {S T : Set W} {φ : W → F} {ψ : W → G} {A : W → W → ℝ}
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hcφ : Cap (push (uniform S.toFinset) φ) l) (hcψ : Cap (push (uniform T.toFinset) ψ) l)
    {f g : W → ℂ} (hf : ∀ x ∈ S, ‖f x‖ ≤ 1) (hfg : ∀ y ∈ T, ‖g y‖ ≤ 1)
    (hA : ∀ x ∈ S, ∀ y ∈ T, (A x y : ℂ) = f x * K (φ x) (ψ y) * g y) :
    Pool.NormLE S T A (opRate (log (Nat.card (F ⧸ h.leftKernel))) j) := by
  have hS' : S.toFinset.Nonempty := by simpa using hS
  have hT' : T.toFinset.Nonempty := by simpa using hT
  have h₁ := cap_quotient_energy hg hC hm hl hl' hj (prob_uniform hS') hcφ h.leftKernel
  have h₂ := cap_quotient_energy hg hC hm' hl hl' hj (prob_uniform hT') hcψ h.rightKernel
  rw [← h.descend_card] at h₂
  refine pool_norm h.descend_bichar h.descend_separates hS hT (card_exp _) h₁ h₂ hf hfg ?_
  simpa only [Function.comp_apply, h.descend_mk] using hA
end
end Bounty.Regular82.Pairing
end SourcePairCap
section SourcePairAffine
namespace Bounty.Regular82.Pairing
open Finset Ent Real
open scoped Classical
noncomputable section
variable {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]
variable {m d j : ℕ} [NeZero m] {C l : ℝ}
variable {U V : AddSubgroup (Fin d → ZMod m)}
variable {a₀ b₀ : Fin d → ZMod m}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affine_dot_le (hg : GGMT m C) (hC : 1 ≤ C)
    (hl : 0 < l) (hl' : l ≤ 1) (hj : 100 * C * log 8 ≤ l * j)
    {S : Finset X} {T : Finset Y} {φ : X → U} {ψ : Y → V}
    {a : X → Fin d → ZMod m} {b : Y → Fin d → ZMod m}
    (hS : S.Nonempty) (hT : T.Nonempty)
    (ha : ∀ x ∈ S, a x = (φ x).val + a₀) (hb : ∀ y ∈ T, b y = (ψ y).val + b₀)
    (hcφ : Cap (push (uniform S) φ) l) (hcψ : Cap (push (uniform T) ψ) l) :
    ‖∑ x ∈ S, ∑ y ∈ T, dotChar (a x) (b y)‖ ≤
      rate (log (Nat.card (U ⧸ ((dotChar_bichar m d).restrict U V).leftKernel))) j *
        S.card * T.card := by
  let h := dotChar_bichar m d
  let f := fun x => dotChar a₀ b₀ * dotChar (φ x).val b₀
  let g := fun y => dotChar a₀ (ψ y).val
  have hf (x) (_ : x ∈ S) : ‖f x‖ ≤ 1 := by dsimp [f]; rw [norm_mul, h.norm, h.norm, mul_one]
  have hfg (y) (_ : y ∈ T) : ‖g y‖ ≤ 1 := (h.norm _ _).le
  have he := cap_uniform_le (h.restrict U V) hg hC (ZModModule.char_nsmul_eq_zero m)
    (ZModModule.char_nsmul_eq_zero m) hl hl' hj hS hT hcφ hcψ hf hfg
  refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) ?_)) he
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [ha x hx, hb y hy, add_comm _ a₀, add_comm _ b₀]
  exact h.translate a₀ (φ x).val b₀ (ψ y).val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affine_dot_norm (hg : GGMT m C) (hC : 1 ≤ C)
    (hl : 0 < l) (hl' : l ≤ 1) (hj : 100 * C * log 8 ≤ l * j)
    {S T : Set W} {φ : W → U} {ψ : W → V} {a b : W → Fin d → ZMod m}
    {A : W → W → ℝ} {u v : W → ℂ}
    (hS : S.Nonempty) (hT : T.Nonempty)
    (ha : ∀ x ∈ S, a x = (φ x).val + a₀) (hb : ∀ y ∈ T, b y = (ψ y).val + b₀)
    (hcφ : Cap (push (uniform S.toFinset) φ) l) (hcψ : Cap (push (uniform T.toFinset) ψ) l)
    (hu : ∀ x ∈ S, ‖u x‖ ≤ 1) (hv : ∀ y ∈ T, ‖v y‖ ≤ 1)
    (hA : ∀ x ∈ S, ∀ y ∈ T, (A x y : ℂ) = u x * dotChar (a x) (b y) * v y) :
    Pool.NormLE S T A
      (opRate (log (Nat.card (U ⧸ ((dotChar_bichar m d).restrict U V).leftKernel))) j) := by
  let h := dotChar_bichar m d
  let f := fun x => u x * (dotChar a₀ b₀ * dotChar (φ x).val b₀)
  let g := fun y => dotChar a₀ (ψ y).val * v y
  have hf (x) (hx : x ∈ S) : ‖f x‖ ≤ 1 := by
    dsimp [f]
    rw [norm_mul, norm_mul, h.norm, h.norm, mul_one, mul_one]
    exact hu x hx
  have hfg (y) (hy : y ∈ T) : ‖g y‖ ≤ 1 := by
    dsimp [g]
    rw [norm_mul, h.norm, one_mul]
    exact hv y hy
  refine cap_pool_norm (h.restrict U V) hg hC (ZModModule.char_nsmul_eq_zero m)
    (ZModModule.char_nsmul_eq_zero m) hl hl' hj hS hT hcφ hcψ hf hfg ?_
  intro x hx y hy
  rw [hA x hx y hy, ha x hx, hb y hy, add_comm _ a₀, add_comm _ b₀, h.translate]
  dsimp [f, g]
  ring
end
end Bounty.Regular82.Pairing
end SourcePairAffine
section SourceSmallRow
namespace Bounty.Regular82.Pool
open Real Filter
open scoped Classical
noncomputable section
variable {σ α D l M : ℝ} {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piece_rich_scale (hσ : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - σ) ≤ (n : ℝ) ^ (1 - σ/4) / 2 := by
  filter_upwards [power_cost hσ (show (0:ℝ) < 2 by norm_num),eventually_gt_atTop (1:ℕ)]
    with n hc hn
  have h : 2 * power n σ ≤ power n (σ/4) :=
    hc.trans (power_anti hn (by linarith))
  rw [← power_mul_card hn, ← power_mul_card hn]
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piece_low_scale {k : ℕ} (hk : 0 < k) (hσ : σ < 1/4) (hn : 1 < n)
    (h : log k < log n / 4) :
    (k : ℝ) * (n : ℝ) ^ (1/8 : ℝ) ≤ (n : ℝ) ^ (1 - σ) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn'' := zero_lt_one.trans hn'
  have hl := Real.log_pos hn'
  rw [Real.rpow_def_of_pos hn'', Real.rpow_def_of_pos hn'']
  nth_rw 1 [← Real.exp_log (Nat.cast_pos.mpr hk : (0:ℝ) < k)]
  rw [← exp_add, Real.exp_le_exp]
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_binary_card (d : ℕ) :
    log (Nat.card (Fin d → ZMod 2)) = (d : ℝ) * log 2 := by
  simp [Nat.card_eq_fintype_card, ZMod.card, Real.log_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_piece_cap (hα : 0 < α) (hD : 0 < D) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ l * (D * log 2) ≤ α/4 := by
  have h := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  exact ⟨min 1 (α/4 / (D * log 2)), by positivity, min_le_left _ _,
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piece_size_scale (hn : 1 < n)
    (hc : l * (D * log 2) ≤ α/4)
    (hcost : 16 * power n (α/2) ≤ power n (α/4))
    {s w : ℝ} (hw : 0 ≤ w) (hs : power n (α/2) * w ≤ s) :
    2 * (power n α * w) ≤ (1/8) * s * exp (-(l * (D * log n * log 2))) := by
  have hn' : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast hn.le)
  have h : power n (α/4) ≤ exp (-(l * (D * log n * log 2))) := by
    rw [power, Real.exp_le_exp, neg_mul, neg_le_neg_iff]
    calc
      _ = l * (D * log 2) * log n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hn'
  have hpow := power_pos n (α/2)
  calc
    _ = 1/8 * (power n (α/2) * w) * (16 * power n (α/2)) := by
      nth_rw 1 [show α = α/2 + α/2 by ring]
      rw [power_add]
      ring
    _ ≤ _ := by
      have h' := hcost.trans h
      have hs' : 0 ≤ s := (mul_nonneg hpow.le hw).trans hs
      gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piece_size_wide (hn : 1 < n) (hα : α < σ/8) (hσ : 0 < σ)
    {w : ℝ} (hw : wide n σ ≤ w) :
    (n : ℝ) ^ (1 - σ/4) ≤ 2 * (power n α * w) := by
  have h₁ := mul_le_mul_of_nonneg_left hw (power_pos n α).le
  unfold wide at h₁
  rw [power_mul hn] at h₁
  have h₂ : (n : ℝ) ^ (1 - σ/4) ≤ (n : ℝ) ^ (1 - (α+σ/16)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.le) (by linarith)
  linarith [Real.rpow_nonneg (Nat.cast_nonneg n) (1 - σ/4)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_piece_rate (j : ℕ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ n : ℕ in atTop, Pairing.opRate (log n / 4) j ≤ power n ξ := by
  let r : ℝ := 1 / (64 * (2:ℝ) ^ (2 * j))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r/2,by positivity,?_⟩
  filter_upwards [power_cost hr (show (0:ℝ) < 3 by norm_num)] with n hn
  refine le_trans (le_of_eq ?_) hn
  unfold Pairing.opRate power r
  congr 2
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem err_vanishes (hM : 0 < M) : Tendsto (fun n : ℕ => err n M) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_rpow_atTop hM).comp loglog_lim))
end
end Bounty.Regular82.Pool
namespace Bounty.Regular82.Pool
open Real Filter
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piece_dichotomy {ρ σ C : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hσ' : σ < 1/4)
    (hg : Ent.GGMT 2 C) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] {G : SimpleGraph V} {R S T : Set V}
    {A : V → V → ZMod 2} {d j : ℕ} {f g : V → Fin d → ZMod 2} {l : ℝ},
    R.ncard = n → Rich.IsRich G R ρ σ → S ⊆ R → T ⊆ R →
    (n : ℝ) ^ (1 - σ/4) ≤ S.ncard → (n : ℝ) ^ (1 - σ/4) ≤ T.ncard →
    0 < l → l ≤ 1 → 100 * C * log 8 ≤ l * j →
    (∀ x ∈ S, ∀ y ∈ T, A x y = ∑ i, f x i * g y i) →
    Residue.CappedPiece f l S.toFinset → Residue.CappedPiece g l T.toFinset →
    ρ/4 * S.ncard * T.ncard ≤ ∑ x ∈ S.toFinset, ∑ y ∈ T.toFinset, error G A x y ∨
    NormLE S T (sign A) (Pairing.opRate (log n / 4) j) := by
  filter_upwards [piece_rich_scale hσ,eventually_gt_atTop (1:ℕ)] with n hscale hn
  intro V _ G R S T A d j f g l hnR hr hS hT hs ht hl hl' hj hA hX hY
  obtain ⟨hs',U,u,φ,hφ,cφ⟩ := hX
  obtain ⟨ht',W,w,ψ,hψ,cψ⟩ := hY
  let K := U ⧸ ((Pairing.dotChar_bichar 2 d).restrict U W).leftKernel
  by_cases hk : log (Nat.card K) < log n / 4
  · left
    have hrich := Residue.rich_graph (m := 2) hr (by norm_num)
      (S := S.toFinset) (T := T.toFinset) (by simpa using hS) (by simpa using hT)
    rw [hnR] at hrich
    have h₁ : (n : ℝ) ^ (1 - σ) ≤ (T.toFinset.card : ℝ) / (2:ℕ) := by
      rw [← Set.ncard_eq_toFinset_card']
      push_cast
      linarith
    have h₂ : (Nat.card K : ℝ) * (n : ℝ) ^ (1/8 : ℝ) ≤ S.toFinset.card / 2 := by
      rw [← Set.ncard_eq_toFinset_card']
      exact (piece_low_scale Nat.card_pos hσ' hn hk).trans (hscale.trans (by linarith))
    have hlow := Residue.low_order hrich hρ.le hφ hψ h₁ h₂
    rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card'] at hlow
    norm_num only [Nat.cast_ofNat, show (2:ℝ) * 2 = 4 by norm_num] at hlow
    refine hlow.trans_eq (Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_)
    rw [← hA x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy)] <;> rfl
  · right
    have hsign : ∀ x ∈ S, ∀ y ∈ T, (sign A x y : ℂ) =
        (1:ℂ) * Pairing.dotChar (f x) (g y) * 1 := by
      intro x hx y hy
      rw [one_mul, mul_one, Pairing.dotChar, ← hA x hx y hy, Pairing.std_sign, sign]
      split <;> simp
    have hnorm := Pairing.affine_dot_norm (S := S) (T := T) (u := fun _ => 1) (v := fun _ => 1)
      (A := sign A) (a := f) (b := g) (a₀ := u) (b₀ := w) hg hC hl hl' hj
      (by simpa using hs') (by simpa using ht')
      (fun x hx => hφ x (Set.mem_toFinset.mpr hx)) (fun y hy => hψ y (Set.mem_toFinset.mpr hy))
      cφ cψ (by simp) (by simp) hsign
    apply hnorm.mono
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (le_of_not_gt hk)) (by positivity))) (by norm_num)
end
end Bounty.Regular82.Pool
end SourceSmallRow
section SourceAffineDivision
namespace Bounty.Regular82.Pool
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem greedy_division (S : Finset V) (c : ℝ) (Q : Set V → Prop)
    (hstep : ∀ T ⊆ S, c < T.card → ∃ P ⊆ T, P.Nonempty ∧ Q P) :
    ∃ (m : ℕ) (X : Fin (m+1) → Set V), Division (S : Set V) X ∧
      ((X 0).ncard : ℝ) ≤ c ∧ ∀ i, i ≠ 0 → Q (X i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : (S.card : ℝ) ≤ c
    · refine ⟨0, fun _ => S, ⟨fun _ => Set.Subset.refl _, fun f => ?_⟩,
        by simpa using h, fun i hi => (hi (by omega)).elim⟩
      simp
    obtain ⟨P, hP, hne, hQ⟩ := hstep S (Subset.refl _) (lt_of_not_ge h)
    obtain ⟨m, X, hX, hx, hq⟩ := ih _ (sdiff_ssubset hP hne)
      (fun T ht => hstep T (ht.trans sdiff_subset))
    let Y : Fin (m+2) → Set V := Fin.snoc X (P : Set V)
    have he (i : Fin (m+1)) : Y i.castSucc = X i := Fin.snoc_castSucc _ _ _
    have hl : Y (Fin.last (m+1)) = P := Fin.snoc_last _ _
    have hz : Y 0 = X 0 := he 0
    refine ⟨m+1, Y, ⟨?_, ?_⟩, by rwa [hz], ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hl]
        exact hP
      rw [he]
      exact fun z hz' => (mem_sdiff.mp (hX.sub j hz')).1
    · intro f
      rw [Fin.sum_univ_castSucc]
      simp only [he, hl, hX.sum, Finset.toFinset_coe]
      exact sum_sdiff hP
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro _
        rwa [hl]
      intro hj
      rw [he]
      exact hq j (fun hj' => hj (by rw [hj']; rfl))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affine_division {F : Type} [AddCommGroup F] [Fintype F]
    (f : V → F) (S : Set V) {p l : ℝ} (hp : 0 < p) (hl : 0 ≤ l) :
    ∃ (m : ℕ) (X : Fin (m+1) → Set V), Division S X ∧ ((X 0).ncard : ℝ) ≤ p * S.ncard ∧
      ∀ i, i ≠ 0 → Residue.CappedPiece f l (X i).toFinset ∧
        p * S.ncard * exp (-(l * log (Nat.card F))) ≤ (X i).ncard := by
  let Q (U : Set V) := Residue.CappedPiece f l U.toFinset ∧
    p * S.ncard * exp (-(l * log (Nat.card F))) ≤ U.ncard
  have hstep (T : Finset V) (_ : T ⊆ S.toFinset) (ht : p * S.ncard < T.card) :
      ∃ P ⊆ T, P.Nonempty ∧ Q (P : Set V) := by
    have hn : T.Nonempty := Finset.card_pos.mp (by
      exact_mod_cast (show 0 < (T.card : ℝ) from lt_of_le_of_lt (by positivity) ht))
    obtain ⟨P, hP, hc, hsize⟩ := Residue.greedy_piece f T hn l hl
    refine ⟨P, hP, hc.1, ?_⟩
    simp only [Q, Finset.toFinset_coe, Set.ncard_coe_finset]
    exact ⟨hc, (mul_le_mul_of_nonneg_right ht.le (exp_pos _).le).trans hsize⟩
  simpa only [Set.coe_toFinset] using greedy_division S.toFinset (p * S.ncard) Q hstep
end
end Bounty.Regular82.Pool
end SourceAffineDivision
section SourceSmallRowTiles
namespace Bounty.Regular82.Pool
open Real Filter
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affine_tiles {ρ σ C : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hσ' : σ < 1/4)
    (hg : Ent.GGMT 2 C) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] {G : SimpleGraph V} {R S T : Set V}
    {A : V → V → ZMod 2} {j : ℕ} {l p s r δ κ : ℝ},
    R.ncard = n → Rich.IsRich G R ρ σ → S ⊆ R → T ⊆ R →
    RankLE S T A r → MeanLE G S T A δ → 0 < l → l ≤ 1 → 100*C*log 8 ≤ l*j →
    0 < p → 2*p + (4/ρ)*δ ≤ κ → (n:ℝ)^(1-σ/4) ≤ s →
    s ≤ p * S.ncard * exp (-(l * (r * log 2))) →
    s ≤ p * T.ncard * exp (-(l * (r * log 2))) →
    Tiles S T (sign A) s (Pairing.opRate (log n / 4) j) κ := by
  filter_upwards [piece_dichotomy hρ hσ hσ' hg hC] with n hpiece
  intro V _ G R S T A j l p s r δ κ hn hr hS hT hA he hl hl' hj hp hbudget hs hx hy
  obtain ⟨d,hd,f,g,hfg⟩ := hA
  obtain ⟨m,X,hX,hX₀,hX'⟩ := affine_division f S hp hl.le
  obtain ⟨k,Y,hY,hY₀,hY'⟩ := affine_division g T hp hl.le
  have hcost : exp (-(l * (r * log 2))) ≤ exp (-(l * log (Nat.card (Fin d → ZMod 2)))) := by
    rw [log_binary_card, Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd
      (Real.log_nonneg (by norm_num))) hl.le
  have h₁ (i : Fin (m+1)) (hi : i ≠ 0) : s ≤ ((X i).ncard : ℝ) :=
    hx.trans ((mul_le_mul_of_nonneg_left hcost (by positivity)).trans (hX' i hi).2)
  have h₂ (i : Fin (k+1)) (hi : i ≠ 0) : s ≤ ((Y i).ncard : ℝ) :=
    hy.trans ((mul_le_mul_of_nonneg_left hcost (by positivity)).trans (hY' i hi).2)
  apply Tiles.of_parts hX hY hX₀ hY₀ h₁ h₂ he hρ hbudget
  intro i hi t ht
  exact hpiece hn hr ((hX.sub i).trans hS) ((hY.sub t).trans hT)
    (hs.trans (h₁ i hi)) (hs.trans (h₂ t ht)) hl hl' hj
    (fun x h y h' => hfg x (hX.sub i h) y (hY.sub t h')) (hX' i hi).1 (hY' t ht).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem extraction_of_ggmt {C : ℝ} (hg : Ent.GGMT 2 C) (hC : 1 ≤ C) : Extraction := by
  intro ρ σ M α D hρ _ hσ hσ' hM hα hα' hD
  obtain ⟨l,hl,hl',hc⟩ := choose_piece_cap hα hD
  let j := ⌈100 * C * log 8 / l⌉₊
  have hj : 100 * C * log 8 ≤ l * j := by
    rw [mul_comm l, ← div_le_iff₀ hl]
    exact Nat.le_ceil _
  obtain ⟨ξ,hξ,hrate⟩ := fixed_piece_rate j
  refine ⟨ξ,hξ,?_⟩
  filter_upwards [affine_tiles hρ hσ hσ' hg hC, hrate, eventually_gt_atTop (1:ℕ),
    (err_vanishes hM).eventually (gt_mem_nhds hρ),
    power_cost (show 0 < α/2 by positivity) (show (0:ℝ) < 16 by norm_num)]
    with n htile hrate' hn herr hcost
  intro V _ G R W S T A hnR hr hW hw hS hT _ hs ht hA he
  change err n M < ρ at herr
  have hn' : 0 < n := by omega
  have hw' : 0 < (W.ncard : ℝ) := lt_of_lt_of_le (by unfold wide; positivity) hw
  have hside := mul_pos (power_pos n (α/2)) hw'
  have hbudget : 2 * (1/8) + 4/ρ * (err n M / 64) ≤ 1/2 := by
    field_simp
    linarith
  have hcost' : 16 * power n (α/2) ≤ power n (α/4) := by
    rw [show α/4 = α/2/2 by ring]
    exact hcost
  have htiles := htile hnR hr (hS.trans hW) (hT.trans hW) hA he hl hl' hj
    (by norm_num : (0:ℝ) < 1/8) hbudget (piece_size_wide hn hα' hσ hw)
    (piece_size_scale hn hc hcost' hw'.le hs) (piece_size_scale hn hc hcost' hw'.le ht)
  have he' : MeanLE G S T A (err n M / 16 / 4) := by
    rw [show err n M / 16 / 4 = err n M / 64 by ring]
    exact he
  obtain ⟨X,Y,hX,hY,hx,hy,hN,hE⟩ := htiles.select he'
    (div_pos (err_pos n M) (by norm_num)) (hside.trans_le hs) (hside.trans_le ht)
  exact ⟨X,Y,hX,hY,hx,hy,hN.mono hrate',hE⟩
end
end Bounty.Regular82.Pool
end SourceSmallRowTiles
section SourceAffineBudget
namespace Bounty.Regular82.Pool
open Real Filter
open scoped Classical
noncomputable section
variable {ρ σ M D C x c K L : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dynamic_depth (hx : 1 ≤ log x) (hx' : 0 < x)
    (hK : 0 ≤ K) (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ (l : ℝ) (j : ℕ), 0 < l ∧ l ≤ 1 ∧ c * K ≤ l*j ∧
      l * (1 + log x) = c ∧
      (2 : ℝ) ^ (2 * j) ≤ x ^ (2 * (2 * K + 1) * log 2) := by
  have ht : 0 < 1 + log x := by linarith
  let l := c / (1 + log x)
  let j := ⌈K * (1 + log x)⌉₊
  have hl : 0 < l := div_pos hc ht
  have hle : l * (1 + log x) = c := div_mul_cancel₀ _ ht.ne'
  refine ⟨l, j, hl, (div_le_iff₀ ht).mpr (by linarith), ?_, hle, ?_⟩
  · calc
      _ = l * (K * (1 + log x)) := by rw [← hle]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hl.le
  have hj : (j : ℝ) ≤ (2 * K + 1) * log x := by
    have hs : (j : ℝ) < K * (1 + log x) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hK ht.le)
    nlinarith
  have h₂ := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  rw [Real.rpow_def_of_pos hx']
  nth_rw 1 [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hj h₂.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dynamic_size {n : ℕ} (hn : 1 < n) (hσ : 0 < σ)
    (hc : c * (D * log 2) ≤ σ/16)
    (hsize : 64 / σ ≤ exp (log (log n)) / log (log n) ^ M)
    (hx : 0 < log (log n))
    {l : ℝ} (hl : l * (1 + log (log (log n))) = c) :
    (n:ℝ)^(1-σ/4) ≤ exp (-4 * log (log n) ^ M) * wide n σ *
      exp (-(l * (D * (1 + log (log (log n))) * log n * log 2))) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hn'' := zero_lt_one.trans hn'
  have hL := Real.log_pos hn'
  rw [Real.exp_log hL, div_le_div_iff₀ hσ (by positivity)] at hsize
  have he : l * (D * (1 + log (log (log n))) * log n * log 2) =
      c * (D * log 2) * log n := by rw [← hl]; ring
  rw [he, wide, Real.rpow_def_of_pos hn'', Real.rpow_def_of_pos hn'',
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hc hL.le, mul_pos hσ hL]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dynamic_mass (hρ : 0 < ρ) (h : exp (-x) ≤ ρ/2) (h' : exp (-x) ≤ 1/16) :
    2 * exp (-4 * x) + (4/ρ) * (exp (-x) ^ 3 / 64) ≤ (exp (-x) / 4)^2 := by
  have he : exp (-4 * x) = exp (-x) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hm : exp (-x)^2 ≤ 1/256 := by
    convert pow_le_pow_left₀ (exp_pos _).le h' 2 using 1
    norm_num
  have h₁ : 2 * exp (-x)^4 ≤ exp (-x)^2 / 32 := by
    linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (exp (-x))), sq_nonneg (exp (-x))]
  have h₂ : (4/ρ) * (exp (-x)^3 / 64) ≤ exp (-x)^2 / 32 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hρ]
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (exp (-x)))]
  rw [he]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dynamic_rate {j : ℕ} {b : ℝ} (hx : 0 < x)
    (hlog : log 12 ≤ x ^ M) (hL : exp x = L)
    (hsize : 128 ≤ exp x / x ^ (b + M))
    (hj : (2 : ℝ) ^ (2 * j) ≤ x ^ b) :
    Pairing.opRate (L / 4) j ≤ exp (-(x ^ M)) / 4 := by
  rw [hL, Real.rpow_add hx, le_div_iff₀ (by positivity)] at hsize
  have h₂ : log 12 + x ^ M ≤ 2 * x ^ M := by linarith
  have h₃ : log 12 + x ^ M ≤ (L / 4) / (16 * (2:ℝ)^(2*j)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul h₂ hj (by positivity) (by positivity)]
  rw [Pairing.opRate, le_div_iff₀ (by norm_num), mul_right_comm,
    show (3:ℝ)*4 = exp (log 12) by rw [Real.exp_log (by norm_num)]; norm_num,
    ← Real.exp_add, Real.exp_le_exp, neg_div]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reassembly_budget (hρ : 0 < ρ) (hσ : 0 < σ) (hM : 0 < M)
    (hD : 0 < D) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∃ (p l : ℝ) (j : ℕ), 0 < p ∧ 0 < l ∧ l ≤ 1 ∧
      100*C*log 8 ≤ l*j ∧
      (n:ℝ)^(1-σ/4) ≤ p * wide n σ * exp (-(l * (D * (1 + log (log (log n))) *
        log n * log 2))) ∧
      2*p + (4/ρ) * (err n M ^ 3 / 64) ≤ (err n M / 4)^2 ∧
      Pairing.opRate (log n / 4) j ≤ err n M / 4 := by
  have h₂ := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have h₈ := Real.log_pos (show (1:ℝ) < 8 by norm_num)
  let c := min 1 (σ/16 / (D * log 2))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := min_le_left _ _
  have hcost : c * (D * log 2) ≤ σ/16 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let K := 100 * C * log 8 / c
  have hK : 0 ≤ K := by
    have hC' : 0 < C := by linarith
    unfold K
    positivity
  let b := 2 * (2 * K + 1) * log 2
  have hlim := (tendsto_rpow_atTop hM).comp loglog_lim
  have he : Tendsto (fun n : ℕ => exp (-(log (log n)^M))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlim)
  filter_upwards [eventually_gt_atTop (1:ℕ), loglog_lim.eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.comp loglog_lim).eventually (eventually_ge_atTop 1),
    hlim.eventually (eventually_ge_atTop (log 12)),
    ((tendsto_exp_div_rpow_atTop M).comp loglog_lim).eventually (eventually_ge_atTop (64/σ)),
    ((tendsto_exp_div_rpow_atTop (b+M)).comp loglog_lim).eventually (eventually_ge_atTop 128),
    he.eventually (Iic_mem_nhds (show 0 < ρ/2 by positivity)),
    he.eventually (Iic_mem_nhds (show (0:ℝ) < 1/16 by norm_num))]
    with n hn hx ht hlog hsize hrate hδ hδ'
  obtain ⟨l,j,hl,hl',hj,hlc,hpow⟩ := dynamic_depth ht hx hK hc hc'
  refine ⟨exp (-4 * log (log n)^M), l, j, exp_pos _, hl, hl', ?_,
    dynamic_size hn hσ hcost hsize hx hlc, dynamic_mass hρ hδ hδ', ?_⟩
  · simpa only [K, mul_div_cancel₀ _ hc.ne'] using hj
  exact dynamic_rate (b := b) hx hlog
    (Real.exp_log (Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn))) hrate hpow
end
end Bounty.Regular82.Pool
end SourceAffineBudget
section SourcePoolResult
namespace Bounty.Regular82.Pool
open Real Filter
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reassembly_of_ggmt {C : ℝ} (hg : Ent.GGMT 2 C) (hC : 1 ≤ C) :
    Reassembly := by
  intro ρ σ M D hρ _ hσ hσ' hM hD
  filter_upwards [affine_tiles hρ hσ hσ' hg hC,
    reassembly_budget hρ hσ hM hD hC] with n ht hb
  intro V _ G R S T A hn hr hS hT _ hs ht' hrk he
  obtain ⟨p,l,j,hp,hl,hl',hj,hsize,hκ,hcost⟩ := hb
  have htiles := ht hn hr hS hT hrk he hl hl' hj hp hκ le_rfl
    (hsize.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hp.le) (exp_pos _).le))
    (hsize.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' hp.le) (exp_pos _).le))
  have hε := err_pos n M
  apply (htiles.norm (by unfold Pairing.opRate; positivity) (sq_nonneg _)).mono
  rw [Real.sqrt_sq (by positivity)]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pool_of_ggmt {C : ℝ} (hg : Ent.GGMT 2 C) (hC : 1 ≤ C) (split : SplitLemma) :
    PoolLemma :=
  pool_lemma split (extraction_of_ggmt hg hC) (reassembly_of_ggmt hg hC)
end
end Bounty.Regular82.Pool
end SourcePoolResult
section SourceSelectTests
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Law
variable {I J X Y T M : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype T]
  [Fintype M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_exists_le (μ : Law X) (E : I → X → Prop) {b : ℝ}
    (h : ∀ i, μ.prob (E i) ≤ b) :
    μ.prob (fun x => ∃ i, E i x) ≤ Fintype.card I * b := by
  apply (μ.prob_exists E).trans
  simpa using sum_le_sum (s := univ) (fun i _ => h i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem history_bound [Nonempty X] (active : I → Prop) (fails : I → X → Prop)
    {r : ℝ} (hr : 0 ≤ r)
    (small : ∀ i, active i → ((univ.filter (fails i)).card : ℝ) ≤ r) :
    (uniform X).prob (fun x => ∃ i, active i ∧ fails i x) ≤
      Fintype.card I * (r / Fintype.card X) := by
  apply prob_exists_le
  intro i
  rw [prob_uniform]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases h : active i
  · simpa [h] using small i h
  · simpa [h] using hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def paired (μ : Law X) (ν : Law Y) : Law (X × Y) where
  wt z := μ.wt z.1 * ν.wt z.2
  nonneg z := mul_nonneg (μ.nonneg z.1) (ν.nonneg z.2)
  total := by rw [Fintype.sum_prod_type]; simp [← mul_sum, total]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_paired (μ : Law X) (ν : Law Y) (E : X × Y → Prop) :
    (μ.paired ν).prob E = μ.mean (fun x => ν.prob (fun y => E (x,y))) := by
  simp only [prob,mean,paired,Fintype.sum_prod_type,mul_sum,mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stopped_test_bound (μ : Law X) (ν : Law Y) (base : X → Law T) (refLaw : Law T)
    (emit : X → Y → Option T) (bad : T → Prop) {C D : ℝ} (hC : 0 ≤ C)
    (terminal : ∀ x t, ν.prob (fun y => emit x y = some t) ≤ C * (base x).wt t)
    (density : ∀ t, (μ.bind base).wt t ≤ D * refLaw.wt t) :
    (μ.paired ν).prob (fun z => ∃ t, bad t ∧ emit z.1 z.2 = some t)
      ≤ C * D * refLaw.prob bad := by
  let E (t : T) (z : X × Y) := bad t ∧ emit z.1 z.2 = some t
  apply ((μ.paired ν).prob_exists E).trans
  rw [prob, mean, mul_sum]
  apply sum_le_sum
  intro t _
  rw [prob_paired]
  by_cases h : bad t
  · simp only [E, h, true_and, ↓reduceIte, mul_one]
    apply (μ.mean_mono (fun x => terminal x t)).trans
    rw [mul_mean, mul_assoc]
    exact mul_le_mul_of_nonneg_left (density t) hC
  · simp [E,h,prob,mean]
section Adaptive
variable {A : I → Type} [∀ i, Fintype (A i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fresh_coordinate_bound (p : ∀ i, Law (A i)) (i : I)
    (E : (∀ i, A i) → Prop) {b : ℝ}
    (h : ∀ x, (p i).prob (fun a => E (Function.update x i a)) ≤ b) :
    (product p).prob E ≤ b := by
  rw [prob, resample_one p i]
  exact mean_le _ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adaptive_tests (p : ∀ i, Law (A i)) (coord : J → I)
    (E : J → (∀ i, A i) → Prop) {b : ℝ}
    (h : ∀ j x, (p (coord j)).prob
      (fun a => E j (Function.update x (coord j) a)) ≤ b) :
    (product p).prob (fun x => ∃ j, E j x) ≤ Fintype.card J * b :=
  prob_exists_le _ _ (fun j => fresh_coordinate_bound p (coord j) (E j) (h j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem message_bound (μ : Law X) (msg : X → M) (E : M → J → X → Prop) {b : ℝ}
    (h : ∀ m j, μ.prob (E m j) ≤ b) :
    μ.prob (fun x => ∃ j, E (msg x) j x) ≤
      Fintype.card M * (Fintype.card J * b) := by
  apply (μ.prob_mono (F := fun x => ∃ m j, E m j x) (fun x hx => ⟨msg x,hx⟩)).trans
  exact prob_exists_le _ _ fun m => prob_exists_le _ _ (h m)
end Adaptive
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bulk_failure_bound {H : Type} [Fintype H]
    {A : H → Type} [∀ i, Fintype (A i)]
    (spec : I → Law X) (seed : I → Law Y) (refLaw : ∀ i, Law (A i))
    (base : I → X → Law (∀ i, A i))
    (source : J → I) (msg : (I → X × Y) → M)
    (fail : M → J → (I → X × Y) → Prop)
    (emit : M → J → (I → X × Y) → X → Y → Option (∀ i, A i))
    (test : M → J → (I → X × Y) → H → (∀ i, A i) → Prop)
    {b C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (covers : ∀ m j ω x y, fail m j (Function.update ω (source j) (x,y)) →
      ∃ t, (∃ i, test m j ω i t) ∧ emit m j ω x y = some t)
    (marks : ∀ m j ω i t, (refLaw i).prob
      (fun a => test m j ω i (Function.update t i a)) ≤ b)
    (terminal : ∀ m j ω x t, (seed (source j)).prob
      (fun y => emit m j ω x y = some t) ≤ C * (base (source j) x).wt t)
    (density : ∀ i t, ((spec i).bind (base i)).wt t ≤ D * (product refLaw).wt t) :
    (product fun i => (spec i).paired (seed i)).prob (fun ω => ∃ j, fail (msg ω) j ω) ≤
      Fintype.card M * (Fintype.card J * (C * D * (Fintype.card H * b))) := by
  apply message_bound
  intro m j
  apply fresh_coordinate_bound _ (source j)
  intro ω
  let E : (∀ i, A i) → Prop := fun t => ∃ i, test m j ω i t
  have hm : (product refLaw).prob E ≤ Fintype.card H * b :=
    adaptive_tests refLaw id (test m j ω) (marks m j ω)
  have h := stopped_test_bound (spec (source j)) (seed (source j))
    (base (source j)) (product refLaw) (emit m j ω) E hC (terminal m j ω)
    (density (source j))
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left hm (mul_nonneg hC hD)))
  exact prob_mono _ (fun z => covers m j ω z.1 z.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem surviving_schedule (μ : Law X) (schedule ownerFail bulkFail : X → Prop)
    {s a b : ℝ} (hs : s ≤ μ.prob schedule) (ha : μ.prob ownerFail ≤ a)
    (hb : μ.prob bulkFail ≤ b) (margin : a + b < s) :
    ∃ x, 0 < μ.wt x ∧ schedule x ∧ ¬ownerFail x ∧ ¬bulkFail x := by
  let F := fun x => ownerFail x ∨ bulkFail x
  have hf : μ.prob (fun x => schedule x ∧ F x) ≤ a + b :=
    (μ.prob_mono (fun _ h => h.2)).trans
      ((μ.prob_or ownerFail bulkFail).trans (add_le_add ha hb))
  have hpos : 0 < μ.prob (fun x => schedule x ∧ ¬F x) := by
    rw [prob_inter_not]
    linarith
  obtain ⟨x,hx,h₁,h₂⟩ := μ.prob_pos hpos
  exact ⟨x,hx,h₁,fun h => h₂ (.inl h),fun h => h₂ (.inr h)⟩
end Law
end
end Selection
end Bounty.Regular82
end SourceSelectTests
