import Conjectures.Erdos.P82.Part029

section SourceDirectScaleControl
namespace Bounty.Regular82.DirectScale
open Filter Real Finset Update Control
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_size {N B : ℕ} (hb : B ≤ N) : (tails N B).card = N-B := by
  have h : (fronts N B).card + (tails N B).card = N := by
    rw [← card_union_of_disjoint (separated N B),fronts_tails,card_univ,Fintype.card_fin]
  let e : ↥(fronts N B) ≃ Fin B :=
    { toFun := fun x => ⟨x.val.val,(mem_filter.mp x.property).2⟩
      invFun := fun i => ⟨⟨i.val,i.isLt.trans_le hb⟩,mem_filter.mpr ⟨mem_univ _,i.isLt⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc : (fronts N B).card = B := by
    simpa using Fintype.card_congr e
  omega
variable {L ρ τ C w σ : ℝ} {k H J Q R T E f : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Scheduled.tail_size {θ β : ℝ} (s : Scheduled k H J Q R T E f θ β C) :
    (tails (T*J) ((T-R)*J)).card = R*J :=
  (DirectScale.tail_size (Nat.mul_le_mul_right J (Nat.sub_le T R))).trans s.tail_count.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Scheduled.correction_bound {θ β : ℝ} (s : Scheduled k H J Q R T E f θ β C) :
    budget H β + (tails (T*J) ((T-R)*J)).card * (H:ℝ) ≤ E := by
  rw [s.tail_size, mul_comm]
  exact s.correction_size
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Prepared {V : Type} [Fintype V] (G : SimpleGraph V) (W : Set V)
    (n k H J Q R T E f : ℕ) (ρ τ : ℝ) : Prop :=
    let Y := tails (T*J) ((T-R)*J)
    ∃ c : ↥Y × Fin Q → Bool,
      (∀ tag : ↥Y → (Fin H ↪ Fin Q), Balanced c (zipTags tag) ((R*J)/2*H)) ∧
      ∃ (P : Type) (_ : Fintype P)
        (bank : Bank (↥Y × Fin Q) P c ((R*J)/2*H) (f/2) E),
        TagPools G W.toFinset bank.graph (words bank) ρ
          ((n:ℝ) ^ (1-τ/256)) ((k:ℝ)^(-1/32:ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Choices.prepare (h : Choices L ρ τ C w k H J Q R T E f)
    {V : Type} [Fintype V] (G : SimpleGraph V) (W : Set V) {n : ℕ}
    (hW : W.ncard = n) (hR : Pool.Rich5 G W ρ σ) (hr : 0 < ρ) (hr₁ : ρ ≤ 1)
    (hn : 0 < n) (hscale : max 128 (max (2/ρ) (1/σ)) ≤ (k:ℝ)^(1/128:ℝ) ∧
      ((k:ℝ)^(1/128:ℝ))^80 ≤ log n)
    (hτ : 0 < τ) (hτ' : τ⁻¹ ≤ (k:ℝ)^(1/128:ℝ)) (hτσ : τ ≤ σ) (hσ : σ ≤ 1) :
    Prepared G W n k H J Q R T E f ρ τ := by
  have p := h.schedule
  have r := prepare_set G W (T*J) ((T-R)*J) (Fin Q) (Fin H) (E:=E) (f:=f) hW hR
    hr hr₁ p.ready.original_pos hn hscale hτ hτ' hτσ hσ p.tail_size p.tail_count.2.2
    p.divisible (by simpa using p.bank_size) p.bank_small (by simpa using p.labels_small)
  rw [Fintype.card_fin] at r
  exact r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prepared_eventually {A : ℝ} {H : ℝ → ℕ} {τ W : ℝ → ℝ}
    (ha : 0 < A) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hc : 0 < C)
    (hs : 0 < σ) (hs' : σ ≤ 1)
    (ht : ∀ᶠ L in atTop, 0 < τ L ∧ τ L ≤ σ) (ht' : Tiny (fun L => (τ L)⁻¹))
    (hh : Small H) (hm : ∀ᶠ L in atTop, 100 ≤ ρ/100 * H L) (hw : Tiny W) :
    ∀ᶠ n : ℕ in atTop,
    let L := log n
    let k := original A L
    ∃ J Q R T E f : ℕ,
      Choices L ρ (τ L) C (W L) k (H L) J Q R T E f ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V),
        S.ncard = n → Pool.Rich5 G S ρ σ →
        Prepared G S n k (H L) J Q R T E f ρ (τ L) := by
  have htend : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hτ := ht'.original_le ha (by norm_num : (0:ℝ) < 1/128)
  have hch := choices ha hr hr' hc (ht.mono fun _ h => h.1) ht' hh hm hw
  filter_upwards [htend.eventually hch,htend.eventually ht,htend.eventually hτ,
    htend.eventually (control_power ha hr hs),eventually_gt_atTop (0:ℕ)]
      with n hch ht ht' hp hn
  obtain ⟨J,Q,R,T,E,f,h⟩ := hch
  exact ⟨J,Q,R,T,E,f,h,fun G S hS hR =>
    h.prepare G S hS hR hr hr' hn hp ht.1 ht' ht.2 hs'⟩
end
end Bounty.Regular82.DirectScale
end SourceDirectScaleControl
section SourcePath82Cost
namespace Bounty.Regular82
namespace Path82
namespace Controller
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pairs_bound (N B : ℕ) : Fintype.card (Pairs N B) ≤ N * N := by
  simpa using Fintype.card_le_of_injective
    (Subtype.val : Pairs N B → Fin N × Fin N) Subtype.val_injective
variable {M H Q : Type} [Fintype M] [Fintype H] [Fintype Q]
  {N B : ℕ} {C D b r Z g u : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_bound (B : ℕ)
    (hZ : 1 ≤ Z) (hN : (N : ℝ) ≤ Z) (hM : (Fintype.card M : ℝ) ≤ Z)
    (hH : (Fintype.card H : ℝ) ≤ Z)
    (hC : 0 ≤ C) (hC' : C ≤ 2 * Z) (hD : 0 ≤ D) (hD' : D ≤ Z)
    (hb : 0 ≤ b) (hb' : b ≤ 1 / Z ^ 50) :
    cost N B M H C D b ≤ 2 / Z ^ 44 := by
  have hZ' : 0 < Z := by linarith
  have hp : (Fintype.card (Pairs N B) : ℝ) ≤ Z * Z := by
    have hn : (Fintype.card (Pairs N B) : ℝ) ≤ (N : ℝ) * N := by
      exact_mod_cast pairs_bound N B
    exact hn.trans (mul_le_mul hN hN (by positivity) hZ'.le)
  unfold cost
  calc
    _ ≤ Z * (Z * Z * (2 * Z * Z * (Z * (1 / Z ^ 50)))) := by gcongr
    _ = 2 / Z ^ 44 := by field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem margin (B : ℕ)
    (hZ : 16 ≤ Z) (hN : (N : ℝ) ≤ Z) (hM : (Fintype.card M : ℝ) ≤ Z)
    (hH : (Fintype.card H : ℝ) ≤ Z) (hQ : (Fintype.card Q : ℝ) ≤ Z ^ 2)
    (hC : 0 ≤ C) (hC' : C ≤ 2 * Z) (hD : 0 ≤ D) (hD' : D ≤ Z)
    (hb : 0 ≤ b) (hb' : b ≤ 1 / Z ^ 50) (hr : r ≤ 1 / Z ^ 50)
    (hg : 1 / 2 ≤ g) (hu : 1 / 2 ≤ u) :
    cost N B M H C D b ≤ u ∧ Fintype.card Q * r < g * (u - cost N B M H C D b) := by
  have hZ' : 0 < Z := by linarith
  have h1 : 1 ≤ Z := by linarith
  have hc : cost N B M H C D b ≤ 1 / 8 := by
    refine (cost_bound B h1 hN hM hH hC hC' hD hD' hb hb').trans ?_
    have hp : Z ≤ Z ^ 44 := by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 44)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have ho : (Fintype.card Q : ℝ) * r ≤ 1 / 16 := by
    calc
      _ ≤ (Fintype.card Q : ℝ) * (1 / Z ^ 50) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ ≤ Z ^ 2 * (1 / Z ^ 50) := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = 1 / Z ^ 48 := by field_simp
      _ ≤ _ := by
        have hp : Z ≤ Z ^ 48 := by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 48)
        exact one_div_le_one_div_of_le (by norm_num) (hZ.trans hp)
  have hd : 3 / 8 ≤ u - cost N B M H C D b := by linarith
  have h := mul_le_mul hg hd (by norm_num) (by linarith)
  exact ⟨by linarith,by linarith⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem message_bound {J : Type} [Fintype J] {h k : ℕ}
    (hsize : (1 + (h : ℝ)*k) ^ (N * Fintype.card J) ≤ Z) :
    (Fintype.card (Fin N → J → Fin (h*k+1)) : ℝ) ≤ Z := by
  have hc : Fintype.card (Fin N → J → Fin (h*k+1)) = (1 + h*k) ^ (N * Fintype.card J) := by
    simp [← pow_mul, Nat.mul_comm, Nat.add_comm]
  rw [hc]
  push_cast
  exact hsize
end Controller
end Path82
end Bounty.Regular82
end SourcePath82Cost
section SourcePath82Scale
namespace Bounty.Regular82
namespace Path82
namespace Controller
open Filter Real DirectScale
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure ReplayBudget (k : ℕ) (Z D : ℝ) : Prop where
  sixteen : 16 ≤ Z
  originals : (k : ℝ) ≤ Z
  density : D ≤ Z
variable {A : ℝ} {r D τ : ℝ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polynomial_le (hr : Tiny r) (hr' : ∀ᶠ L in atTop, 0 < r L)
    (n : ℕ) (c : ℝ) (hc : 1 ≤ c) :
    ∀ᶠ L in atTop, c * L ^ n ≤ exp ((r L)⁻¹ * L) := by
  have h := (Tiny.const (Real.log_nonneg hc)).add
    ((Tiny.const (Nat.cast_nonneg n)).mul Tiny.log)
  filter_upwards [tiny_cost h hr hr',eventually_gt_atTop (0 : ℝ)] with L hl hL
  have hp : 0 < c := one_pos.trans_le hc
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul hp.ne' (by positivity),Real.log_pow]
  exact hl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget_eventually (ha : 0 < A)
    (hr : Tiny r) (hr' : ∀ᶠ L in atTop, 0 < r L)
    (hd : Tiny (fun L => log (D L))) :
    ∀ᶠ L in atTop, ReplayBudget (original A L) (exp ((r L)⁻¹ * L)) (D L) := by
  filter_upwards [polynomial_le hr hr' 0 16 (by norm_num),
    polynomial_le hr hr' 1 (A+1) (by linarith),original_bounds ha,
    tiny_cost hd hr hr'] with L h16 hk ho hD
  refine ⟨by simpa using h16,ho.2.1.trans (by simpa using hk),?_⟩
  by_cases hp : 0 < D L
  · exact (Real.log_le_iff_le_exp hp).mp hD
  · exact (le_of_not_gt hp).trans (Real.exp_pos _).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mark_budget_eventually (ha : 0 < A)
    (ht : Tiny (fun L => (τ L)⁻¹)) (ht' : ∀ᶠ L in atTop, 0 < τ L)
    (hd : Tiny (fun L => log (D L))) :
    ∀ᶠ L in atTop, ReplayBudget (original A L) (exp (τ L / 4096 * L)) (D L) := by
  have hr := (Tiny.const (show (0:ℝ) ≤ 4096 by norm_num)).mul ht
  have hr' : ∀ᶠ L in atTop, 0 < 4096 * (τ L)⁻¹ := by
    filter_upwards [ht'] with L hL
    positivity
  filter_upwards [budget_eventually ha hr hr' hd] with L h
  simpa only [mul_inv_rev, inv_inv, div_eq_mul_inv] using h
variable {U H Q X : Type} [Fintype U] [Fintype H] [Fintype Q] [Fintype X]
  {k J h q R T E f B N : ℕ} {Z d C b a g u θ β W : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_pairs (group : Q → Fin N) (coord : Q → X)
    (inj : Function.Injective fun i => (group i,coord i)) :
    Fintype.card Q ≤ N * Fintype.card X := by
  simpa using Fintype.card_le_of_injective (fun i => (group i,coord i)) inj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ReplayBudget.scheduled (z : ReplayBudget k Z d)
    (sch : Scheduled k h J q R T E f θ β W)
    (msg : (1 + h * (k:ℝ)) ^ (T*J*J) ≤ Z)
    (hj : Fintype.card U = J) (hh : Fintype.card H = h)
    (hQ : Fintype.card Q ≤ T*J*k)
    (hc : 0 ≤ C) (hc' : C ≤ 2 * Z) (hd : 0 ≤ d)
    (hb : 0 ≤ b) (hb' : b ≤ 1 / Z ^ 50) (ha : a ≤ 1 / Z ^ 50)
    (hg : 1 / 2 ≤ g) (hu : 1 / 2 ≤ u) :
    let M := Fin (T*J) → U → Fin (h*k+1)
    cost (T*J) B M H C d b ≤ u ∧
      Fintype.card Q * a < g * (u - cost (T*J) B M H C d b) := by
  intro M
  have hk := sch.ready.sender_bound
  have hn : T*J ≤ k := sch.ready.senders.trans hk
  have hH : h ≤ k := by
    have h1 : 1 ≤ T*J := le_trans (by decide : 1 ≤ 3) sch.ready.count
    exact (show h ≤ T*J*h by simpa using Nat.mul_le_mul_right h h1).trans hk
  have hm : (Fintype.card M : ℝ) ≤ Z := by
    apply message_bound
    rwa [hj]
  have hN' : (↑(T*J) : ℝ) ≤ Z :=
    le_trans (by exact_mod_cast hn : (↑(T*J) : ℝ) ≤ k) z.originals
  have hh' : (Fintype.card H : ℝ) ≤ Z := by
    rw [hh]
    exact le_trans (by exact_mod_cast hH : (h:ℝ) ≤ k) z.originals
  have hq' : (Fintype.card Q : ℝ) ≤ Z ^ 2 := by
    have hq : (Fintype.card Q : ℝ) ≤ (↑(T*J) : ℝ) * k := by exact_mod_cast hQ
    rw [sq]
    exact hq.trans (mul_le_mul hN' z.originals (by positivity) (by linarith [z.sixteen]))
  exact margin B z.sixteen hN' hm hh' hq' hc hc' hd z.density hb hb' ha hg hu
end
end Controller
end Path82
end Bounty.Regular82
end SourcePath82Scale
section SourcePath82Choices
namespace Bounty.Regular82
namespace Path82
namespace Controller
open Filter Real DirectScale
open scoped Classical
noncomputable section
variable {L ρ τ d c w g u : ℝ} {k h J q R T E f B : ℕ} {Q : Type} [Fintype Q]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem history_loss (τ L : ℝ) :
    exp (-50 * (τ/4096) * L) = 1 / exp (τ/4096 * L) ^ 50 := by
  rw [← Real.exp_nat_mul,one_div,← Real.exp_neg]
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ReplayBudget.choices (z : ReplayBudget k (exp (τ/4096*L)) d)
    (p : Choices L ρ τ c w k h J q R T E f)
    (hQ : Fintype.card Q ≤ T*J*k)
    (hd : 0 ≤ d) (hg : 1 / 2 ≤ g) (hu : 1 / 2 ≤ u) :
    let M := Fin (T*J) → Fin J → Fin (h*k+1)
    let b := exp (-50 * (τ/4096) * L)
    let C := 2 * exp (τ/4096*L)
    cost (T*J) B M (Fin h) C d b ≤ u ∧
      Fintype.card Q * b < g * (u - cost (T*J) B M (Fin h) C d b) := by
  intro M b C
  let Z := exp (τ/4096*L)
  have hZ : 0 < Z := Real.exp_pos _
  have hm : (Fintype.card M : ℝ) ≤ Z := by
    have hc : Fintype.card M = (1 + h*k) ^ (T*J*J) := by
      simp [M,← pow_mul,Nat.mul_comm,Nat.add_comm]
    rw [hc]
    push_cast
    exact p.messages
  have hn := p.schedule.ready.senders.trans p.schedule.ready.sender_bound
  have hh : h ≤ k := by
    have h1 : 1 ≤ T*J := le_trans (by decide : 1 ≤ 3) p.schedule.ready.count
    exact (show h ≤ T*J*h by simpa using Nat.mul_le_mul_right h h1).trans
      p.schedule.ready.sender_bound
  have hN' : (↑(T*J) : ℝ) ≤ Z :=
    le_trans (by exact_mod_cast hn : (↑(T*J) : ℝ) ≤ k) z.originals
  have hh' : (Fintype.card (Fin h) : ℝ) ≤ Z := by
    rw [Fintype.card_fin]
    exact le_trans (by exact_mod_cast hh : (h:ℝ) ≤ k) z.originals
  have hq' : (Fintype.card Q : ℝ) ≤ Z ^ 2 := by
    have hq : (Fintype.card Q : ℝ) ≤ (↑(T*J) : ℝ) * k := by exact_mod_cast hQ
    rw [sq]
    exact hq.trans (mul_le_mul hN' z.originals (by positivity) hZ.le)
  have hb : b ≤ 1 / Z ^ 50 := (history_loss τ L).le
  exact margin B z.sixteen hN' hm hh' hq' (show 0 ≤ C by unfold C; positivity)
    le_rfl hd z.density (show 0 ≤ b by unfold b; positivity) hb hb hg hu
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choices_eventually {A : ℝ} {H : ℝ → ℕ} {τ W D : ℝ → ℝ}
    (ha : 0 < A) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hc : 0 < c)
    (ht : ∀ᶠ L in atTop, 0 < τ L) (ht' : Tiny (fun L => (τ L)⁻¹))
    (hh : Small H) (hm : ∀ᶠ L in atTop, 100 ≤ ρ/100 * H L) (hw : Tiny W)
    (hd : Tiny (fun L => log (D L))) :
    ∀ᶠ n : ℕ in atTop,
    let L := log n
    let k := original A L
    ReplayBudget k (exp (τ L / 4096 * L)) (D L) ∧
      ∃ J Q R T E f : ℕ, Choices L ρ (τ L) c (W L) k (H L) J Q R T E f := by
  have htend : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact htend.eventually ((mark_budget_eventually ha ht' ht hd).and
    (DirectScale.choices ha hr hr' hc ht ht' hh hm hw))
end
end Controller
end Path82
end Bounty.Regular82
end SourcePath82Choices
section SourcePoolDirectScale
namespace Bounty.Regular82.DirectScale
open Real Path82.Controller
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Pretrial {V : Type} [Fintype V] (G : SimpleGraph V) (W : Set V)
    (n k H J Q R T E f : ℕ) (ρ τ C w D : ℝ) : Prop where
  size : W.ncard = n
  large : 1 < n
  rho : 0 < ρ
  rho_le : ρ < 1/4
  tau : 0 < τ
  tau_le : τ ≤ 1
  score : 3 ≤ C
  density : 0 ≤ D
  choices : Choices (log n) ρ τ C w k H J Q R T E f
  ready : Prepared G W n k H J Q R T E f ρ τ
  replay : ReplayBudget k (exp (τ / 4096 * log n)) D
  costs :
    let η := exp (-((k:ℝ)^(1/3:ℝ)))
    let u := DirectScale.score C k - k*(k:ℝ)^(-1/32:ℝ)
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      1/2 ≤ 1 - TagBound.cost k J (T*J) ((n:ℝ)^(1-τ/256))⁻¹ t u η ∧
      1/2 ≤ 1 - (↑(T*J):ℝ) * (D * (H * η)) - 13/1000
variable {V : Type} [Fintype V] {G : SimpleGraph V} {W : Set V}
  {n k H J Q R T E f : ℕ} {ρ τ C w D : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Pretrial.margin (a : Pretrial G W n k H J Q R T E f ρ τ C w D)
    {I : Type} [Fintype I] (hI : Fintype.card I ≤ T * J * k) (B : ℕ) :
    let η := exp (-((k:ℝ)^(1/3:ℝ)))
    let u := DirectScale.score C k - k*(k:ℝ)^(-1/32:ℝ)
    let b := exp (-50 * (τ/4096) * log n)
    let M := Fin (T*J) → Fin J → Fin (H*k+1)
    let c := cost (T*J) B M (Fin H) (2 * exp (τ/4096 * log n)) D b
    let s := 1 - (↑(T*J):ℝ) * (D * (H * η)) - 13/1000
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ c ≤ s ∧
      Fintype.card I * b <
        (1 - TagBound.cost k J (T*J) ((n:ℝ)^(1-τ/256))⁻¹ t u η) * (s - c) := by
  obtain ⟨t,ht,ht',hg,hu⟩ := a.costs
  exact ⟨t,ht,ht',a.replay.choices (B := B) a.choices hI a.density hg hu⟩
end
end Bounty.Regular82.DirectScale
end SourcePoolDirectScale
section SourceDirectScaleExplicit
namespace Bounty.Regular82.DirectScale
open Filter Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def blockCount (A τ : ℝ) (H : ℕ) (w : ℝ) :=
  blocks A (denominator (4096*τ⁻¹) H w)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tagNumber (ρ : ℝ) (H J : ℕ) :=
  let ε := tolerance (ρ/100) J
  tagCount H (tagFactor H ε) ε⁻¹
variable {A ρ C σ : ℝ} {H J : ℝ → ℕ} {τ W : ℝ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockCount_small (ha : 0 < A) (ht : Tiny (fun L => (τ L)⁻¹))
    (hh : Small H) (hw : Tiny W) :
    Small (fun L => blockCount A (τ L) (H L) (W L)) :=
  blocks_tiny ha ((Tiny.const (show (0:ℝ) ≤ 4096 by norm_num)).mul ht) hh.tiny hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tagNumber_small (hr : 0 < ρ) (hh : Small H) (hj : Small J) :
    Small (fun L => tagNumber ρ (H L) (J L)) := by
  have he := tolerance_tiny (show 0 < ρ/100 by positivity) hj.tiny
  exact tags_tiny hh.tiny (tagFactor_tiny hh.tiny he) he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem explicit_choices (ha : 0 < A) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hc : 0 < C)
    (ht : ∀ᶠ L in atTop, 0 < τ L) (ht' : Tiny (fun L => (τ L)⁻¹))
    (hh : Small H) (hm : ∀ᶠ L in atTop, 100 ≤ ρ/100 * H L) (hw : Tiny W) :
    ∀ᶠ L in atTop,
    let J := blockCount A (τ L) (H L) (W L)
    let Q := tagNumber ρ (H L) J
    ∃ R T E f : ℕ, Choices L ρ (τ L) C (W L) (original A L) (H L) J Q R T E f := by
  let Z := fun L => 4096*(τ L)⁻¹
  let J := fun L => blockCount A (τ L) (H L) (W L)
  let Q := fun L => tagNumber ρ (H L) (J L)
  have hJ : Small J := blockCount_small ha ht' hh hw
  have hQ : Small Q := tagNumber_small hr hh hJ
  have hz : Tiny Z := (Tiny.const (show (0:ℝ) ≤ 4096 by norm_num)).mul ht'
  have hz' : ∀ᶠ L in atTop, 0 < Z L := by
    filter_upwards [ht] with L h
    unfold Z
    positivity
  have hH : ∀ᶠ L in atTop, 0 < H L := by
    filter_upwards [hm] with L h
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at h
    norm_num at h
  have hd : ∀ᶠ L in atTop, 0 < denominator (Z L) (H L) (W L) := by
    filter_upwards [hz',hH,hw 1 one_pos] with L h₁ h₂ h₃
    exact (mark_cost h₁ (by positivity : 0 < (H L:ℝ)) h₃.1).1
  have hj : ∀ᶠ L in atTop, 0 < J L := by
    filter_upwards [hd,eventually_ge_atTop (1:ℝ)] with L h₁ h₂
    exact (blocks_charge ha h₁ h₂).1
  have hsch := scheduled_eventually ha (show 0 < ρ/100 by positivity)
    (by linarith only [hr']) (show 0 < ρ/10 by positivity) hc hJ hh hQ hz hj hH hm hz'
  filter_upwards [hsch,hd,hj,hH,eventually_ge_atTop (1:ℝ)] with L hs hd hj hH hL
  obtain ⟨R,T,E,f,hsch,hmsg⟩ := hs
  have he : 0 < tolerance (ρ/100) (J L) := by unfold tolerance; positivity
  obtain ⟨h₁,h₂⟩ := tagCost hH
    (show 0 ≤ tagFactor (H L) (tolerance (ρ/100) (J L)) by unfold tagFactor; positivity) he
  have hid : (Z L)⁻¹ = τ L / 4096 := by unfold Z; rw [mul_inv_rev,inv_inv,div_eq_mul_inv]
  rw [hid] at hmsg
  exact ⟨R,T,E,f,hsch,(blocks_charge ha hd hL).2,hd,h₁,h₂,hmsg⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem explicit_prepared (ha : 0 < A) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hc : 0 < C)
    (hs : 0 < σ) (hs' : σ ≤ 1)
    (ht : ∀ᶠ L in atTop, 0 < τ L ∧ τ L ≤ σ) (ht' : Tiny (fun L => (τ L)⁻¹))
    (hh : Small H) (hm : ∀ᶠ L in atTop, 100 ≤ ρ/100 * H L) (hw : Tiny W) :
    ∀ᶠ n : ℕ in atTop,
    let L := log n
    let k := original A L
    let J := blockCount A (τ L) (H L) (W L)
    let Q := tagNumber ρ (H L) J
    ∃ R T E f : ℕ,
      Choices L ρ (τ L) C (W L) k (H L) J Q R T E f ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V),
        S.ncard = n → Pool.Rich5 G S ρ σ →
        Prepared G S n k (H L) J Q R T E f ρ (τ L) := by
  have htend : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hτ := ht'.original_le ha (by norm_num : (0:ℝ) < 1/128)
  have hch := explicit_choices ha hr hr' hc (ht.mono fun _ h => h.1) ht' hh hm hw
  filter_upwards [htend.eventually hch,htend.eventually ht,htend.eventually hτ,
    htend.eventually (control_power ha hr hs),eventually_gt_atTop (0:ℕ)]
      with n hch ht ht' hp hn
  obtain ⟨R,T,E,f,h⟩ := hch
  exact ⟨R,T,E,f,h,fun G S hS hR =>
    h.prepare G S hS hR hr hr' hn hp ht.1 ht' ht.2 hs'⟩
end
end Bounty.Regular82.DirectScale
end SourceDirectScaleExplicit
section SourceResidueBudget
namespace Bounty.Regular82.DirectScale
open Filter Real
noncomputable section
variable {A C D M η L τ : ℝ} {n k J H N : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget_tail (hk : 1 ≤ (k : ℝ)) (hC : 3 ≤ C)
    (hp : 2 * (k : ℝ) ^ (1/3 : ℝ) ≤ (k : ℝ) ^ (15/16 : ℝ)) :
    let t := (k : ℝ)^(-1/32 : ℝ)
    let u := score C k - k * t
    0 ≤ t ∧ t ≤ 1 ∧ TagBound.tail k t u ≤ 2 * exp (-((k : ℝ) ^ (1/3 : ℝ))) ^ 2 := by
  intro t u
  have hk₀ : 0 < (k : ℝ) := one_pos.trans_le hk
  have h₀ : 0 < t := by unfold t; positivity
  refine ⟨h₀.le, Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num : (-1/32 : ℝ) ≤ 0), ?_⟩
  have ht : (k : ℝ) * t = (k : ℝ)^(31/32 : ℝ) := by
    unfold t
    nth_rw 1 [← Real.rpow_one (k : ℝ)]
    rw [← Real.rpow_add hk₀]
    norm_num
  have he : t * (k : ℝ)^(31/32 : ℝ) = (k : ℝ)^(15/16 : ℝ) := by
    unfold t
    rw [← Real.rpow_add hk₀]
    norm_num
  have hu : 2 * (k : ℝ)^(31/32 : ℝ) ≤ u := by
    unfold u score
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_right hC
      (show 0 ≤ (k : ℝ)^(31/32 : ℝ) by positivity)]
  unfold TagBound.tail
  rw [← Real.exp_nat_mul, Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  linarith only [congrArg (fun a : ℝ => t * a) ht, he, hp,
    mul_le_mul_of_nonneg_left hu h₀.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget_cost (hk : 1 ≤ (k : ℝ)) (hJ : J ≤ k) (hN : N ≤ k)
    (hM : M ≤ η) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hsmall : (k : ℝ)^2 * η ≤ 1/32) {t u : ℝ}
    (htail : TagBound.tail k t u ≤ 2 * η^2) :
    1/2 ≤ 1 - TagBound.cost k J N M t u η := by
  have h₁ : (k : ℝ) * (k * M) ≤ 1/32 := by
    rw [← mul_assoc, ← sq]
    exact (mul_le_mul_of_nonneg_left hM (by positivity)).trans hsmall
  have h₂ : (k : ℝ) * TagBound.tail k t u ≤ 2 * (1/32) := by
    calc
      _ ≤ k * (2 * η^2) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = 2 * ((k : ℝ) * η * η) := by ring
      _ ≤ 2 * ((k : ℝ) * k * η) := by gcongr; exact hη₁.trans hk
      _ ≤ _ := by rw [← sq]; exact mul_le_mul_of_nonneg_left hsmall (by norm_num)
  have hj : (J : ℝ) ≤ k := by exact_mod_cast hJ
  have hn : (N : ℝ) ≤ k := by exact_mod_cast hN
  have h₃ : (N : ℝ) * (J * (TagBound.tail k t u + TagBound.tail k t u) / η) ≤ 4 * (1/32) := by
    calc
      _ ≤ (N : ℝ) * (J * (2 * η^2 + 2 * η^2) / η) := by gcongr
      _ = 4 * ((N : ℝ) * J * η) := by field_simp; ring
      _ ≤ 4 * ((k : ℝ) * k * η) := by gcongr
      _ ≤ _ := by rw [← sq]; exact mul_le_mul_of_nonneg_left hsmall (by norm_num)
  unfold TagBound.cost
  linarith only [h₁,h₂,h₃]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget_logs (hA : 0 < A) :
    Tiny (fun L => log (original A L)) := by
  have h := (Tiny.const (Real.log_nonneg (show 1 ≤ A+1 by linarith))).add Tiny.log
  apply h.mono
  filter_upwards [original_bounds hA, eventually_gt_atTop (0 : ℝ)] with L hk hL
  refine ⟨Real.log_nonneg hk.2.2, ?_⟩
  rw [← Real.log_mul (by positivity) hL.ne']
  exact Real.log_le_log (one_pos.trans_le hk.2.2) hk.2.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget_small (hk : 1 ≤ (k : ℝ)) (hD : 0 ≤ D) (hlog : 0 ≤ log D)
    (h : log 32 + 2 * log k + log D ≤ (k : ℝ)^(1/3 : ℝ)) :
    let η := exp (-((k : ℝ)^(1/3 : ℝ)))
    (k : ℝ)^2 * η ≤ 1/32 ∧ k * D * η ≤ 1/32 := by
  intro η
  have hk₀ := one_pos.trans_le hk
  have h1 := Real.exp_le_exp.mpr h
  have h2 : 32 * (k : ℝ)^2 * exp (log D) ≤ exp ((k : ℝ)^(1/3 : ℝ)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 32),
      two_mul (log (k:ℝ)), Real.exp_add, Real.exp_log hk₀, ← sq] at h1
    exact h1
  have hs : (k : ℝ)^2 * exp (log D) * η ≤ 1/32 := by
    unfold η
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [h2]
  have hd : D ≤ exp (log D) := by
    rcases hD.eq_or_lt with he | he
    · rw [← he]; positivity
    · exact (Real.exp_log he).ge
  have he : 1 ≤ exp (log D) := Real.one_le_exp_iff.mpr hlog
  have heta : 0 ≤ η := (exp_pos _).le
  have hsq : (k : ℝ) ≤ (k : ℝ)^2 := by nlinarith
  exact ⟨(mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) he) heta).trans hs,
    (mul_le_mul_of_nonneg_right (mul_le_mul hsq hd hD (by positivity)) heta).trans hs⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget_pool (hA : 0 < A) (hk : (k : ℝ) ≤ (A+1) * L)
    (hp : 2 * (A+1) * (k : ℝ)^(1/3 : ℝ) ≤ k) (hn : 0 < n)
    (he : log n = L) (hτ : τ ≤ 1) :
    ((n : ℝ)^(1 - τ/256))⁻¹ ≤ exp (-((k : ℝ)^(1/3 : ℝ))) := by
  have hl : 0 ≤ L := by rw [← he]; exact Real.log_nonneg (by exact_mod_cast hn)
  have hx : 2 * (k : ℝ)^(1/3 : ℝ) ≤ L := by
    apply le_of_mul_le_mul_left _ (show 0 < A+1 by positivity)
    linarith only [hp,hk]
  rw [Real.rpow_def_of_pos (by positivity : 0 < (n : ℝ)), he, ← Real.exp_neg, Real.exp_le_exp]
  linarith only [hl, hx, mul_le_mul_of_nonneg_left hτ hl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem probability_budget {D : ℝ → ℝ} (ha : 0 < A) (hd : Tiny (fun L => log (D L))) :
    ∀ᶠ L in atTop, ∀ {n : ℕ} {τ C : ℝ} {H J N : ℕ}, 0 < n → log n = L → τ ≤ 1 →
      3 ≤ C → 0 ≤ D L → J ≤ original A L → N ≤ original A L → N*H ≤ original A L →
      let k := original A L
      let η := exp (-((k:ℝ)^(1/3:ℝ)))
      let u := score C k - k*(k:ℝ)^(-1/32:ℝ)
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        1/2 ≤ 1 - TagBound.cost k J N ((n:ℝ)^(1-τ/256))⁻¹ t u η ∧
        1/2 ≤ 1 - N*(D L*(H*η)) - 13/1000 := by
  have hx := ((Tiny.const (Real.log_nonneg (show (1 : ℝ) ≤ 32 by norm_num))).add
    ((Tiny.const (show (0 : ℝ) ≤ 2 by norm_num)).mul (budget_logs ha))).add hd
  have htail := (Tiny.const (show (0 : ℝ) ≤ 2 by norm_num)).original_absorb ha
    (show (1/3 : ℝ) < 15/16 by norm_num)
  have hpool := (Tiny.const (show 0 ≤ 2*(A+1) by positivity)).original_absorb ha
    (show (1/3 : ℝ) < 1 by norm_num)
  filter_upwards [original_bounds ha, hd 1 one_pos, hx.original_le ha (show (0:ℝ) < 1/3 by norm_num),
    htail,hpool] with L hb hd₀ hs ht hm
  intro n τ C H J N hn he hτ hC hD hJ hN hNH k η u
  rw [Real.rpow_one] at hm
  obtain ⟨hsmall,hsmall'⟩ := budget_small hb.2.2 hD hd₀.1 hs
  obtain ⟨ht₀,ht₁,hprob⟩ := budget_tail hb.2.2 hC ht
  have hh := budget_pool ha hb.2.1 hm hn he hτ
  have hη : 0 < η := exp_pos _
  have hη₁ : η ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine ⟨(k:ℝ)^(-1/32:ℝ),ht₀,ht₁,budget_cost hb.2.2 hJ hN hh hη hη₁ hsmall hprob,?_⟩
  have hn' : (N : ℝ) * H ≤ k := by exact_mod_cast hNH
  have hcost : (N : ℝ) * (D L * (H * η)) ≤ 1/32 := by
    rw [show (N : ℝ) * (D L * (H * η)) = (N * (H : ℝ)) * D L * η by ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn' hD) hη.le).trans hsmall'
  linarith only [hcost]
end
end Bounty.Regular82.DirectScale
end SourceResidueBudget
section SourcePoolDirectBudget
namespace Bounty.Regular82.DirectScale
open Real Filter Path82.Controller
open scoped Classical
noncomputable section
variable {A ρ σ C : ℝ} {τ w D : ℝ → ℝ} {H : ℝ → ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pretrial_eventually (hρ : 0 < ρ) (hρ' : ρ < 1/4)
    (hσ : 0 < σ) (hσ' : σ < 1/4) (hA : 0 < A) (hC : 3 ≤ C)
    (ht : ∀ᶠ L in atTop, 0 < τ L ∧ τ L ≤ σ) (ht' : Tiny (fun L => (τ L)⁻¹))
    (hh : Small H) (hm : ∀ᶠ L in atTop, 100 ≤ ρ/100 * H L) (hw : Tiny w)
    (hd : Tiny (fun L => log (D L))) (hd' : ∀ᶠ L in atTop, 0 ≤ D L) :
    ∀ᶠ n : ℕ in atTop,
      let L := log n
      let k := original A L
      let J := blockCount A (τ L) (H L) (w L)
      let Q := tagNumber ρ (H L) J
      ∃ R T E f : ℕ, Choices L ρ (τ L) C (w L) k (H L) J Q R T E f ∧
        ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (W : Set V),
          W.ncard = n → Pool.Rich5 G W ρ σ →
          Pretrial G W n k (H L) J Q R T E f ρ (τ L) C (w L) (D L) := by
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hprep := explicit_prepared hA hρ (by linarith) (show 0 < C by linarith)
    hσ (by linarith) ht ht' hh hm hw
  have hbudget := mark_budget_eventually hA ht' (ht.mono fun _ h => h.1) hd
  filter_upwards [hprep,hlog.eventually hbudget,hlog.eventually ht,
    hlog.eventually (probability_budget hA hd),hlog.eventually hd',
    eventually_gt_atTop (1:ℕ)] with n hp hb ht' hp' hD hn
  obtain ⟨R,T,E,f,a,b⟩ := hp
  refine ⟨R,T,E,f,a,?_⟩
  intro V _ G W hW hr
  have ht₁ : τ (log n) ≤ 1 := ht'.2.trans (by linarith)
  refine ⟨hW,hn,hρ,hρ',ht'.1,ht₁,hC,hD,a,b G W hW hr,hb,?_⟩
  have p := a.schedule.ready
  exact hp' (show 0 < n by omega) rfl ht₁ hC hD p.owners_fit
    (p.senders.trans p.sender_bound) p.sender_bound
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Choices.tolerance_bounds {L t w : ℝ} {k H J Q R T E f : ℕ}
    (h : Choices L ρ t C w k H J Q R T E f) :
    0 < tolerance (ρ/100) J ∧ tolerance (ρ/100) J ≤ 1 := by
  have p := h.schedule.ready
  have hu := p.theta_le
  have hj : 1 ≤ (J:ℝ) := by exact_mod_cast p.owners
  have hp := p.theta
  unfold tolerance
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Pretrial.room {V : Type} [Fintype V] {G : SimpleGraph V} {W : Set V}
    {n k H J Q R T E f : ℕ} {τ w D : ℝ}
    (a : Pretrial G W n k H J Q R T E f ρ τ C w D) :
    2 * (H:ℝ) ≤ exp (61 * (τ/4096) * log n) := by
  let z := exp (τ/4096 * log n)
  have hz : 16 ≤ z := a.replay.sixteen
  have h := a.choices.schedule.ready
  have hn : 1 ≤ T*J := (by decide : 1 ≤ 3).trans h.count
  have hh : H ≤ k :=
    (show H ≤ T*J*H by simpa using Nat.mul_le_mul_right H hn).trans h.sender_bound
  have h₁ : (H:ℝ) ≤ z := (Nat.cast_le.mpr hh).trans a.replay.originals
  calc
    _ ≤ z * z := mul_le_mul (by linarith) h₁ (by positivity) (by linarith)
    _ = z^2 := (sq z).symm
    _ ≤ z^61 := pow_le_pow_right₀ (by linarith) (by decide)
    _ = _ := by
      unfold z
      rw [← exp_nat_mul,mul_assoc]
      norm_num
end
end Bounty.Regular82.DirectScale
end SourcePoolDirectBudget
section SourceAffineSelectionDensity
namespace Bounty.Regular82.DirectScale
open Real Filter
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def densityCap (H : ℕ) (ε : ℝ) : ℝ :=
  exp (((H:ℝ)+1)*(2 + 100*ε⁻¹) + ((H:ℝ)+1)^2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_le_densityCap (H : ℕ) {ε : ℝ} (hε : 0 < ε) : 1 ≤ densityCap H ε :=
  Real.one_le_exp_iff.mpr (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem densityCap_tiny {H : ℝ → ℕ} {e : ℝ → ℝ}
    (hh : Small H) (he : Tiny (fun L => (e L)⁻¹)) :
    Tiny (fun L => log (2 * densityCap (H L) (e L) ^ H L)) := by
  have h := hh.tiny.add (Tiny.const (by norm_num : (0:ℝ) ≤ 1))
  have h' := (Tiny.const (by norm_num : (0:ℝ) ≤ 2)).add
    ((Tiny.const (by norm_num : (0:ℝ) ≤ 100)).mul he)
  simp only [densityCap, Real.log_mul (by norm_num : (2:ℝ) ≠ 0)
    (pow_ne_zero _ (exp_pos _).ne'), Real.log_pow, Real.log_exp]
  exact (Tiny.const (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).add
    (hh.tiny.mul ((h.mul h').add (h.pow 2)))
variable {N H : ℕ} {ε a : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem densityCap_bound (hn : 0 < N) (hnh : N ≤ H) (hε : 0 < ε) :
    let κ := ε/100
    let t := κ/((N:ℝ)+1)
    ((2:ℝ)^N / (κ^N/2)) / t * (N:ℝ)^N ≤ densityCap H ε := by
  intro κ t
  have hk : 0 < κ := by unfold κ; positivity
  have ht : 0 < t := by unfold t; positivity
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hh : (N:ℝ) ≤ H := by exact_mod_cast hnh
  have hl : -log κ ≤ 100*ε⁻¹ := by
    rw [← Real.log_inv, show κ⁻¹ = 100*ε⁻¹ by unfold κ; rw [inv_div, div_eq_mul_inv]]
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 100*ε⁻¹ by positivity)]
  unfold densityCap
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) ht.ne', Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have hlog : log t = log κ - log ((N:ℝ)+1) := Real.log_div hk.ne' (by positivity)
  rw [hlog]
  calc
    _ ≤ ((N:ℝ)+1)*(2 + 100*ε⁻¹) + ((N:ℝ)+1)^2 := by
      have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      have h₁ := Real.log_le_sub_one_of_pos (show 0 < (N:ℝ)+1 by positivity)
      linarith only [hn', h₁, mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hn') hn'.le,
        mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (N:ℝ)+1 by positivity),
        mul_le_mul_of_nonneg_left hl (show 0 ≤ (N:ℝ)+1 by positivity)]
    _ ≤ _ := by gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tagFactor_cost (hn : 0 < N) (hnh : N ≤ H) (hε : 0 < ε) (ha : 0 ≤ a) :
    let κ := ε/100
    let t := κ/((N:ℝ)+1)
    2*(N*(a/κ))/t ≤ tagFactor H ε * a ∧
      2*(N*(N*(a/κ)))/t ≤ tagFactor H ε * a := by
  intro κ t
  have hk : 0 < κ := by unfold κ; positivity
  have ht : 0 < t := by unfold t; positivity
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hh : (N:ℝ) ≤ H := by exact_mod_cast hnh
  have hrep : 2*(N*(N*(a/κ)))/t ≤ tagFactor H ε * a := by
    calc
      _ = tagFactor N ε * a := by unfold tagFactor t κ; field_simp
      _ ≤ _ := by unfold tagFactor; gcongr
  refine ⟨le_trans ?_ hrep, hrep⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (by positivity) hn') (by norm_num)) ht.le
end
end Bounty.Regular82.DirectScale
end SourceAffineSelectionDensity
section SourceSmallSpecMargin
namespace Bounty.Regular82.Selection.Spec
open DirectScale Real
open scoped Classical
noncomputable section
variable {k H J Q R T E f : ℕ} {C θ ρ τ w L : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_error (h : Ready k J H R T f θ C) (hC : 3 ≤ C) :
    (k:ℝ)^(-1/32:ℝ) ≤ tolerance θ J / 3 := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr h.original_pos
  have ht : (T:ℝ) ≤ k := Nat.cast_le.mpr ((h.total.trans h.senders).trans h.sender_bound)
  have hj : 1 ≤ (J:ℝ) := by exact_mod_cast h.owners
  have hh : 100 ≤ (H:ℝ) := h.margin.trans (mul_le_of_le_one_left (by positivity) h.theta_le)
  have he : 3 * (k:ℝ)^(31/32:ℝ) ≤ DirectScale.error C k H f := by
    unfold DirectScale.error score
    exact (mul_le_mul_of_nonneg_right hC (by positivity)).trans (le_add_of_nonneg_left (by positivity))
  have ht' : 30 * (k:ℝ)^(31/32:ℝ) ≤ (T:ℝ) := by
    apply le_of_mul_le_mul_left _ hk
    calc
      _ = 10 * (k:ℝ) * (3 * (k:ℝ)^(31/32:ℝ)) := by ring
      _ ≤ 10 * (k:ℝ) * DirectScale.error C k H f := by gcongr
      _ ≤ (T:ℝ)^2 := h.errors
      _ ≤ (k:ℝ) * T := by rw [sq]; gcongr
  have hJ : 0 < (J:ℝ) := by linarith
  have hu : 3000 * J * (k:ℝ)^(31/32:ℝ) ≤ θ * k := by
    calc
      _ = (J:ℝ) * ((30 * (k:ℝ)^(31/32:ℝ)) * 1 * 100) := by ring
      _ ≤ (J:ℝ) * ((T:ℝ)*J*H) := by gcongr
      _ ≤ 8*(J:ℝ) * ((T:ℝ)*J*H) := by gcongr; linarith
      _ ≤ θ*k := h.capacity
  unfold tolerance
  rw [div_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hk
  have hid : (k:ℝ) * (k:ℝ)^(-1/32:ℝ) = (k:ℝ)^(31/32:ℝ) := by
    rw [show (31/32:ℝ) = 1 + (-1/32) by norm_num, Real.rpow_add hk,Real.rpow_one]
  rw [← mul_assoc,hid]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tagRate (Q : ℕ) (need : Prop) : ℝ := if need then 1 / (Q:ℝ) else 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem margin (h : Choices L ρ τ C w k H J Q R T E f) (hC : 3 ≤ C) (need : Prop) :
    let ε := tolerance (ρ/100) J
    let b := tagFactor H ε * tagRate Q need
    Margin need H (densityCap H ε) b b ε (ε/100) ((k:ℝ)^(-1/32:ℝ)) := by
  intro ε b
  obtain ⟨he,he'⟩ := h.tolerance_bounds
  have hb : 0 ≤ b := by
    unfold b tagRate tagFactor ε
    split <;> positivity
  refine ⟨h.schedule.ready.group_size,one_le_densityCap _ he,hb,hb,
    he.le,he'.trans (by norm_num),?_,?_⟩
  · unfold ε
    linarith only [he,sender_error h.schedule.ready hC]
  · intro hn
    unfold b tagRate
    rw [ite_eq_left hn,← mul_div_assoc,mul_one]
    exact h.repeats.le
end
end Bounty.Regular82.Selection.Spec
end SourceSmallSpecMargin
section SourceUpdateWords
namespace Bounty.Regular82.Update
open scoped Classical
noncomputable section
variable {N B : ℕ} {X V Z : Type} [Fintype X] [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Visit (B : ℕ) (Z : Type) (s : Fin N) (X : Type) where
  owner : Finset X
  n : ℕ
  order : Fin n ≃ Marks B Z owner s
  score : Z → ℤ
  ok : ℕ → (Fin n → Z → ℝ) → Prop
namespace Visit
variable {s : Fin N} (v : Visit B Z s X) (G : SimpleGraph V)
  (x : X → V) (w : Fin N → Z → V) (r : X → ℤ) (q : Fin N → Z → ℤ) (K : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def correct (u : Fin v.n → Z → ℝ) : Prop :=
  v.ok v.n u ∧ ∀ t, records G x v.owner r v.score t →
    matchesWord G (fun i => mark x w (v.order i)) u t → received B G x w s r q K t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def words : Fin v.n → Z → ℝ := Classical.epsilon (v.correct G x w r q K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Passed (μ δ K : ℝ) (r : X → ℤ) : Prop where
  data : ∃ β p θ : ℝ, 0 < β ∧ 0 ≤ θ ∧ μ = p * Fintype.card Z ∧
    δ = θ * Fintype.card Z ∧ Packet.budget Z β ≤ K ∧ β ≤ p - 5 * θ ∧
    p + 5 * θ ≤ 1 - β ∧
    (∀ z, |(∑ u, (v.score u : ℝ)) / Fintype.card Z - v.score z| ≤ θ * v.owner.card) ∧
    ∀ (i : Fin v.n) u, v.ok i.val u →
      Packet.Realizes β (fun b => v.ok (i.val + 1) (Function.update u i b))
  nonempty : v.owner.Nonempty
  initial : v.ok 0 0
  counts : ∀ i ∈ v.owner, |(r i : ℝ) - μ| ≤ 4 * δ
variable {v G x w r q K} {μ δ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Passed.works [Nonempty Z] (h : v.Passed μ δ K r) (G : SimpleGraph V)
    (x : X → V) (w : Fin N → Z → V) (q : Fin N → Z → ℤ)
    (hq : ∀ j ∈ prior B s, ∀ z, |(q j z : ℝ) - μ| ≤ 4 * δ) :
    v.correct G x w r q K (v.words G x w r q K) := by
  obtain ⟨β,p,θ,hβ,hθ,rfl,rfl,hK,hl,hu,ha,step⟩ := h.data
  apply Classical.epsilon_spec
  exact choose_words G x w v.order h.nonempty r q v.score hβ hθ hK hl hu
    (fun i hi => by rw [mul_assoc]; exact h.counts i hi)
    (fun j hj z => by rw [mul_assoc]; exact hq j hj z) ha v.ok h.initial step
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Terminal (v : Visit B Z s X) (G : SimpleGraph V) (x : X → V)
    (w : Fin N → Z → V) (r : X → ℤ) (q : Fin N → Z → ℤ) (K : ℝ)
    (out : (Z → V) → Prop) : Prop :=
  let u := v.words G x w r q K
  v.ok v.n u → ∃ t, out t ∧ records G x v.owner r v.score t ∧
    matchesWord G (fun i => mark x w (v.order i)) u t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Passed.realize [Nonempty Z] {out : (Z → V) → Prop}
    (h : v.Passed μ δ K r)
    (hq : ∀ j ∈ prior B s, ∀ z, |(q j z : ℝ) - μ| ≤ 4 * δ)
    (ht : v.Terminal G x w r q K out) :
    ∃ t, out t ∧ received B G x w s r q K t := by
  obtain ⟨hok,hw⟩ := h.works G x w q hq
  obtain ⟨t,ht',hr,hm⟩ := ht hok
  exact ⟨t,ht',hw t hr hm⟩
end Visit
end
end Bounty.Regular82.Update
end SourceUpdateWords
section SourceSelectSeed
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
namespace Law
variable {C T : Type} [Fintype C] [Fintype T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def point (t : T) : Law T where
  wt x := if x = t then 1 else 0
  nonneg x := by split <;> norm_num
  total := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def stopped : Option (Law T) → Law (Option T)
  | none => point none
  | some μ => μ.map some
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stopped_some (q : Option (Law T)) (t : T) :
    (stopped q).wt (some t) = match q with
      | none => 0
      | some μ => μ.wt t := by
  cases q with
  | none => simp [stopped,point]
  | some μ => simp [stopped,map,prob_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stopped_none (q : Option (Law T)) :
    (stopped q).wt none = if q = none then 1 else 0 := by
  cases q with
  | none => simp [stopped,point]
  | some μ => simp [stopped,map,prob,mean]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def seed (q : C → Option (Law T)) : Law (C → Option T) :=
  product (fun c => stopped (q c))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seed_draw (q : C → Option (Law T)) (c : C) (t : T) :
    (seed q).prob (fun s => s c = some t) = match q c with
      | none => 0
      | some μ => μ.wt t := by
  have he (E : Option T → Prop) : (seed q).prob (fun s => E (s c)) = (stopped (q c)).prob E :=
    marginal (fun c => stopped (q c)) c (fun x => if E x then 1 else 0)
  exact (he (fun x => x = some t)).trans ((prob_eq (stopped (q c)) (some t)).trans (stopped_some _ _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seed_positive (q : C → Option (Law T)) {s : C → Option T}
    (h : 0 < (seed q).wt s) (c : C) : 0 < (stopped (q c)).wt (s c) := by
  apply lt_of_le_of_ne ((stopped (q c)).nonneg _)
  intro hz
  exact h.ne' (prod_eq_zero (mem_univ c) hz.symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seed_none (q : C → Option (Law T)) {s : C → Option T}
    (h : 0 < (seed q).wt s) (c : C) : s c = none ↔ q c = none := by
  have hp := seed_positive q h c
  cases he : s c with
  | none =>
    rw [he, stopped_none] at hp
    by_cases hh : q c = none <;> simp [hh] at hp ⊢
  | some t =>
    rw [he, stopped_some] at hp
    cases hq : q c <;> simp [hq] at hp ⊢
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seed_support (q : C → Option (Law T)) {s : C → Option T}
    (h : 0 < (seed q).wt s) {c : C} {μ : Law T} (hq : q c = some μ) :
    ∃ t, s c = some t ∧ 0 < μ.wt t := by
  have hp := seed_positive q h c
  cases he : s c with
  | none => simp [he,stopped_none,hq] at hp
  | some t =>
    rw [he,stopped_some,hq] at hp
    exact ⟨t,rfl,hp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seed_density (q : C → Option (Law T)) (c : C) (base : Law T) {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ μ, q c = some μ → ∀ t, μ.wt t ≤ D * base.wt t) (t : T) :
    (seed q).prob (fun s => s c = some t) ≤ D * base.wt t := by
  rw [seed_draw]
  cases he : q c with
  | none => exact mul_nonneg hD (base.nonneg t)
  | some μ => exact h μ he t
end Law
end
end Selection
end Bounty.Regular82
end SourceSelectSeed
section SourcePath82Cell
namespace Bounty.Regular82
namespace Path82
namespace Cell
open Selection
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Query (X T : Type) := X × Set T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Seed (X T : Type) := Query X T → Option T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def transport {T : Type} {I J : Fintype T} (μ : @Law T I) : @Law T J :=
  (Subsingleton.elim I J) ▸ μ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transport_prob {T : Type} {I J : Fintype T} (μ : @Law T I) (E : T → Prop) :
    @Law.prob T J (transport μ) E = @Law.prob T I μ E := by
  cases Subsingleton.elim I J
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transport_wt {T : Type} {I J : Fintype T} (μ : @Law T I) (x : T) :
    @Law.wt T J (transport μ) x = @Law.wt T I μ x := by
  cases Subsingleton.elim I J
  rfl
variable {X T : Type} [Fintype X] [Fintype T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Admissible (base : Law T) (C : ℝ) (E : T → Prop) (ν : Law T) : Prop :=
  (∀ t, ν.wt t ≤ C * base.wt t) ∧ ∀ t, 0 < ν.wt t → E t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def kernel (base : X → Law T) (C : ℝ) (q : Query X T) : Option (Law T) :=
  if h : ∃ ν, Admissible (base q.1) C (fun t => t ∈ q.2) ν then some h.choose else none
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def seed (base : X → Law T) (C : ℝ) : Law (Seed X T) :=
  transport (Law.seed (kernel base C))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def draw (x : X) (E : T → Prop) (y : Seed X T) : Option T :=
  y ⟨x, { t | E t }⟩
omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_ok (base : X → Law T) {C : ℝ} (q : Query X T) {ν : Law T}
    (h : kernel base C q = some ν) : Admissible (base q.1) C (fun t => t ∈ q.2) ν := by
  unfold kernel at h
  split at h
  · rename_i he
    rw [← Option.some.inj h]
    exact he.choose_spec
  · contradiction
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem density (base : X → Law T) {C : ℝ} (hC : 0 ≤ C)
    (x : X) (E : T → Prop) (t : T) :
    (seed base C).prob (fun y => draw x E y = some t) ≤ C * (base x).wt t := by
  rw [seed,transport_prob]
  exact Law.seed_density (kernel base C) ⟨x, { t | E t }⟩ (base x) hC
    (fun _ h => (kernel_ok base ⟨x, { t | E t }⟩ h).1) t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem success {base : X → Law T} {C : ℝ} {x : X} {E : T → Prop} {y : Seed X T}
    (hy : 0 < (seed base C).wt y)
    (h : ∃ ν : Law T, (∀ t, ν.wt t ≤ C * (base x).wt t) ∧ ∀ t, 0 < ν.wt t → E t) :
    ∃ t, draw x E y = some t ∧ E t := by
  let q : Query X T := ⟨x, { t | E t }⟩
  have he : ∃ ν, Admissible (base q.1) C (fun t => t ∈ q.2) ν := h
  have hk : kernel base C q = some he.choose := by rw [kernel,dite_eq_left he]
  rw [seed,transport_wt] at hy
  obtain ⟨t,ht,hpos⟩ := Law.seed_support (kernel base C) hy hk
  exact ⟨t,ht,he.choose_spec.2 t hpos⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_mass (base : Law T) (C : ℝ) (E : T → Prop)
    (hp : 0 < base.prob E) (hm : 1 ≤ C * base.prob E) :
    ∃ ν : Law T, (∀ t, ν.wt t ≤ C * base.wt t) ∧ ∀ t, 0 < ν.wt t → E t := by
  refine ⟨base.given E hp, fun t => ?_, fun t ht => ?_⟩
  · change (if E t then base.wt t else 0) / base.prob E ≤ C * base.wt t
    rw [div_le_iff₀ hp, mul_right_comm]
    have h : (if E t then base.wt t else 0) ≤ base.wt t := by
      split
      · exact le_rfl
      · exact base.nonneg t
    exact h.trans (le_mul_of_one_le_left (base.nonneg t) hm)
  · by_contra h
    simp [Law.given,h] at ht
end
end Cell
end Path82
end Bounty.Regular82
end SourcePath82Cell
section SourceRoundReplay
namespace Bounty.Regular82.RoundReplay
open Update Path82 Selection
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure State (N : ℕ) (V Z A : Type) where
  labels : Fin N → Z → V
  specs : Fin N → Option A
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Seed (A Z V : Type) := Cell.Seed A (Z → V)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Engine (N B P : ℕ) (X V Z M A : Type) [Fintype Z] where
  G : SimpleGraph V
  x : X → V
  initial : V
  record : Fin N → A → X → ℤ
  plan : M → Option (Plan N B P Z)
  row : M → (Fin N → X → ℤ) → Fin N → X → ℤ
  visit : (i : Fin N) → A → (Fin N → Z → V) → Visit B Z i X
  L : ℕ → (Fin N → Z → V) → Prop
  test : Fin N → Fin N → (Fin N → Z → V) → A → Z → (Z → V) → Prop
  past : ∀ i j w w', (∀ k, k < i → w k = w' k) → test i j w = test i j w'
namespace Engine
variable {N B P : ℕ} {X V Z M A : Type} [Fintype Z]
  (d : Engine N B P X V Z M A)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def counts (u : State N V Z A) (i : Fin N) (a : A) (j : Fin N) : X → ℤ :=
  if j = i then d.record i a else
    ((u.specs j).map (d.record j)).getD 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def start : State N V Z A := ⟨fun _ _ => d.initial, fun _ => none⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def advance (i : Fin N) (u : State N V Z A) (a : A) (t : Z → V) :
    State N V Z A :=
  ⟨Function.update u.labels i t, Function.update u.specs i (some a)⟩
variable [Fintype X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cell (p : Plan N B P Z) (r : X → ℤ) (i : Fin N)
    (a : A) (w : Fin N → Z → V) (t : Z → V) : Prop :=
  let v := d.visit i a w
  let q := p.request d.G d.x w i
  d.L (i.val+1) (Function.update w i t) ∧ records d.G d.x v.owner r v.score t ∧
    matchesWord d.G (fun j => mark d.x w (v.order j)) (v.words d.G d.x w r q p.K) t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def emit (m : M) (i : Fin N) (u : State N V Z A) (a : A)
    (y : Seed A Z V) : Option (Z → V) :=
  (d.plan m).bind fun p =>
    Cell.draw a (d.cell p (d.row m (d.counts u i a) i) i a u.labels) y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def machine : Controller N M A (Seed A Z V) (State N V Z A) (Z → V) where
  start _ := d.start
  emit := d.emit
  advance _ := advance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def replay : Replay N V Z (State N V Z A) M A (Seed A Z V) where
  machine := d.machine
  read := State.labels
  store := fun _ _ _ _ _ => rfl
  test := d.test
  past := d.past
variable {m : M} {ω : Fin N → A × Seed A Z V} {u : State N V Z A}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trace_specs {n : ℕ} (ht : d.machine.trace m ω n = some u) :
    ∀ j : Fin N, j.val < n → u.specs j = some (ω j).1 := by
  induction n generalizing u with
  | zero => exact fun _ hj => (Nat.not_lt_zero _ hj).elim
  | succ n ih =>
    by_cases hn : n < N
    · let i : Fin N := ⟨n,hn⟩
      rw [d.machine.trace_step m ω i] at ht
      cases hu : d.machine.trace m ω n with
      | none =>
        change d.machine.trace m ω i.val = none at hu
        rw [hu] at ht
        contradiction
      | some v =>
        have hv := ih hu
        change d.machine.trace m ω i.val = some v at hu
        rw [hu,Option.bind_some] at ht
        cases he : d.machine.emit m i v (ω i).1 (ω i).2 with
        | none => rw [he] at ht; contradiction
        | some t =>
          rw [he,Option.map_some,Option.some.injEq] at ht
          subst u
          intro j hj
          change Function.update v.specs i (some (ω i).1) j = _
          by_cases hi : j = i
          · subst j; rw [Function.update_self]
          rw [Function.update_of_ne hi]
          exact hv j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun h => hi (Fin.ext h)))
    · simp [Controller.trace, hn] at ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem counts_eq {i : Fin N} (ht : d.machine.trace m ω i.val = some u) :
    ∀ j ≤ i, d.record j (ω j).1 = d.counts u i (ω i).1 j := by
  intro j hj
  rcases hj.eq_or_lt with rfl | hj
  · simp [counts]
  simp [counts,hj.ne,d.trace_specs ht j hj]
variable [Fintype A] [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def seeds (base : Fin N → A → Law (Z → V)) (C : ℝ) :
    Fin N → Law (Seed A Z V) := fun i => Cell.seed (base i) C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounds (spec : Fin N → Law A) (base : Fin N → A → Law (Z → V))
    (ref : Fin N → Z → Law V) {C D b : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hm : ∀ i j : Fin N, i.val < B → i < j → ∀ w a z t,
      (ref i z).prob (fun v => d.test i j w a z (Function.update t z v)) ≤ b)
    (hd : ∀ i : Fin N, i.val < B → ∀ t, ((spec i).bind (base i)).wt t ≤
      D * (Law.product (ref i)).wt t) :
    d.replay.machine.Bounds B d.replay.failure spec (seeds base C) base ref C D b := by
  refine ⟨hC,hD,fun i j hi hij u => hm i j hi hij u.labels,?_,hd⟩
  intro m i _ u a t
  change (Cell.seed (base i) C).prob (fun y => d.emit m i u a y = some t) ≤ _
  unfold emit
  cases he : d.plan m with
  | none =>
    simp only [Option.bind_none, reduceCtorEq]
    simpa [Law.prob, Law.mean_const] using mul_nonneg hC ((base i a).nonneg t)
  | some p =>
    exact Cell.density (base i) hC a (d.cell p (d.row m (d.counts u i a) i) i a u.labels) t
end Engine
end
end Bounty.Regular82.RoundReplay
end SourceRoundReplay
section SourcePath82CellWords
namespace Bounty.Regular82
namespace Path82
namespace Cell
open Selection Update
open scoped Classical
noncomputable section
variable {N B : ℕ} {s : Fin N} {X Z V A : Type}
  [Fintype X] [Fintype Z] [Fintype V] [Fintype A]
  (v : Visit B Z s X) (G : SimpleGraph V) (x : X → V) (w : Fin N → Z → V)
  (r : X → ℤ) (q : Fin N → Z → ℤ) (K : ℝ)
  (L : ℕ → (Fin N → Z → V) → Prop)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def event (t : Z → V) : Prop :=
  L (s.val+1) (Function.update w s t) ∧ records G x v.owner r v.score t ∧
    matchesWord G (fun i => mark x w (v.order i)) (v.words G x w r q K) t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bulk_terminal {base : A → Law (Z → V)} {C : ℝ} (a : A)
    {y : Seed A (Z → V)} (hy : 0 < (seed base C).wt y)
    (kernel_exists : v.ok v.n (v.words G x w r q K) →
      ∃ ν, Admissible (base a) C (event v G x w r q K L) ν) :
    v.Terminal G x w r q K (fun t =>
      draw a (event v G x w r q K L) y = some t ∧
      L (s.val+1) (Function.update w s t)) := by
  intro hu
  obtain ⟨t,ht,hd⟩ := success (x := a) (E := event v G x w r q K L) hy (kernel_exists hu)
  exact ⟨t,⟨ht,hd.1⟩,hd.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_terminal
    (kernel_exists : v.ok v.n (v.words G x w r q K) →
      ∃ ν : Law (Z → V), ∀ t, 0 < ν.wt t → event v G x w r q K L t) :
    v.Terminal G x w r q K (fun t => L (s.val+1) (Function.update w s t)) := by
  intro hu
  obtain ⟨ν,hν⟩ := kernel_exists hu
  have h : 0 < ν.prob (fun _ => True) := by simp [Law.prob,Law.mean_const]
  obtain ⟨t,ht,_⟩ := ν.prob_pos h
  exact ⟨t,hν t ht⟩
end
end Cell
end Path82
end Bounty.Regular82
end SourcePath82CellWords
section SourceRoundReplayOffers
namespace Bounty.Regular82.RoundReplay.Engine
open Selection Path82 Update
open scoped Classical
noncomputable section
variable {N B P : ℕ} {X V Z M A : Type} [Fintype X] [Fintype Z] [Fintype A] [Fintype V]
  (d : Engine N B P X V Z M A)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Available (p : Plan N B P Z) (r : Fin N → X → ℤ) (i : Fin N)
    (w : Fin N → Z → V) (a : A) (base : Law (Z → V)) (C : ℝ) : Prop :=
  let v := d.visit i a w
  let q := p.request d.G d.x w i
  v.Passed p.μ p.δ p.K (r i) ∧
  (v.ok v.n (v.words d.G d.x w (r i) q p.K) →
    ∃ ν : Law (Z → V), (i.val < B → ∀ t, ν.wt t ≤ C * base.wt t) ∧
      ∀ t, 0 < ν.wt t → Cell.event v d.G d.x w (r i) q p.K d.L t)
variable {m : M} {ω : Fin N → A × Seed A Z V} {u : State N V Z A}
  {p : Plan N B P Z} {r : Fin N → X → ℤ}
  {base : Fin N → A → Law (Z → V)} {C : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Agreement (m : M) (ω : Fin N → A × Seed A Z V) (r : Fin N → X → ℤ) : Prop :=
  ∀ i : Fin N, i.val < B → ∀ v : Fin N → X → ℤ,
    (∀ j ≤ i, d.record j (ω j).1 = v j) → r i = d.row m v i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem emit_eq {i : Fin N} (hi : i.val < B)
    (hp : d.plan m = some p) (hr : d.Agreement m ω r)
    (ht : d.machine.trace m ω i.val = some u) :
    d.machine.emit m i u (ω i).1 (ω i).2 =
      Cell.draw (ω i).1
        (Cell.event (d.visit i (ω i).1 u.labels) d.G d.x u.labels (r i)
          (p.request d.G d.x u.labels i) p.K d.L) (ω i).2 := by
  change d.emit m i u (ω i).1 (ω i).2 = _
  rw [emit, hp, Option.bind_some, ← hr i hi _ (d.counts_eq ht)]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bulk_terminal {i : Fin N} (hi : i.val < B)
    (hp : d.plan m = some p) (hr : d.Agreement m ω r)
    (ht : d.machine.trace m ω i.val = some u)
    (hy : 0 < (seeds base C i).wt (ω i).2)
    (hav : d.Available p r i u.labels (ω i).1 (base i (ω i).1) C) :
    (d.visit i (ω i).1 u.labels).Terminal d.G d.x u.labels (r i)
      (p.request d.G d.x u.labels i) p.K (fun t =>
        d.machine.emit m i u (ω i).1 (ω i).2 = some t ∧
        d.L (i.val+1) (Function.update u.labels i t)) := by
  rw [d.emit_eq hi hp hr ht]
  apply Cell.bulk_terminal _ _ _ _ _ _ _ _ _ (base := base i) (C := C) hy
  intro hw
  obtain ⟨ν,hν,hν'⟩ := hav.2 hw
  exact ⟨ν,hν hi,hν'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_terminal {i : Fin N} {w : Fin N → Z → V} {a : A} {μ : Law (Z → V)}
    (hav : d.Available p r i w a μ C) :
    (d.visit i a w).Terminal d.G d.x w (r i) (p.request d.G d.x w i) p.K
      (fun t => d.L (i.val+1) (Function.update w i t)) := by
  apply Cell.tail_terminal
  intro hw
  obtain ⟨ν,_,hν⟩ := hav.2 hw
  exact ⟨ν,hν⟩
variable [Nonempty Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem provides (hp : d.plan m = some p) (hr : d.Agreement m ω r)
    (hy : ∀ i, 0 < (seeds base C i).wt (ω i).2)
    (h0 : d.L 0 d.start.labels)
    (hav : ∀ (i : Fin N) w, d.L i.val w → d.replay.valid B ω i w →
      d.Available p r i w (ω i).1 (base i (ω i).1) C) :
    d.replay.Provides m ω d.G d.x p r d.L := by
  refine ⟨h0,?_,?_⟩
  · intro i hi u ht hl hv hq
    have ha := hav i u.labels hl hv
    exact ha.1.realize hq (d.bulk_terminal hi hp hr ht (hy i) ha)
  · intro i _ w hl hv hq
    have ha := hav i w hl hv
    exact ha.1.realize hq (d.tail_terminal ha)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem equipped {T J : Type} [Fintype J] {color : T → Bool}
    {k g m' E : ℕ} {bank : Control.Bank T J color g m' E}
    {a : J × Control.Variant ↪ V} {full : X → Bool} {D : ℤ} {W : Set V}
    (hp : d.plan m = some p) (hr : d.Agreement m ω r)
    (prof : Profile d.G W k d.x p r d.L bank a full D)
    (hy : ∀ i, 0 < (seeds base C i).wt (ω i).2)
    (h0 : d.L 0 d.start.labels)
    (hav : ∀ (i : Fin N) w, d.L i.val w → d.replay.valid B ω i w →
      d.Available p r i w (ω i).1 (base i (ω i).1) C) :
    d.replay.Equipped m ω d.G W k B :=
  ⟨X,T,J,inferInstance,inferInstance,P,g,m',E,color,d.x,p,r,d.L,bank,a,full,D,
    prof,d.provides hp hr hy h0 hav⟩
end
end Bounty.Regular82.RoundReplay.Engine
end SourceRoundReplayOffers
section SourcePacketRow
namespace Bounty.Regular82.Packet
open scoped Classical BigOperators
open Finset
noncomputable section
variable {P : Type} [Fintype P] {I : P → Type} [∀ i, Fintype (I i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def adm (A : ∀ i, Finset (I i) → Prop) (w : (Σ i, I i) → ℝ) : Prop :=
  ∀ i, ∃ W, A i W ∧ ∀ j, w ⟨i,j⟩ = bit W j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sizes (A : ∀ i, Finset (I i) → Prop) (i : P) (t : ℕ) : Prop := count (A i) t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sigma_card (S : Finset (Σ i, I i)) :
    ∑ i, (univ.filter fun j => (⟨i,j⟩ : Σ i, I i) ∈ S).card = S.card := by
  have he : ∑ x : Σ i, I i, (if x ∈ S then (1 : ℕ) else 0) = S.card := by
    simp
  rw [Fintype.sum_sigma] at he
  simpa only [card_filter] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem combine {A : ∀ i, Finset (I i) → Prop} (b : ∀ i, I i → ℝ)
    (S W : ∀ i, Finset (I i)) (hW : ∀ i, A i (W i))
    (R : Finset P) (z : P → ℕ) (hz : ∀ i ∈ R, sizes A i (z i))
    (hs : (∑ i ∈ R, z i) + (∑ i ∈ univ \ R, (W i).card) = ∑ i, (S i).card)
    {β : ℝ}
    (hc : ∑ i ∈ R, ∑ j, |b i j| ≤ 3 * (β / 8 * ∑ i, ∑ j, |b i j|))
    (hl : ∀ i, loss (b i) (S i) (W i) ≤ β / 8 * ∑ j, |b i j|)
    (hβ : 0 < β) :
    ∃ T : ∀ i, Finset (I i), (∀ i, A i (T i)) ∧
      (∑ i, (T i).card) = (∑ i, (S i).card) ∧
      ∑ i, loss (b i) (S i) (T i) ≤ β / 2 * ∑ i, ∑ j, |b i j| := by
  have he : ∀ i, ∃ T : Finset (I i), A i T ∧
      (i ∈ R → T.card = z i) ∧ (i ∉ R → T = W i) := by
    intro i
    by_cases hi : i ∈ R
    · obtain ⟨T, ht, hcard⟩ := hz i hi
      exact ⟨T, ht, fun _ => hcard, fun h => (h hi).elim⟩
    · exact ⟨W i, hW i, fun h => (hi h).elim, fun _ => rfl⟩
  choose T ht hcard hfix using he
  refine ⟨T, ht, ?_, ?_⟩
  · rw [← sum_sdiff (subset_univ R), add_comm, ← hs]
    exact congrArg₂ (· + ·) (sum_congr rfl hcard) (sum_congr rfl fun i hi =>
      congrArg Finset.card (hfix i (mem_sdiff.mp hi).2))
  · have hbig := sum_le_sum (s := R) (fun i _ => loss_le (b i) (S i) (T i))
    have hsmall : ∑ i ∈ univ \ R, loss (b i) (S i) (T i) ≤
        ∑ i ∈ univ \ R, β / 8 * ∑ j, |b i j| := by
      apply sum_le_sum
      intro i hi
      rw [hfix i (mem_sdiff.mp hi).2]
      exact hl i
    rw [← mul_sum] at hsmall
    have hh : ∑ i ∈ univ \ R, ∑ j, |b i j| ≤ ∑ i, ∑ j, |b i j| :=
      sum_le_univ_sum_of_nonneg (fun i => sum_nonneg fun _ _ => abs_nonneg _)
    rw [← sum_sdiff (subset_univ R)]
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ β/8 by positivity)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem realizes {A : ∀ i, Finset (I i) → Prop} {β : ℝ} (hβ : 0 < β)
    (p r : P → ℕ) {M D K : ℕ} (hD : 0 < D) (hd : ∀ i, Fintype.card (I i) ≤ D)
    (hK : 0 < K) (hk : 1 ≤ (K : ℝ) * (β / 8))
    (hp : ∀ i, 0 < p i ∧ p i ≤ Fintype.card (I i))
    (hr : ∀ i, (r i : ℝ) ≤ β / 8 * p i)
    (hmargin : (K : ℝ) * (quota r M D + (D : ℝ)) ≤ β * Fintype.card (Σ i, I i))
    (hpass : ∀ i, Approx (p i) (r i) (A i)) (hen : Enough (sizes A) M D K) :
    Realizes β (adm A) := by
  intro S b hone hzero
  let X : ∀ i, Finset (I i) := fun i => univ.filter fun j => (⟨i,j⟩ : Σ i, I i) ∈ S
  let B : ∀ i, I i → ℝ := fun i j => b (⟨i,j⟩ : Σ i, I i)
  let H := fun i => Fintype.card (I i)
  let c := fun i => ∑ j, |B i j|
  have hc : ∀ i, 0 ≤ c i := fun i => sum_nonneg fun _ _ => abs_nonneg _
  have hp0 : 0 ≤ ∑ i, c i := sum_nonneg (fun i _ => hc i)
  have hcost : ∑ i, c i ≤ K * (β / 8 * ∑ i, c i) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hp0 hk
  have hx : ∀ i, (X i).card ≤ H i := fun i => card_le_univ _
  have hsum : ∑ i, (X i).card = S.card := sigma_card S
  have hsum' : (∑ i, (H i - (X i).card)) + S.card = Fintype.card (Σ i, I i) := by
    rw [← hsum, ← sum_add_distrib, Fintype.card_sigma]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hx i)
  have ho : K * (quota r M D + D) ≤ ∑ i, (X i).card := by
    rw [hsum]
    exact_mod_cast hmargin.trans hone
  have hz : K * (quota r M D + D) ≤ ∑ i, (H i - (X i).card) := by
    have h' : K * (quota r M D + D) + S.card ≤ Fintype.card (Σ i, I i) := by
      exact_mod_cast le_sub_iff_add_le.mp (hmargin.trans hzero)
    omega
  choose W hW hlow hhigh hl using fun i =>
    weighted_local (hp i).1 (hp i).2 (hr i) (hpass i) (B i) (X i)
  choose lo hlo _hlo hlo' using fun i => approx_count (hpass i) 0 (Nat.zero_le _)
  choose hi hhi hhi' _hhi using fun i => approx_count (hpass i) (H i) le_rfl
  obtain ⟨R, z, hcR, hzR, hsR⟩ := adjust H r (fun i => (X i).card) (fun i => (W i).card)
    lo hi c hc hcost (by positivity) hK hD hd (fun i => ⟨hlow i, hhigh i⟩) hx
    (fun i => ⟨hlo i, by simpa using hlo' i⟩) (fun i => ⟨hhi i, hhi' i⟩)
    (fun i _ h => count_bound h) hen ho hz
  obtain ⟨T, ht, hcard, hbound⟩ := combine B X W hW R z hzR hsR hcR hl hβ
  refine ⟨fun x => bit (T x.1) x.2, fun i => ⟨T i, ht i, fun _ => rfl⟩, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j.2 ∈ T j.1 <;> simp [bit, hj]
  · rw [Fintype.sum_sigma]
    simp only [bit_sum, ← Nat.cast_sum, hcard, hsum]
  · rw [Fintype.sum_sigma, Fintype.sum_sigma]
    refine le_trans ?_ hbound
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases hj : (⟨i,j⟩ : Σ i, I i) ∈ S <;> simp [bit, X, B, hj]
end
end Bounty.Regular82.Packet
end SourcePacketRow
section SourcePacketHistory
namespace Bounty.Regular82.Packet
open scoped Classical BigOperators
open Finset
noncomputable section
open Selection
variable {X Y P : Type} [Fintype X] [Fintype P] {I : P → Type} [∀ i, Fintype (I i)]
variable {n M D K : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def agrees (F : Y → X → Prop) (mark : Fin n → Y) (k : ℕ)
    (w : Fin n → (Σ i, I i) → ℝ) (i : P) (t : I i → X) : Prop :=
  ∀ a : Fin n, a.val < k → ∀ j : I i, w a ⟨i,j⟩ = if F (mark a) (t j) then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ok (F : Y → X → Prop) (mark : Fin n → Y) (μ : ∀ i, Law (I i → X))
    (γ : ℝ) (k : ℕ) (w : Fin n → (Σ i, I i) → ℝ) : Prop :=
  ∀ i, γ ^ k ≤ (μ i).prob (agrees F mark k w i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def available (F : Y → X → Prop) (mark : Fin n → Y) (μ : ∀ i, Law (I i → X))
    (γ : ℝ) (a : Fin n) (w : Fin n → (Σ i, I i) → ℝ)
    (i : P) (T : Finset (I i)) : Prop :=
  γ * (μ i).prob (agrees F mark a.val w i) ≤
    (μ i).prob (fun t => agrees F mark a.val w i t ∧
      ∀ j : I i, F (mark a) (t j) ↔ j ∈ T)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ok_init (F : Y → X → Prop) (mark : Fin n → Y)
    (μ : ∀ i, Law (I i → X)) (γ : ℝ) : ok F mark μ γ 0 0 := by
  intro i
  simp [Law.prob, Law.mean, agrees, Law.total]
variable {F : Y → X → Prop} {mark : Fin n → Y} {μ : ∀ i, Law (I i → X)} {γ β : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ok_extend (hg : 0 ≤ γ) {a : Fin n} {w : Fin n → (Σ i, I i) → ℝ}
    (hw : ok F mark μ γ a.val w) {z : (Σ i, I i) → ℝ}
    (hz : adm (available F mark μ γ a w) z) :
    ok F mark μ γ (a.val + 1) (Function.update w a z) := by
  intro i
  obtain ⟨T, ht, he⟩ := hz i
  rw [pow_succ']
  refine (mul_le_mul_of_nonneg_left (hw i) hg).trans (ht.trans ?_)
  apply Law.prob_mono
  intro t ht b hb j
  by_cases h : b = a
  · subst b
    rw [Function.update_self, he j]
    simp [bit, ht.2 j]
  · have hv : b.val ≠ a.val := fun h' => h (Fin.ext h')
    rw [Function.update_of_ne h]
    exact ht.1 b (by omega) j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Pass (F : Y → X → Prop) (mark : Fin n → Y)
    (μ : ∀ i, Law (I i → X)) (γ β : ℝ) (p r : P → ℕ) (M D K : ℕ) : Prop where
  beta : 0 < β
  gamma : 0 ≤ γ
  maxPos : 0 < D
  lengths : ∀ i, Fintype.card (I i) ≤ D
  copiesPos : 0 < K
  copies : 1 ≤ (K : ℝ) * (β/8)
  priorities : ∀ i, 0 < p i ∧ p i ≤ Fintype.card (I i)
  small : ∀ i, (r i : ℝ) ≤ β/8 * p i
  margin : (K : ℝ) * (quota r M D + (D : ℝ)) ≤ β * Fintype.card (Σ i, I i)
  approx : ∀ (a : Fin n) w, ok F mark μ γ a.val w → ∀ i,
    Approx (p i) (r i) (available F mark μ γ a w i)
  enough : ∀ (a : Fin n) w, ok F mark μ γ a.val w →
    Enough (sizes (available F mark μ γ a w)) M D K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ok_step {p r : P → ℕ} (hp : Pass F mark μ γ β p r M D K)
    (a : Fin n) (w : Fin n → (Σ i, I i) → ℝ) (hw : ok F mark μ γ a.val w) :
    Realizes β (fun z => ok F mark μ γ (a.val+1) (Function.update w a z)) := by
  intro S b hlo hhi
  obtain ⟨z, hz, hrest⟩ := realizes hp.beta p r hp.maxPos hp.lengths hp.copiesPos hp.copies
    hp.priorities hp.small hp.margin (hp.approx a w hw) (hp.enough a w hw) S b hlo hhi
  exact ⟨z, ok_extend hp.gamma hw hz, hrest⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem online_packets {p r : P → ℕ} (hp : Pass F mark μ γ β p r M D K)
    (t : Fin n → (Σ i, I i) → ℝ) (u : Fin n → ℤ)
    (ht : ∀ i j, β ≤ t i j ∧ t i j ≤ 1 - β) (hu : ∀ i, ∑ j, t i j = u i) :
    ∃ w, ok F mark μ γ n w ∧ (∀ i, Binary (w i) ∧ ∑ j, w i j = u i) ∧
      ∀ j, |∑ i, (w i j - t i j)| ≤ budget (Σ i, I i) β :=
  online hp.beta t u ht hu (ok F mark μ γ) (ok_init F mark μ γ) (ok_step hp)
end
end Bounty.Regular82.Packet
end SourcePacketHistory
section SourceParityHistory
namespace Bounty.Regular82
namespace Packet
open Selection Finset
open scoped Classical
noncomputable section
variable {I P X Y : Type} [Fintype X] [Fintype I] [Fintype P] [Fintype Y]
variable {n M : ℕ} {γ : ℝ} (F : Y → X → Prop)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bits (mark : Fin n → Y) (a : Fin n) (b : Fin n → I → Bool) (t : I → X) : Prop :=
  ∀ z : Fin n, z.val < a.val → ∀ j, F (mark z) (t j) ↔ b z j = true
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def offer (μ : Law (I → X)) (γ : ℝ) (C : (I → X) → Prop) (y : Y) (T : Finset I) : Prop :=
  γ * μ.prob C ≤ μ.prob (fun t => C t ∧ ∀ j, F y (t j) ↔ j ∈ T)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def goodBits (μ : Law (I → X)) (γ : ℝ) (C : (I → X) → Prop)
    (p r q M : ℕ) (y : Y) : Prop :=
  Approx p r (offer F μ γ C y) ∧ (Nat.Prime q → q ≤ M →
    ∃ g k, ¬q ∣ g ∧ count (offer F μ γ C y) k ∧ count (offer F μ γ C y) (k+g))
omit [Fintype I] [Fintype X] [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bits_congr {m m' : Fin n → Y} {a : Fin n} (b : Fin n → I → Bool)
    (h : ∀ z, z.val < a.val → m z = m' z) :
    bits F m a b = bits F m' a b := by
  ext t
  unfold bits
  exact forall_congr' fun z => forall_congr' fun hz => by rw [h z hz]
variable {J : P → Type} [∀ i, Fintype (J i)] (μ : ∀ i, Law (J i → X))
    (p r tag : P → ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def failsBits (γ : ℝ) (M : ℕ) (mark : Fin n → Y) (a : Fin n) : Prop :=
  ∃ i, ∃ b : Fin n → J i → Bool, γ^a.val ≤ (μ i).prob (bits F mark a b) ∧
    ¬ goodBits F (μ i) γ (bits F mark a b) (p i) (r i) (tag i) M (mark a)
omit [Fintype Y] [Fintype P] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem encode_history (mark : Fin n → Y) (a : Fin n)
    (w : Fin n → (Σ i, J i) → ℝ) (hg : 0 < γ) (hw : ok F mark μ γ a.val w) (i : P) :
    ∃ b : Fin n → J i → Bool, agrees F mark a.val w i = bits F mark a b := by
  obtain ⟨u, _, hu⟩ := (μ i).prob_pos ((pow_pos hg a.val).trans_le (hw i))
  refine ⟨fun z j => decide (F (mark z) (u j)), ?_⟩
  ext t
  unfold agrees bits
  refine forall_congr' fun z => forall_congr' fun hz => forall_congr' fun j => ?_
  rw [hu z hz j]
  by_cases h : F (mark z) (u j) <;> by_cases h' : F (mark z) (t j) <;> simp [h,h']
omit [Fintype Y] [Fintype P] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tests_of_not_fails (mark : Fin n → Y) (a : Fin n)
    (hg : 0 < γ) (hf : ¬ failsBits F μ p r tag γ M mark a)
    (w : Fin n → (Σ i, J i) → ℝ) (hw : ok F mark μ γ a.val w) (i : P) :
    Approx (p i) (r i) (available F mark μ γ a w i) ∧
      (Nat.Prime (tag i) → tag i ≤ M → ∃ g k, ¬ tag i ∣ g ∧
        count (available F mark μ γ a w i) k ∧ count (available F mark μ γ a w i) (k+g)) := by
  change goodBits F (μ i) γ (agrees F mark a.val w i) (p i) (r i) (tag i) M (mark a)
  obtain ⟨b,hb⟩ := encode_history F μ mark a w hg hw i
  by_contra hn
  exact hf ⟨i,b, hb ▸ hw i, hb ▸ hn⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def testsCost (J : P → Type) [∀ i, Fintype (J i)] (n : ℕ) (e : P → ℝ) : ℝ :=
  ∑ i, (2:ℝ)^(n * Fintype.card (J i)) * e i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem resampled_failure (a : Fin n) (ν : Law Y) (m : Y → Fin n → Y)
    (ha : ∀ y, m y a = y) (hm : ∀ y y' z, z.val < a.val → m y z = m y' z)
    (e : P → ℝ) (he : ∀ i, 0 ≤ e i)
    (hs : ∀ i C, γ^a.val ≤ (μ i).prob C →
      ν.prob (fun y => ¬ goodBits F (μ i) γ C (p i) (r i) (tag i) M y) ≤ e i) :
    ν.prob (fun y => failsBits F μ p r tag γ M (m y) a) ≤ testsCost J n e := by
  let fail := fun (i : P) (b : Fin n → J i → Bool) (y : Y) =>
    γ^a.val ≤ (μ i).prob (bits F (m y) a b) ∧
      ¬ goodBits F (μ i) γ (bits F (m y) a b) (p i) (r i) (tag i) M (m y a)
  have h (i : P) (b : Fin n → J i → Bool) : ν.prob (fail i b) ≤ e i := by
    by_cases hpos : 0 < ν.prob (fail i b)
    · obtain ⟨y,_,hy⟩ := ν.prob_pos hpos
      refine le_trans ?_ (hs i _ hy.1)
      refine ν.prob_mono fun y' h' => ?_
      have hn := h'.2
      rw [ha y', bits_congr F b (hm y' y)] at hn
      exact hn
    · exact (le_of_not_gt hpos).trans (he i)
  refine (ν.prob_exists (fun i y => ∃ b, fail i b y)).trans ?_
  refine sum_le_sum fun i _ => (ν.prob_exists (fail i)).trans ?_
  refine (sum_le_sum (s := univ) (fun b _ => h i b)).trans_eq ?_
  simp [← pow_mul, Nat.mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem failure_at (mark : Fin n → Y) (a : Fin n) (ν : Law Y)
    (e : P → ℝ) (he : ∀ i, 0 ≤ e i)
    (hs : ∀ i C, γ^a.val ≤ (μ i).prob C →
      ν.prob (fun y => ¬ goodBits F (μ i) γ C (p i) (r i) (tag i) M y) ≤ e i) :
    ν.prob (fun y => failsBits F μ p r tag γ M (Function.update mark a y) a) ≤
      testsCost J n e :=
  resampled_failure F μ p r tag a ν _ (fun _ => Function.update_self _ _ _)
    (fun _ _ z hz => by simp [Function.update_of_ne (Fin.ne_of_lt hz)]) e he hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_bound (D : ℕ) (hD : ∀ i, Fintype.card (J i) ≤ D)
    (n : ℕ) (e : P → ℝ) (b : ℝ) (he : ∀ i, 0 ≤ e i) (hb : ∀ i, e i ≤ b) :
    testsCost J n e ≤ (Fintype.card P : ℝ) * (2:ℝ)^(n * D) * b := by
  have h : ∀ i, (2:ℝ)^(n * Fintype.card (J i)) * e i ≤ 2^(n * D) * b := fun i =>
    mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left n (hD i))) (hb i)
      (he i) (by positivity)
  simpa [testsCost, mul_assoc] using sum_le_sum (s := univ) fun i _ => h i
end
end Packet
end Bounty.Regular82
end SourceParityHistory
section SourcePacketGroup
namespace Bounty.Regular82.Packet
open scoped Classical BigOperators
open Finset
noncomputable section
variable {P : Type} [Fintype P] {I : P → Type} [∀ i, Fintype (I i)]
variable {A : ∀ i, Finset (I i) → Prop} {M D K : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Supply (I : P → Type) [∀ i, Fintype (I i)] (r tag : P → ℕ) (M D K : ℕ) : Prop :=
  (M+1)*((M+1)*D) + K * cap M D ≤
    (univ.filter fun i => tag i = 0 ∧ 2*r i < Fintype.card (I i) ∧ 2*r i+1 ≤ M).card ∧
  ∀ q : ℕ, Nat.Prime q → q ≤ M →
    cap M D + K * cap M D ≤ (univ.filter fun i => tag i = q).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem enough_of_types {p r tag : P → ℕ} (hs : Supply I r tag M D K)
    (hap : ∀ i, Approx (p i) (r i) (A i))
    (hmod : ∀ i, Nat.Prime (tag i) → tag i ≤ M →
      ∃ g a, ¬ tag i ∣ g ∧ count (A i) a ∧ count (A i) (a+g)) :
    Enough (sizes A) M D K := by
  constructor
  · refine hs.1.trans (card_le_card ?_)
    intro i hi
    obtain ⟨hi, _, hr, hM⟩ := mem_filter.mp hi
    obtain ⟨a, g, hpos, hle, ha, hg⟩ := short_gap (hap i) hr
    exact mem_filter.mpr ⟨hi, g, hpos, hle.trans hM, a, ha, hg⟩
  · intro d hd hM
    obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have hle := (Nat.le_of_dvd (by omega : 0 < d) hdiv).trans hM
    refine (hs.2 q hq hle).trans (card_le_card ?_)
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    obtain ⟨g, a, hn, ha, hg⟩ := hmod i (by rwa [he]) (by rwa [he])
    rw [he] at hn
    exact mem_filter.mpr ⟨hi, g, ⟨a, ha, hg⟩, fun h => hn (hdiv.trans h)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_tolerance {r : P → ℕ} {ε : ℝ}
    (hr : ∀ i, (r i : ℝ) ≤ ε * Fintype.card (I i)) :
    ((∑ i, r i : ℕ) : ℝ) ≤ ε * Fintype.card (Σ i, I i) := by
  rw [Fintype.card_sigma, Nat.cast_sum, Nat.cast_sum, mul_sum]
  exact sum_le_sum fun i _ => hr i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_length {J : Type} [Fintype J] (d R h a : ℕ) (len : J → ℕ)
    (hh : h ≤ 2*d) (ha : a ∣ R) (hl : ∀ i, len i ∣ R) :
    ∃ (first : ℕ) (copies : J → ℕ), R ≤ first*a ∧ (∀ i, copies i * len i = R) ∧
      first*a + (∑ i, copies i * len i) + R*h = (4*d + 2*(Fintype.card J + 1))*R := by
  let m := 4*d + 2*(Fintype.card J + 1) - Fintype.card J - h
  have hm : 1 ≤ m := by unfold m; omega
  have hsum : m + Fintype.card J + h = 4*d + 2*(Fintype.card J + 1) := by unfold m; omega
  obtain ⟨u, hu⟩ := ha
  have hq : ∀ i, ∃ k, R = len i * k := fun i => hl i
  choose v hv using hq
  have hf : m*u*a = m*R := by rw [hu]; ring
  have hc (i : J) : v i * len i = R := by rw [hv i, mul_comm]
  refine ⟨m*u, v, ?_, hc, ?_⟩
  · rw [hf]
    simpa using Nat.mul_le_mul_right R hm
  · rw [hf, ← hsum]
    simp only [hc, sum_const, card_univ, smul_eq_mul]
    ring
end
end Bounty.Regular82.Packet
end SourcePacketGroup
section SourceParityReplay
namespace Bounty.Regular82
open Selection Finset
open scoped Classical
noncomputable section
namespace Packet
variable {P T V : Type} [Fintype T] [Fintype P] {J : P → Type} [∀ i, Fintype (J i)]
  {F : V → T → Prop} {μ : ∀ i, Law (J i → T)} {p r tag : P → ℕ}
  {n M D K : ℕ} {γ β : ℝ}
omit [Fintype P] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem failsBits_congr {m m' : Fin n → V} {a : Fin n}
    (he : ∀ b : Fin n, b ≤ a → m b = m' b) :
    failsBits F μ p r tag γ M m a ↔ failsBits F μ p r tag γ M m' a := by
  unfold failsBits
  refine exists_congr fun i => exists_congr fun b => ?_
  rw [he a le_rfl, bits_congr F b (a := a) (m := m) (m' := m')
    (fun z hz => he z (Fin.le_of_lt hz))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Sized (J : P → Type) [∀ i, Fintype (J i)] (β : ℝ)
    (p r tag : P → ℕ) (M D K : ℕ) : Prop where
  beta : 0 < β
  maxPos : 0 < D
  lengths : ∀ i, Fintype.card (J i) ≤ D
  copiesPos : 0 < K
  copies : 1 ≤ (K : ℝ) * (β/8)
  priorities : ∀ i, 0 < p i ∧ p i ≤ Fintype.card (J i)
  small : ∀ i, (r i : ℝ) ≤ β/8 * p i
  margin : (K : ℝ) * (quota r M D + (D : ℝ)) ≤ β * Fintype.card (Σ i, J i)
  supply : Supply J r tag M D K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Sized.pass (hs : Sized J β p r tag M D K) (hg : 0 < γ)
    {m : Fin n → V} (ht : ∀ a, ¬failsBits F μ p r tag γ M m a) :
    Pass F m μ γ β p r M D K := by
  have h := fun a => tests_of_not_fails F μ p r tag m a hg (ht a)
  exact ⟨hs.beta, hg.le, hs.maxPos, hs.lengths, hs.copiesPos, hs.copies,
    hs.priorities, hs.small, hs.margin,
    fun a w hw i => (h a w hw i).1, fun a w hw =>
      enough_of_types hs.supply (fun i => (h a w hw i).1) (fun i => (h a w hw i).2)⟩
end Packet
namespace Update
open Packet
variable {N B n : ℕ} {X V Z T P : Type} {O : Finset X} {s : Fin N}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def markTime : Marks B Z O s → ℕ := Sum.elim (fun _ => 0) (fun j => j.1.val.val + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def timeOrder (e : Fin n ≃ Marks B Z O s) : Prop := Monotone (markTime ∘ e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_timeOrder (e : Fin n ≃ Marks B Z O s) :
    ∃ e : Fin n ≃ Marks B Z O s, timeOrder e :=
  ⟨(Tuple.sort (markTime ∘ e)).trans e, Tuple.monotone_sort (markTime ∘ e)⟩
variable [Fintype T] {J : P → Type} [∀ i, Fintype (J i)]
    (F : V → T → Prop) (μ : ∀ i, Law (J i → T)) (p r tag : P → ℕ) (γ : ℝ) (M : ℕ)
    (e : Fin n ≃ Marks B Z O s) (x : X → V)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ownerFailed (j : ↥O) : Prop :=
  failsBits F μ p r tag γ M (fun a => mark x (fun _ _ => x j.val) (e a))
    (e.symm (.inl j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bulkFailed (i : Fin N) (w : Fin N → Z → V) (z : Z) (t : Z → V) : Prop :=
  ∃ hi : i ∈ prior B s, failsBits F μ p r tag γ M
    (fun a => mark x (fun k => if k < i then w k else t) (e a))
    (e.symm (.inr (⟨i,hi⟩,z)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bulkFailed_past (i : Fin N) {w w' : Fin N → Z → V} (hw : ∀ k, k < i → w k = w' k) :
    bulkFailed F μ p r tag γ M e x i w = bulkFailed F μ p r tag γ M e x i w' := by
  funext z t
  have h : (fun k => if k < i then w k else t) = (fun k => if k < i then w' k else t) := by
    funext k
    by_cases hk : k < i <;> simp [hk, hw]
  unfold bulkFailed
  rw [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ownerFailed_iff (he : timeOrder e) (j : ↥O) (w : Fin N → Z → V) :
    ownerFailed F μ p r tag γ M e x j ↔
      failsBits F μ p r tag γ M (fun a => mark x w (e a)) (e.symm (.inl j)) := by
  apply failsBits_congr
  intro b hb
  have ht := he hb
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at ht
  cases h : e b with
  | inl k => rfl
  | inr k => simp [h, markTime] at ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bulkFailed_iff (he : timeOrder e) {i : Fin N} (hi : i ∈ prior B s)
    (w : Fin N → Z → V) (z : Z) (t : Z → V) :
    bulkFailed F μ p r tag γ M e x i w z t ↔
      failsBits F μ p r tag γ M (fun a => mark x (Function.update w i t) (e a))
        (e.symm (.inr (⟨i,hi⟩,z))) := by
  unfold bulkFailed
  rw [exists_prop_of_true hi]
  apply failsBits_congr
  intro b hb
  have ht := he hb
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at ht
  cases h : e b with
  | inl k => rfl
  | inr k =>
    have hle : k.1.val ≤ i := by
      simp [h, markTime] at ht
      exact ht
    rcases hle.eq_or_lt with hki | hki
    · simp [mark, hki]
    · simp [mark, hki, Function.update_of_ne hki.ne]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pass_of_tests [Fintype P] {D K : ℕ} {β : ℝ}
    (he : timeOrder e) (hs : Sized J β p r tag M D K) (hg : 0 < γ)
    (w : Fin N → Z → V) (ho : ∀ j, ¬ownerFailed F μ p r tag γ M e x j)
    (hw : ∀ i : Fin N, i.val < B → i < s → ∀ z, ¬bulkFailed F μ p r tag γ M e x i w z (w i)) :
    Pass F (fun a => mark x w (e a)) μ γ β p r M D K := by
  apply hs.pass hg
  intro a
  obtain ⟨k,rfl⟩ := e.symm.surjective a
  rcases k with j | ⟨i,z⟩
  · exact fun h => ho j ((ownerFailed_iff F μ p r tag γ M e x he j w).mpr h)
  · have h := hw i.val (mem_prior.mp i.property).1 (mem_prior.mp i.property).2 z
    rw [bulkFailed_iff F μ p r tag γ M e x he i.property, Function.update_eq_self] at h
    exact h
variable [Fintype V] [Fintype P] (he : timeOrder e) (ν : Law V)
  (c : P → ℝ) (hc : ∀ i, 0 ≤ c i)
  (hh : ∀ a : Fin n, ∀ i C, γ^a.val ≤ (μ i).prob C →
    ν.prob (fun y => ¬ goodBits F (μ i) γ C (p i) (r i) (tag i) M y) ≤ c i)
include he hc hh in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ownerFailed_marks (j : ↥O) :
    ν.prob (fun y => ownerFailed F μ p r tag γ M e (Function.update x j.val y) j) ≤
      testsCost J n c := by
  let w : Fin N → Z → V := fun _ _ => x j.val
  have hm (y : V) := ownerFailed_iff F μ p r tag γ M e (Function.update x j.val y) he j w
  simp_rw [hm]
  refine resampled_failure F μ p r tag _ ν _ ?_ ?_ c hc (hh _)
  · intro y
    simp [mark]
  · intro y y' a ha
    have hne : e a ≠ Sum.inl j := fun h =>
      (Fin.ne_of_lt ha) (e.apply_eq_iff_eq_symm_apply.mp h)
    cases h : e a with
    | inl k =>
      have hkj : k.val ≠ j.val := fun hv => hne (h.trans (congrArg Sum.inl (Subtype.ext hv)))
      simp [mark, Function.update_of_ne hkj]
    | inr k => rfl
include he hc hh in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bulkFailed_marks {i : Fin N} (hi : i.val < B) (his : i < s)
    (w : Fin N → Z → V) (z : Z) (t : Z → V) :
    ν.prob (fun y => bulkFailed F μ p r tag γ M e x i w z (Function.update t z y)) ≤
      testsCost J n c := by
  have hprior : i ∈ prior B s := mem_prior.mpr ⟨hi,his⟩
  simp_rw [bulkFailed_iff F μ p r tag γ M e x he hprior]
  refine resampled_failure F μ p r tag _ ν _ ?_ ?_ c hc (hh _)
  · intro y
    simp [mark]
  · intro y y' a ha
    have hne : e a ≠ Sum.inr (⟨i,hprior⟩,z) := fun h =>
      (Fin.ne_of_lt ha) (e.apply_eq_iff_eq_symm_apply.mp h)
    cases h : e a with
    | inl k => rfl
    | inr k =>
      by_cases hki : k.1.val = i
      · have hkz : k.2 ≠ z := fun hz =>
          hne (h.trans (congrArg Sum.inr (Prod.ext (Subtype.ext hki) hz)))
        simp [mark, hki, Function.update_of_ne hkz]
      · simp [mark, Function.update_of_ne hki]
end Update
end
end Bounty.Regular82
end SourceParityReplay
section SourcePacketTerminal
namespace Bounty.Regular82.Packet
open scoped Classical BigOperators
open Finset
noncomputable section
open Selection
variable {X Y P : Type} [Fintype X] [Fintype P] {I : P → Type} [∀ i, Fintype (I i)]
variable {n : ℕ} {F : Y → X → Prop} {mark : Fin n → Y}
  {μ : ∀ i, Law (I i → X)} {γ η : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bundle_prob (μ : ∀ i, Law (I i → X)) (E : ∀ i, (I i → X) → Prop) :
    (Law.bundling μ).prob (fun t => ∀ i, E i (fun j => t ⟨i,j⟩)) =
      ∏ i, (μ i).prob (E i) := by
  rw [Law.prob, Law.bundling_mean]
  simp only [Law.prob, Law.mean, Law.product]
  rw [Fintype.prod_sum (fun i t => (μ i).wt t * (if E i t then 1 else 0))]
  apply sum_congr rfl
  intro t _
  rw [prod_mul_distrib]
  by_cases h : ∀ i, E i (t i)
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hh : ¬ (∀ j, E j (t j)) := fun h => hi (h i)
    have hz : (∏ j, if E j (t j) then (1 : ℝ) else 0) = 0 :=
      prod_eq_zero (mem_univ i) (ite_eq_right hi)
    simp [hh, hz]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def matchesRows (F : Y → X → Prop) (mark : Fin n → Y)
    (w : Fin n → (Σ i, I i) → ℝ) (t : (Σ i, I i) → X) : Prop :=
  ∀ a z, w a z = if F (mark a) (t z) then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem terminal_mass {w : Fin n → (Σ i, I i) → ℝ} (hw : ok F mark μ γ n w)
    (hg : 0 ≤ γ) :
    γ ^ (n * Fintype.card P) ≤ (Law.bundling μ).prob (matchesRows F mark w) := by
  have heq : matchesRows F mark w =
      fun t => ∀ i, agrees F mark n w i (fun j => t ⟨i,j⟩) := by
    funext t
    exact propext ⟨fun h i a _ j => h a ⟨i,j⟩,
      fun h a z => h z.1 a a.isLt z.2⟩
  rw [heq, bundle_prob μ (agrees F mark n w), pow_mul]
  simpa using prod_le_prod₀ (s := univ) (f := fun _ : P => γ ^ n)
    (g := fun i => (μ i).prob (agrees F mark n w i))
    (fun _ _ => pow_nonneg hg _) (fun i _ => hw i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem terminal {w : Fin n → (Σ i, I i) → ℝ} (hw : ok F mark μ γ n w)
    (hg : 0 ≤ γ) (hη : 0 < η) (heta : η ≤ γ ^ (n * Fintype.card P))
    (safe : ((Σ i, I i) → X) → Prop)
    (hs : (Law.bundling μ).prob (fun t => ¬ safe t) ≤ η/2) :
    ∃ ν : Law ((Σ i, I i) → X), (∀ t, ν.wt t ≤ 2/η * (Law.bundling μ).wt t) ∧
      ∀ t, 0 < ν.wt t → safe t ∧ ∀ a z, w a z = if F (mark a) (t z) then 1 else 0 := by
  let ν := Law.bundling μ
  let E := matchesRows F mark w
  let B := fun t => ¬safe t
  let J := fun t => E t ∧ ¬ B t
  have hp : η / 2 ≤ ν.prob J := by
    have he : η ≤ ν.prob E := heta.trans (terminal_mass hw hg)
    have hb : ν.prob (fun t => E t ∧ B t) ≤ η/2 :=
      (ν.prob_mono (fun _ h => h.2)).trans hs
    unfold J
    rw [Law.prob_inter_not]
    linarith
  have hp' : 0 < ν.prob J := lt_of_lt_of_le (by positivity) hp
  refine ⟨ν.given J hp', ?_, ?_⟩
  · intro t
    by_cases hj : J t
    · simp only [Law.given, hj, ↓reduceIte]
      change ν.wt t / ν.prob J ≤ 2/η * ν.wt t
      rw [div_eq_mul_inv, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (ν.nonneg _)
      rw [← one_div, div_le_div_iff₀ hp' hη]
      linarith
    · simp only [Law.given, hj, ↓reduceIte, zero_div]
      exact mul_nonneg (by positivity) (ν.nonneg _)
  · intro t ht
    have hj : J t := by
      by_contra hn
      simp [Law.given, hn] at ht
    exact ⟨not_not.mp hj.2, hj.1⟩
end
end Bounty.Regular82.Packet
end SourcePacketTerminal
section SourceMatrixPass
namespace Bounty.Regular82.MatrixPass
open Selection Update Finset
open scoped Classical
noncomputable section
variable {Z T : Type} [Fintype Z] [Fintype T] {β : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relabel_realizes (e : Z ≃ T) {P : (T → ℝ) → Prop} (h : Packet.Realizes β P) :
    Packet.Realizes β (fun v => P (v ∘ e.symm)) := by
  intro S b hl hu
  let R := S.map e.toEmbedding
  have hc : R.card = S.card := card_map e.toEmbedding
  have he := Fintype.card_congr e
  obtain ⟨v,hv,hbin,hsum,hloss⟩ := h R (b ∘ e.symm)
    (by rw [hc, ← he]; exact hl) (by rw [hc, ← he]; exact hu)
  refine ⟨v ∘ e, ?_, fun z => hbin (e z), ?_, ?_⟩
  · simpa [Function.comp_assoc] using hv
  · exact (Equiv.sum_comp e v).trans (hsum.trans (by rw [hc]))
  · have hm (z : Z) : e z ∈ R ↔ z ∈ S := by
      simp [R]
    rw [← Equiv.sum_comp e (fun j => (b ∘ e.symm) j *
      ((if j ∈ R then 1 else 0) - v j)),
      ← Equiv.sum_comp e (fun j => |(b ∘ e.symm) j|)] at hloss
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, hm] using hloss
variable {n N B : ℕ} {s : Fin N} {X V J P : Type}
  [Fintype J] [Fintype P] {I : J → Type} [∀ i, Fintype (I i)]
  {O : Finset X}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def base (e : Z ≃ (Σ i, I i)) (μ : ∀ i, Law (I i → P)) : Law (Z → P) :=
  (Law.bundling μ).relabel e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def visitOn (φ : P → V) (G : SimpleGraph V) (x : X → V) (w : Fin N → Z → V)
    (o : Fin n ≃ Marks B Z O s) (e : Z ≃ (Σ i, I i)) (a : Z → ℤ)
    (μ : ∀ i, Law (I i → P)) (γ : ℝ) : Visit B Z s X where
  owner := O
  n := n
  order := o
  score := a
  ok k u := Packet.ok (fun v j => G.Adj v (φ j))
    (fun i => mark x w (o i)) μ γ k (fun i => u i ∘ e.symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev visit [Fintype V] (G : SimpleGraph V) (x : X → V) (w : Fin N → Z → V)
    (o : Fin n ≃ Marks B Z O s) (e : Z ≃ (Σ i, I i)) (a : Z → ℤ)
    (μ : ∀ i, Law (I i → V)) (γ : ℝ) : Visit B Z s X :=
  visitOn id G x w o e a μ γ
variable {γ : ℝ} {p₀ r₀ : J → ℕ} {M D copies : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pass_step (F : V → P → Prop) (m : Fin n → V)
    (e : Z ≃ (Σ i, I i)) (μ : ∀ i, Law (I i → P))
    (hp : Packet.Pass F m μ γ β p₀ r₀ M D copies)
    (i : Fin n) (u : Fin n → Z → ℝ)
    (hu : Packet.ok F m μ γ i.val (fun j => u j ∘ e.symm)) :
    Packet.Realizes β (fun b => Packet.ok F m μ γ (i.val + 1)
      (fun j => Function.update u i b j ∘ e.symm)) := by
  have h := relabel_realizes e (Packet.ok_step hp i _ hu)
  have he (b : Z → ℝ) :
      (fun j => Function.update u i b j ∘ e.symm) =
      Function.update (fun j => u j ∘ e.symm) i (b ∘ e.symm) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj]
  simp_rw [he]
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem passed (φ : P → V) (G : SimpleGraph V) (x : X → V) (w : Fin N → Z → V)
    (o : Fin n ≃ Marks B Z O s) (e : Z ≃ (Σ i, I i)) (a : Z → ℤ)
    (μ : ∀ i, Law (I i → P)) (r : X → ℤ)
    {p θ m δ K : ℝ}
    (hp : Packet.Pass (fun v j => G.Adj v (φ j)) (fun i => mark x w (o i))
      μ γ β p₀ r₀ M D copies)
    (ho : O.Nonempty) (hθ : 0 ≤ θ) (hm : m = p * Fintype.card Z)
    (hd : δ = θ * Fintype.card Z) (hK : Packet.budget Z β ≤ K)
    (hl : β ≤ p - 5 * θ) (hu : p + 5 * θ ≤ 1 - β)
    (ha : ∀ z, |(∑ u, (a u : ℝ)) / Fintype.card Z - a z| ≤ θ * O.card)
    (hr : ∀ i ∈ O, |(r i : ℝ) - m| ≤ 4 * δ) :
    (visitOn φ G x w o e a μ γ).Passed m δ K r := by
  refine ⟨⟨β,p,θ,hp.beta,hθ,hm,hd,hK,hl,hu,ha,?_⟩,ho,?_,hr⟩
  · exact pass_step _ _ e μ hp
  · exact Packet.ok_init _ _ μ γ
end
end Bounty.Regular82.MatrixPass
end SourceMatrixPass
section SourceMatrixPassCell
namespace Bounty.Regular82.MatrixPass
open Selection Update Path82 Finset
open scoped Classical
noncomputable section
variable {P V Z J : Type} [Fintype P] [Fintype Z] [Fintype J]
  {I : J → Type} [∀ i, Fintype (I i)] {n : ℕ} {γ η C : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sample (φ : P → V) (G : SimpleGraph V) (m : Fin n → V)
    (e : Z ≃ (Σ i, I i)) (μ : ∀ i, Law (I i → P))
    (u : Fin n → Z → ℝ) (safe : (Z → P) → Prop)
    (hg : 0 ≤ γ) (hη : 0 < η) (hm : η ≤ γ ^ (n * Fintype.card J)) (hc : 2/η ≤ C)
    (hs : (base e μ).prob (fun t => ¬safe t) ≤ η/2)
    (hu : Packet.ok (fun v j => G.Adj v (φ j)) m μ γ n (fun i => u i ∘ e.symm)) :
    ∃ ν : Law (Z → P), (∀ t, ν.wt t ≤ C * (base e μ).wt t) ∧
      ∀ t, 0 < ν.wt t → 0 < (base e μ).wt t ∧ safe t ∧ matchesWord G m u (φ ∘ t) := by
  rw [base, Law.prob, Law.relabel_mean] at hs
  obtain ⟨π,hπ,ha⟩ := Packet.terminal hu hg hη hm (fun t => safe (t ∘ e)) hs
  have hd (t : Z → P) : (π.relabel e).wt t ≤ 2/η * (base e μ).wt t :=
    Law.relabel_density e _ _ hπ t
  refine ⟨π.relabel e, fun t => (hd t).trans
    (mul_le_mul_of_nonneg_right hc ((base e μ).nonneg _)), ?_⟩
  intro t ht
  have hp := pos_of_mul_pos_right (ht.trans_le (hd t)) (by positivity)
  obtain ⟨hsafe,hw⟩ := ha (t ∘ e.symm) ht
  refine ⟨hp, by simpa [Function.comp_assoc] using hsafe, ?_⟩
  intro i z
  have hh := hw i (e z)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at hh
  rw [hh]
  by_cases h : G.Adj (m i) (φ (t z)) <;> simp [Control.iv, h]
variable [Fintype V] {X : Type} [Fintype X] {N B : ℕ} {s : Fin N} {O : Finset X}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def baseOn (φ : P → V) (e : Z ≃ (Σ i, I i)) (μ : ∀ i, Law (I i → P)) :
    Law (Z → V) := (base e μ).map (fun t => φ ∘ t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem admissibleOn (φ : P → V) (G : SimpleGraph V) (x : X → V)
    (w : Fin N → Z → V) (o : Fin n ≃ Marks B Z O s)
    (e : Z ≃ (Σ i, I i)) (a : Z → ℤ) (μ : ∀ i, Law (I i → P))
    (r : X → ℤ) (q : Fin N → Z → ℤ) (K : ℝ)
    (L : ℕ → (Fin N → Z → V) → Prop) (safe : (Z → P) → Prop)
    (hg : 0 ≤ γ) (hη : 0 < η) (hm : η ≤ γ ^ (n * Fintype.card J)) (hc : 2/η ≤ C)
    (hs : (base e μ).prob (fun t => ¬safe t) ≤ η/2)
    (hsupp : ∀ t, 0 < (base e μ).wt t → safe t →
      L (s.val+1) (Function.update w s (φ ∘ t)) ∧ records G x O r a (φ ∘ t)) :
    let v := visitOn φ G x w o e a μ γ
    v.ok v.n (v.words G x w r q K) →
      ∃ ν, Cell.Admissible (baseOn φ e μ) C (Cell.event v G x w r q K L) ν := by
  intro v hu
  obtain ⟨π,hπ,ha⟩ := sample φ G (fun i => mark x w (o i)) e μ
    (v.words G x w r q K) safe hg hη hm hc hs hu
  refine ⟨π.map (fun t => φ ∘ t), ?_, ?_⟩
  · exact fun t => Law.prob_density π (base e μ) hπ (fun u => φ ∘ u = t)
  · intro t ht
    obtain ⟨u,hu',rfl⟩ := π.prob_pos (E := fun u => φ ∘ u = t) ht
    obtain ⟨hb,hs',hw⟩ := ha u hu'
    have he := hsupp u hb hs'
    exact ⟨he.1,he.2,hw⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem admissible (G : SimpleGraph V) (x : X → V)
    (w : Fin N → Z → V) (o : Fin n ≃ Marks B Z O s)
    (e : Z ≃ (Σ i, I i)) (a : Z → ℤ) (μ : ∀ i, Law (I i → V))
    (r : X → ℤ) (q : Fin N → Z → ℤ) (K : ℝ)
    (L : ℕ → (Fin N → Z → V) → Prop) (safe : (Z → V) → Prop)
    (hg : 0 ≤ γ) (hη : 0 < η) (hm : η ≤ γ ^ (n * Fintype.card J)) (hc : 2/η ≤ C)
    (hs : (base e μ).prob (fun t => ¬safe t) ≤ η/2)
    (hsupp : ∀ t, 0 < (base e μ).wt t → safe t →
      L (s.val+1) (Function.update w s t) ∧ records G x O r a t) :
    let v := visit G x w o e a μ γ
    v.ok v.n (v.words G x w r q K) →
      ∃ ν, Cell.Admissible (base e μ) C (Cell.event v G x w r q K L) ν := by
  intro v hu
  obtain ⟨π,hπ,ha⟩ := sample id G (fun i => mark x w (o i)) e μ
    (v.words G x w r q K) safe hg hη hm hc hs hu
  refine ⟨π,hπ,?_⟩
  intro t ht
  obtain ⟨hb,hs',hw⟩ := ha t ht
  have he := hsupp t hb hs'
  exact ⟨he.1,he.2,hw⟩
end
end Bounty.Regular82.MatrixPass
end SourceMatrixPassCell
