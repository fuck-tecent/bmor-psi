import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.FourierCut
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.PrimeFourier

/- Derived from FixedDiameterClusterPowerExceptions.FourierTransfer in the same project. -/

/-! Applying the prime Fourier estimate to the fixed shifts in a cluster. -/

noncomputable section
namespace FixedCluster
open Finset PrimeMid Filter

def Transfer (X : ℕ) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1,
    ‖ft X (fun k => w k - model (radius X) k) α‖ ≤ (X : ℝ) ^ (39/40 : ℝ)

theorem transfer_eventually (grh : PrimeMid.GRH) : ∀ᶠ X : ℕ in atTop, Transfer X :=
  prime_model_fourier grh

variable {X q t W b L U : ℕ} {E s : Finset ℕ} {M : ℝ}

private def trunc (X k : ℕ) : ℝ :=
  if k ∈ Icc 1 (3*X) then w k - model (radius X) k else 0

private theorem Transfer.trunc_bound (h : Transfer X) :
    FBound ((X:ℝ) ^ (39/40:ℝ)) (trunc X) :=
  fourier_bilinear h

private theorem trunc_eq {k : ℕ} (hk : 0 < k) (hk' : k ≤ 3*X) :
    trunc X k = w k - model (radius X) k :=
  ite_eq_left (mem_Icc.mpr ⟨hk, hk'⟩)

private theorem bilinear_apply {Y : ℕ → ℝ} {T : ℝ} (h : FBound T Y) (t : ℕ)
    (ht : ∀ N ∈ E, ∀ n ∈ s, n+t < N) (g : ℕ → ℝ) :
    |∑ N ∈ E, ∑ n ∈ s, g n * Y (N-n-t)| ≤
      T * Real.sqrt E.card * Real.sqrt (∑ n ∈ s, g n ^ 2) := by
  have hp : Set.InjOn (fun i => i+t) (↑s) := fun _ _ _ _ he => Nat.add_right_cancel he
  simpa only [Nat.sub_sub, id_eq] using
    h E s id (fun n => n+t) (Set.injOn_id _) hp (fun N hN n hn => (ht N hN n hn).le) g

theorem Transfer.periodic (h : Transfer X) (hE : E ⊆ Icc X (2*X))
    (ht : ∀ N ∈ E, ∀ n ∈ s, n+t < N)
    (g f : ℕ → ℝ) (hq : 0 < q) (hf : Function.Periodic f q) (hM : ∀ i, |f i| ≤ M) :
    |∑ N ∈ E, ∑ n ∈ s, g n * f (N-n) * (w (N-n-t) - model (radius X) (N-n-t))| ≤
      (q : ℝ) * M * (X : ℝ) ^ (39/40 : ℝ) * Real.sqrt E.card * Real.sqrt (∑ n ∈ s, g n ^ 2) := by
  have hp : Function.Periodic (fun n => f (n+t)) q := by
    intro n
    change f (n+q+t) = f (n+t)
    rw [Nat.add_right_comm, hf]
  have h' := h.trunc_bound.periodic _ hq hp (fun n => hM (n+t))
  convert bilinear_apply h' t ht g using 2
  refine sum_congr rfl fun N hN => sum_congr rfl fun n hn => ?_
  have h1 := ht N hN n hn
  have h2 := (mem_Icc.mp (hE hN)).2
  simp only [trunc_eq (k := N-n-t) (by omega) (by omega : N-n-t ≤ 3*X),
    show N-n-t+t = N-n by omega, mul_assoc]

theorem Transfer.residue (h : Transfer X) (hE : E ⊆ Icc X (2*X))
    (ht : ∀ N ∈ E, ∀ n ∈ s, n+t < N)
    (g : ℕ → ℝ) (hq : 0 < q) (b : ℕ) :
    |∑ N ∈ E, ∑ n ∈ s, g n * (w (N-n-t) - model (radius X) (N-n-t)) *
       (if (N-n-t) % q = b then 1 else 0)| ≤
      (X : ℝ) ^ (39/40 : ℝ) * Real.sqrt E.card * Real.sqrt (∑ n ∈ s, g n ^ 2) := by
  convert bilinear_apply (h.trunc_bound.residue hq b) t ht g using 2
  refine sum_congr rfl fun N hN => sum_congr rfl fun n hn => ?_
  have h1 := ht N hN n hn
  have h2 := (mem_Icc.mp (hE hN)).2
  simp only [trunc_eq (k := N-n-t) (by omega) (by omega : N-n-t ≤ 3*X),
    mul_ite, mul_one, mul_zero]

theorem Transfer.bilinear (h : Transfer X) (hE : E ⊆ Icc X (2*X))
    (ht : ∀ N ∈ E, ∀ n ∈ s, n+t < N) (g : ℕ → ℝ) :
    |∑ N ∈ E, ∑ n ∈ s, g n * (w (N-n-t) - model (radius X) (N-n-t))| ≤
      (X : ℝ) ^ (39/40 : ℝ) * Real.sqrt E.card * Real.sqrt (∑ n ∈ s, g n ^ 2) := by
  convert bilinear_apply h.trunc_bound t ht g using 2
  refine sum_congr rfl fun N hN => sum_congr rfl fun n hn => ?_
  have h1 := ht N hN n hn
  have h2 := (mem_Icc.mp (hE hN)).2
  rw [trunc_eq (by omega) (by omega : N-n-t ≤ 3*X)]

theorem Transfer.interval (h : Transfer X) (hu : U+t ≤ 3*X) (hW : 0 < W) (b : ℕ)
    (f : ℕ → ℝ) (hq : 0 < q) (hf : Function.Periodic f q) (hM : ∀ i, |f i| ≤ M) :
    |∑ n ∈ (Ioc L U).filter (fun n => n % W=b), f n * (w (n+t) - model (radius X) (n+t))| ≤
      (q : ℝ) * M * (X : ℝ) ^ (39/40 : ℝ) * ((Nat.log 2 (3*X) : ℝ) + 2) := by
  have h' := ((h.trunc_bound.shift t).periodic f hq hf hM).residue hW b
  rw [sum_filter]
  convert h'.interval (L := L) (U := U) (Z := 3*X) (by omega) using 2
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
  simp only [trunc_eq (k := n+t) (by omega) (by omega : n+t ≤ 3*X)]

theorem interval_eventually :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ (39/40 : ℝ) * ((Nat.log 2 (3*X) : ℝ) + 2) ≤
      (X : ℝ) ^ (98/100 : ℝ) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : (0:ℝ) < 1/200 := by norm_num
  have hlog := (isLittleO_log_rpow_atTop hr).bound (show 0 < Real.log 2/4 by positivity)
  have hbig := (tendsto_rpow_atTop hr).eventually (eventually_ge_atTop 4)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog,
    tendsto_natCast_atTop_atTop.eventually hbig, eventually_ge_atTop 3] with X hx hb hX
  have hX' : (3:ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0:ℝ) < X := by linarith
  have hs : Real.log X ≤ Real.log 2 / 4 * (X:ℝ)^(1/200:ℝ) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hX0.le _)] at hx
    exact (le_abs_self _).trans hx
  have hlogX : (Nat.log 2 (3*X) : ℝ) ≤ (X:ℝ)^(1/200:ℝ) / 2 := by
    refine (Real.natLog_le_logb (3*X) 2).trans ?_
    unfold Real.logb
    push_cast
    rw [div_le_iff₀ hl]
    calc
      _ ≤ Real.log ((X:ℝ)^2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by linarith
  calc
    _ ≤ (X : ℝ) ^ (39/40 : ℝ) * (X : ℝ) ^ (1/200 : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [← Real.rpow_add hX0]; norm_num

end FixedCluster
