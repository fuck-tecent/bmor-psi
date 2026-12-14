import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LocalBilinear

open Filter Finset
namespace BilateralAnchor

noncomputable def reflectedRow (N u : ℕ) : ℝ :=
  ∑ v ∈ Ioc (H N) (2 * H N),
    roughWeight (expCut N) v * w u * w (N - u - 6*v) * w (N - u + 6*v)

theorem reflectedRow_nonneg {N : ℕ} (h : 3 ≤ expCut N) (u : ℕ) : 0 ≤ reflectedRow N u := by
  exact sum_nonneg fun v _ => mul_nonneg (mul_nonneg
    (mul_nonneg (roughWeight_nonneg h v) (w_nonneg u)) (w_nonneg _)) (w_nonneg _)

theorem reflectedRow_transfer (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∑ u ∈ rows N, reflectedRow N u ≤ total N + ε * N * H N := by
  filter_upwards [mixed_pass ε hε] with N hm
  have hb (u : ℕ) (hu : u ≤ N) : |w u| ≤ Real.log N := by
    rw [abs_of_nonneg (w_nonneg _)]
    unfold w
    split
    next hp => exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hu)
    next => exact Real.log_natCast_nonneg N
  have hx := (abs_le.mp (hm w w w hb hb hb).1).1
  have htot : boxSum N w w w w = total N := by
    rw [total_eq]
    unfold boxSum rows
    exact sum_congr rfl (fun _ _ => sum_congr rfl fun _ _ => by ring)
  rw [htot] at hx
  change boxSum N (roughWeight (expCut N)) w w w ≤ _
  linarith only [hx]

theorem short_witness_mass {ε δ X h M A S : ℝ}
    (he : 0 < ε) (hd : 0 < δ) (hX : 0 < X) (hh : 0 < h)
    (hM : 0 ≤ M) (hM' : M ≤ 1100*h)
    (ha : A < 2 * (δ*ε/5000) * X * h) (hs : S * (ε*h^2) ≤ 2*M*A) :
    S < δ * X := by
  have hp : 0 < 2 * (δ*ε/5000) * X * h := by positivity
  have ht := (mul_le_mul_of_nonneg_left ha.le (by positivity : 0 ≤ 2*M)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM' (by norm_num : (0 : ℝ) ≤ 2)) hp.le)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ ε * h^2 by positivity)
  apply lt_of_le_of_lt (hs.trans ht)
  linarith only [show 0 < δ * ε * X * h^2 by positivity]

end BilateralAnchor

open Finset

namespace BilateralAnchor

noncomputable def twinSum (N M t : ℕ) (g : ℕ → ℝ) :=
  ∑ i ∈ range M, (g (t + i) + g (N - (t + i)))

theorem twin_average (N M : ℕ) (S : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (hr : ∀ t ∈ S, ∀ i ∈ range M, t + i ∈ rows N ∧ N - (t + i) ∈ rows N) :
    ∑ t ∈ S, twinSum N M t g ≤ 2 * (M : ℝ) * ∑ u ∈ rows N, g u := by
  have bound (f : ℕ → ℕ) (hf : ∀ t ∈ S, f t ∈ rows N) (hinj : Set.InjOn f ↑S) :
      ∑ t ∈ S, g (f t) ≤ ∑ u ∈ rows N, g u := by
    rw [← sum_image hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => hg u)
    intro u hu
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    exact hf t ht
  unfold twinSum
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ range M, ((∑ u ∈ rows N, g u) + ∑ u ∈ rows N, g u) := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_add_distrib]
      refine add_le_add (bound (fun t => t + i) (fun t ht => (hr t ht i hi).1) ?_)
        (bound (fun t => N - (t + i)) (fun t ht => (hr t ht i hi).2) ?_)
      · intro t _ s _ heq
        exact Nat.add_right_cancel heq
      · intro t ht s hs heq
        have ht' := (mem_Icc.mp (hr t ht i hi).1).2
        have hs' := (mem_Icc.mp (hr s hs i hi).1).2
        change N - (t + i) = N - (s + i) at heq
        omega
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

def startBand (N : ℕ) := Finset.Icc (2*N/5) (9*N/20)

/-- Each start in the band allows a full interval of offsets and its
reflection in the central rows. The inclusive endpoints retain size N/20. -/
theorem twin_size : ∀ᶠ N : ℕ in atTop, N ≤ 20 * (startBand N).card ∧
    ∀ M : ℕ, M ≤ 1100 * H N → ∀ t ∈ startBand N, ∀ i ∈ Finset.range M,
      t+i ∈ rows N ∧ N-(t+i) ∈ rows N := by
  have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 22000, eventually_ge_atTop 30] with N hN hn
  change (22000 : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) at hN
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfloor : (H N : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hlarge : (22000 : ℝ) * H N ≤ N := by
    calc
      _ ≤ (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) :=
        mul_le_mul hN hfloor (by positivity) (by positivity)
      _ = N := by
        rw [← Real.rpow_add hp, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num, Real.rpow_one]
  have hh : 22000 * H N ≤ N := by exact_mod_cast hlarge
  constructor
  · rw [startBand, Nat.card_Icc]
    omega
  · intro M hM t ht i hi
    obtain ⟨ht₁, ht₂⟩ := mem_Icc.mp ht
    have hi' := mem_range.mp hi
    simp only [rows, mem_Icc]
    omega

end BilateralAnchor

open Finset Filter
open scoped Topology

namespace BilateralAnchor

/-- Both orientations are counted on a common window before the step
weight is reduced to a fixed set of primes. -/
noncomputable def twinTotal (N M t : ℕ) := twinSum N M t (reflectedRow N)

theorem select_twin (δ ε : ℝ) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, total N < δ*ε/5000 * N * H N →
      ∀ M : ℕ, M ≤ 1100 * H N → ∀ S ⊆ startBand N,
        δ * N ≤ (S.card : ℝ) → ∃ t ∈ S, twinTotal N M t < ε * (H N : ℝ)^2 := by
  filter_upwards [twin_size, reflectedRow_transfer (δ*ε/5000) (by positivity),
    expCut_three, eventually_height] with N hs ht hR hh
  intro hbad M hM S hS hsize
  by_contra! hn
  have hsum : (S.card : ℝ) * (ε * (H N : ℝ)^2) ≤
      ∑ t ∈ S, twinSum N M t (reflectedRow N) := by
    simpa only [twinTotal,sum_const,nsmul_eq_mul] using sum_le_sum hn
  have hx := hsum.trans (twin_average N M S _ (reflectedRow_nonneg hR)
    (fun t h => hs.2 M hM t (hS h)))
  have ha : (∑ u ∈ rows N, reflectedRow N u) < 2 * (δ*ε/5000) * N * H N := by
    linarith only [ht,hbad]
  have hN : 0 < N := by omega
  exact hsize.not_gt (short_witness_mass he hd (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hh.2.2)
    (Nat.cast_nonneg M) (by exact_mod_cast hM) ha hx)

def deficitSequence : Prop :=
  ∀ c : ℝ, 0 < c → ∀ n : ℕ, ∃ N : ℕ, n ≤ N ∧ Even N ∧ total N < c * N * H N

/-- The tests may depend on the requested accuracy. For each fixed
accuracy they need only hold on a fixed positive fraction of starts. -/
theorem twin_sequence (hdef : deficitSequence)
    (M : ℕ → ℕ) (hM : ∀ᶠ N : ℕ in atTop, M N ≤ 1100 * H N)
    (S : ℕ → ℕ → Finset ℕ)
    (hs : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, Even N →
      S k N ⊆ startBand N ∧ δ * N ≤ ((S k N).card : ℝ)) :
    ∃ b t : ℕ → ℕ, Tendsto b atTop atTop ∧ (∀ k, Even (b k) ∧ t k ∈ S k (b k)) ∧
      Tendsto (fun k => twinTotal (b k) (M (b k)) (t k) / (H (b k) : ℝ)^2) atTop (𝓝 0) := by
  have pick (k : ℕ) : ∃ N t : ℕ, k ≤ N ∧ (Even N ∧ t ∈ S k N) ∧
      0 ≤ twinTotal N (M N) t / (H N : ℝ)^2 ∧
        twinTotal N (M N) t / (H N : ℝ)^2 ≤ 1 / ((k : ℝ)+1) := by
    let ε := 1 / ((k : ℝ)+1)
    have he : 0 < ε := by unfold ε; positivity
    obtain ⟨δ,hd,hS⟩ := hs k
    obtain ⟨n,hn⟩ := eventually_atTop.mp
      ((select_twin δ ε hd he).and (hM.and (hS.and (expCut_three.and eventually_height))))
    obtain ⟨N,hN,hev,hbad⟩ := hdef (δ*ε/5000) (by positivity) (max k n)
    obtain ⟨hsel,hm,ht,hR,hh⟩ := hn N (by omega)
    obtain ⟨hsub,hsize⟩ := ht hev
    obtain ⟨t,ht',htot⟩ := hsel hbad _ hm _ hsub hsize
    have hp : 0 < (H N : ℝ) := Nat.cast_pos.mpr hh.2.2
    refine ⟨N,t,by omega,⟨hev,ht'⟩,?_,(div_le_iff₀ (by positivity : 0 < (H N : ℝ)^2)).mpr htot.le⟩
    unfold twinTotal twinSum
    exact div_nonneg (sum_nonneg fun _ _ => add_nonneg (reflectedRow_nonneg hR _)
      (reflectedRow_nonneg hR _)) (sq_nonneg _)
  choose b t h using pick
  refine ⟨b,t,tendsto_atTop_mono (fun k => (h k).1) tendsto_id,
    fun k => (h k).2.1, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k => (h k).2.2.1) (fun k => (h k).2.2.2)

end BilateralAnchor
