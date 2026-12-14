import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SieveEstimate
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.WeightedWindow
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SieveModel
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SieveWeights
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.TwinWindows

open Finset Filter

namespace BilateralAnchor

/-- Uniform domination by a translated or reflected log-weighted prime indicator. -/
def atomDominated (H : ℕ) (f : ℤ → ℝ) : Prop :=
  ∃ b σ : ℤ, |b| ≤ (H : ℤ)^30 ∧ (σ = 1 ∨ σ = -1) ∧
    ∀ x, |f x| ≤ w (b+σ*x).toNat

/-- A single exceptional set and a single shift work at every truncation depth. -/
theorem atom_position_ready (C : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ f : ℤ → ℝ, atomDominated H f →
      ∃ S : Finset ℤ, ∃ m : ℤ, (S.card : ℝ) ≤ atomRadius H ∧
        (∀ x, |atomTrim C H f x| ≤ 32 * Real.log H) ∧
        ∀ (n : ℕ) (x : ℤ), |atomDelete S (atomTrim C H f) x| ≤
          960000 * atomWeight (atomRadius H) (atomCut H) n (m+x) := by
  filter_upwards [atom_prime_cut C] with H hcut
  rintro f ⟨b, σ, hb, hσ, hf⟩
  have hσ0 : σ ≠ 0 := by omega
  have hR : 0 ≤ atomRadius H := by unfold atomRadius; positivity
  let S := atomBad (atomDomain C H) b σ (atomRadius H)
  have hxabs (x : ℤ) (hx : x ∈ atomDomain C H) : |x| ≤ ((C : ℤ)+12)*H := by
    rw [abs_le]
    simpa only [atomDomain, mem_Icc, neg_mul] using hx
  refine ⟨S, σ*b, atomBad_card _ _ _ _ hσ0 hR, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ atomDomain C H
    · rw [atomTrim, ite_eq_left hx]
      exact (hf x).trans (hcut b σ x hb hσ (hxabs x hx)).1
    · rw [atomTrim, ite_eq_right hx, abs_zero]
      exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  · intro n x
    have hnn : 0 ≤ 960000 * atomWeight (atomRadius H) (atomCut H) n (σ*b+x) :=
      mul_nonneg (by norm_num) (atomWeight_nonneg _ _ _ _)
    by_cases hs : x ∈ S
    · rw [atomDelete, ite_eq_left hs, abs_zero]
      exact hnn
    rw [atomDelete, ite_eq_right hs, atomTrim]
    by_cases hx : x ∈ atomDomain C H
    · rw [ite_eq_left hx]
      refine (hf x).trans ?_
      by_cases hv : 0 < b+σ*x
      · have ht : atomRadius H < ((b+σ*x : ℤ) : ℝ) :=
          lt_of_not_ge fun h => hs (mem_filter.mpr ⟨hx,hv,h⟩)
        exact (hcut b σ x hb hσ (hxabs x hx)).2 ht n
      · rw [show (b+σ*x).toNat = 0 by omega]
        simpa only [w, Nat.not_prime_zero, ite_false] using hnn
    · rw [ite_eq_right hx, abs_zero]
      exact hnn

end BilateralAnchor

open Finset Filter Topology
namespace BilateralAnchor

private theorem atom_clip_error (H : ℕ) (s t S T U : Finset ℤ) (f g h k : ℤ → ℝ)
    (hs : (S.card:ℝ) ≤ atomRadius H) (ht : (T.card:ℝ) ≤ atomRadius H)
    (hu : (U.card:ℝ) ≤ atomRadius H) (hv : t.card ≤ H)
    (hf : ∀ x, |f x| ≤ 32 * Real.log H) (hg : ∀ x, |g x| ≤ 32 * Real.log H)
    (hh : ∀ x, |h x| ≤ 32 * Real.log H) (hk : ∀ v, |k v| ≤ 120 * Real.log H) :
    |atomBilinear s t f g h k -
      atomBilinear s t (atomDelete S f) (atomDelete T g) (atomDelete U h) k| ≤
      (H:ℝ) * (3 * atomRadius H) * (32 * Real.log H)^3 * (120 * Real.log H) := by
  have hl := Real.log_natCast_nonneg H
  have ha : (S.card:ℝ) + T.card + U.card ≤ 3 * atomRadius H := by linarith
  exact (atom_clip s t S T U f g h k hf hg hh hk).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.mpr hv) ha (by positivity) (by positivity)) (by positivity))
        (by positivity))

/- Uniform step replacement, including independent translates and reflections
of each prime weight. The fixed threshold is chosen before the window size. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem atom_replace (C : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ P : ℕ in atTop, ∀ᶠ H : ℕ in atTop, ∀ (s : Finset ℤ) (l u : ℤ),
      s ⊆ Icc (-(C:ℤ)*H) ((C:ℤ)*H) → Icc l u ⊆ Ioc (H:ℤ) (2*(H:ℤ)) →
      ∀ f g h : ℤ → ℝ, atomDominated H f → atomDominated H g → atomDominated H h →
        |atomBilinear s (Icc l u) f g h
          (fun v => atomStepWeight (atomCut H) v - atomStepWeight P v)| ≤ η * (H:ℝ)^2 := by
  let δ := η / (12 * (960000:ℝ)^3)
  have hδ : 0 < δ := by unfold δ; positivity
  have hK := atomMassConstant_pos C
  let ε := δ^8 / (atomMassConstant C)^7
  have hε : 0 < ε := div_pos (pow_pos hδ _) (pow_pos hK _)
  have hratio : (atomMassConstant C)^7 * ε ≤ δ^8 :=
    (mul_div_cancel₀ _ (pow_pos hK 7).ne').le
  filter_upwards [eventually_gt_atTop (50:ℕ),atom_cube_ready C ε hε] with P hP hc
  filter_upwards [hc,atom_mass_ready C,atom_position_ready C,atom_step_cut,
    atom_small_prime_error.eventually (gt_mem_nhds (half_pos hη)),
    atom_cut_tendsto.eventually (eventually_ge_atTop P),atom_cut_lt_radius,
    eventually_gt_atTop (0:ℕ)] with H hcube hm hp hstep herr hz hr hH
  intro s l u hs ht f g h hf hg hh
  have hz' : 1 < (atomCut H:ℝ) := by exact_mod_cast (by omega : 1 < atomCut H)
  obtain ⟨n,hn⟩ := atomBlock_exists (atomRadius H) (atomCut H) (hz'.trans hr).le hz'
  obtain ⟨S,m,hS,hf₀,hf₁⟩ := hp f hf
  obtain ⟨T,r,hT,hg₀,hg₁⟩ := hp g hg
  obtain ⟨U,q,hU,hh₀,hh₁⟩ := hp h hh
  have hv : Icc l u ⊆ Icc (H:ℤ) (2*(H:ℤ)) := ht.trans Ioc_subset_Icc_self
  rw [atom_restrict C H s _ hs hv]
  have hclip := atom_clip_error H s _ S T U _ _ _ _ hS hT hU (atom_step_card ht)
    hf₀ hg₀ hh₀ (hstep P hP (Nat.cast_le.mpr hz))
  have hmain := atom_box_transfer (atomRadius H) (atomCut H) P n C H l u m r q s hs hv _ _ _
    960000 _ ε δ (by norm_num) (hf₁ n) (hg₁ n) (hh₁ n) (hm n hn) (hcube n hn l u)
    hH hK.le hε.le hδ.le hratio
  have he := (div_lt_iff₀ (by positivity : (0:ℝ) < (H:ℝ)^2)).mp herr
  have he' : 6 * δ * (960000:ℝ)^3 = η/2 := by unfold δ; ring
  rw [he'] at hmain
  have tri (x y : ℝ) : |x| ≤ |x-y| + |y| := by simpa using abs_sub_le x y 0
  exact (tri _ _).trans
    ((add_le_add (hclip.trans he.le) hmain).trans_eq (by ring))

end BilateralAnchor

open Filter Finset

namespace BilateralAnchor

theorem height_tendsto : Tendsto H atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop
    (show (0 : ℝ) < 1 / 10 by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem atom_window_ready : ∀ᶠ N : ℕ in atTop,
    (N : ℤ) ≤ (H N : ℤ)^30 ∧ expCut N = atomCut (H N) ∧
    ∀ M t : ℕ, M ≤ 1100 * H N → t ∈ startBand N → t + M ≤ N := by
  filter_upwards [log_height_lower, twin_size, eventually_ge_atTop 1] with N hlog ht hn
  have hp : 0 < (N : ℝ) := by exact_mod_cast hn
  have hh := hlog.1
  refine ⟨?_, rfl, ?_⟩
  · have h : (N : ℝ) ≤ (H N : ℝ)^30 := by
      apply (Real.log_le_log_iff hp (pow_pos hh 30)).mp
      rw [Real.log_pow]
      norm_num
      linarith [hlog.2.2, Real.log_natCast_nonneg (H N)]
    exact_mod_cast h
  · intro M t hm hs
    by_cases h : M = 0
    · have hu := (mem_Icc.mp hs).2
      omega
    have hi : M-1 ∈ range M := mem_range.mpr (by omega)
    have hu := (mem_Icc.mp (ht.2 M hm t hs (M-1) hi).1).2
    omega

theorem atom_window_range (H M : ℕ) (h : M ≤ 1100 * H) :
    Ico (0 : ℤ) M ⊆ Icc (-(1100 : ℤ)*H) (1100*H) := by
  intro x hx
  rw [mem_Ico] at hx
  rw [mem_Icc]
  omega

theorem atom_window_steps (H : ℕ) :
    Icc ((H : ℤ)+1) (2*H) ⊆ Ioc (H : ℤ) (2*H) := by
  intro x hx
  rw [mem_Icc] at hx
  rw [mem_Ioc]
  omega

end BilateralAnchor

open Finset
namespace BilateralAnchor

noncomputable def atomTwin (N M t P : ℕ) : ℝ :=
  twinSum N M t (fun u => ∑ v ∈ Ioc (H N) (2 * H N),
    roughWeight P v * w u * w (N - u - 6*v) * w (N - u + 6*v))

noncomputable def atomPosition (a σ x : ℤ) : ℝ := w (a+σ*x).toNat

theorem atomTwin_expCut (N M t : ℕ) : atomTwin N M t (expCut N) = twinTotal N M t := rfl

theorem atomTwin_nonneg (N M t P : ℕ) (hP : 3 ≤ P) : 0 ≤ atomTwin N M t P := by
  have hr (u : ℕ) : 0 ≤ ∑ v ∈ Ioc (H N) (2 * H N),
      roughWeight P v * w u * w (N - u - 6*v) * w (N - u + 6*v) :=
    sum_nonneg fun v _ => mul_nonneg (mul_nonneg
      (mul_nonneg (roughWeight_nonneg hP v) (w_nonneg u)) (w_nonneg _)) (w_nonneg _)
  unfold atomTwin twinSum
  exact sum_nonneg fun i _ => add_nonneg (hr (t+i)) (hr (N-(t+i)))

private theorem atomBilinear_nat (M H : ℕ) (f g h k : ℤ → ℝ) :
    atomBilinear (Ico (0:ℤ) M) (Icc ((H:ℤ)+1) (2*(H:ℤ))) f g h k =
      ∑ i ∈ range M, ∑ v ∈ Ioc H (2*H),
        f ((i:ℤ)-6*v) * g ((i:ℤ)+6*v) * h i * k v := by
  symm
  unfold atomBilinear
  refine sum_nbij' (fun i => (i:ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Ico]
    omega
  · intro i hi
    rw [mem_Ico] at hi
    rw [mem_range]
    omega
  · intro i _
    simp
  · intro i hi
    rw [mem_Ico] at hi
    omega
  · intro i _
    refine sum_nbij' (fun v => (v:ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
    · intro v hv
      rw [mem_Ioc] at hv
      rw [mem_Icc]
      omega
    · intro v hv
      rw [mem_Icc] at hv
      rw [mem_Ioc]
      omega
    · intro v _
      simp
    · intro v hv
      rw [mem_Icc] at hv
      omega
    · intro v _
      rfl

/-- The first reflected position exchanges the two wings. Casting at the end
of each affine form preserves the truncated subtraction on the lower wing. -/
theorem atomTwin_eq (N M t P : ℕ) (ht : t+M ≤ N) :
    let s := Ico (0:ℤ) M
    let t' := Icc ((H N:ℤ)+1) (2*(H N:ℤ))
    let f := atomPosition ((N:ℤ)-t) (-1)
    let g := atomPosition t 1
    atomTwin N M t P = atomBilinear s t' f f g (atomStepWeight P) +
      atomBilinear s t' g g f (atomStepWeight P) := by
  dsimp only
  rw [atomTwin, twinSum, atomBilinear_nat, atomBilinear_nat, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have e₁ : ((N:ℤ)-t - ((i:ℤ)-6*v)).toNat = N-(t+i)+6*v := by omega
  have e₂ : ((N:ℤ)-t - ((i:ℤ)+6*v)).toNat = N-(t+i)-6*v := by omega
  have e₃ : ((t:ℤ)+i).toNat = t+i := by omega
  have e₄ : ((N:ℤ)-t - i).toNat = N-(t+i) := by omega
  have e₅ : ((t:ℤ)+((i:ℤ)-6*v)).toNat = N-(N-(t+i))-6*v := by omega
  have e₆ : ((t:ℤ)+((i:ℤ)+6*v)).toNat = N-(N-(t+i))+6*v := by omega
  simp only [atomPosition, atomStepWeight_eq_rough, Nat.floor_natCast, Int.natAbs_natCast,
    neg_one_mul, one_mul, ← sub_eq_add_neg, e₁, e₂, e₃, e₄, e₅, e₆]
  ring

end BilateralAnchor

open Finset Filter Topology
namespace BilateralAnchor

theorem atomBilinear_sub (s t : Finset ℤ) (f g h k k' : ℤ → ℝ) :
    atomBilinear s t f g h (fun v => k v - k' v) =
      atomBilinear s t f g h k - atomBilinear s t f g h k' := by
  simp only [atomBilinear,mul_sub,sum_sub_distrib]

theorem atomPosition_dominated {h : ℕ} {a σ : ℤ} (ha : |a| ≤ (h:ℤ)^30)
    (hσ : σ = 1 ∨ σ = -1) : atomDominated h (atomPosition a σ) :=
  ⟨a,σ,ha,hσ,fun _ => (abs_of_nonneg (w_nonneg _)).le⟩

/-- Replace the growing cutoff simultaneously in both orientations
of any allowed pair of reflected windows. -/
theorem atom_twin_pass (η : ℝ) (hη : 0 < η) :
    ∀ᶠ P : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ M t : ℕ,
      M ≤ 1100 * H N → t ∈ startBand N →
      |twinTotal N M t - atomTwin N M t P| ≤ η * (H N : ℝ)^2 := by
  filter_upwards [atom_replace 1100 (η/2) (half_pos hη)] with P hp
  filter_upwards [atom_window_ready,height_tendsto.eventually hp] with N hN hr
  intro M t hM ht
  have hs := hN.2.2 M t hM ht
  have hf : atomDominated (H N) (atomPosition ((N:ℤ)-t) (-1)) :=
    atomPosition_dominated (le_trans (by rw [abs_le]; constructor <;> omega : |(N:ℤ)-t| ≤ N) hN.1) (Or.inr rfl)
  have hg : atomDominated (H N) (atomPosition t 1) :=
    atomPosition_dominated (le_trans (by rw [abs_le]; constructor <;> omega : |(t:ℤ)| ≤ N) hN.1) (Or.inl rfl)
  have hx := hr _ _ _ (atom_window_range _ _ hM) (atom_window_steps _)
  have h₁ := hx _ _ _ hf hf hg
  have h₂ := hx _ _ _ hg hg hf
  rw [atomBilinear_sub] at h₁ h₂
  rw [← atomTwin_expCut,atomTwin_eq _ _ _ _ hs,atomTwin_eq _ _ _ _ hs,hN.2.1]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end BilateralAnchor

open Filter Finset Topology

namespace BilateralAnchor

/-- Restrict the candidate sets to the start band before taking a diagonal
sequence. The restriction then holds at every selected index. -/
theorem atom_select (h : deficitSequence) (S : ℕ → ℕ → Finset ℕ)
    (hs : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, Even N →
      S k N ⊆ startBand N ∧ δ * N ≤ ((S k N).card : ℝ)) :
    ∃ b t m : ℕ → ℕ, Tendsto b atTop atTop ∧
      (∀ k, Even (b k) ∧ t k ∈ S k (b k) ∧ t k ∈ startBand (b k)) ∧
      Tendsto (fun k => (m k : ℝ) / H (b k)) atTop (𝓝 1000) ∧
      (∀ q : ℕ, 0 < q → ∀ᶠ k in atTop, q ∣ m k) ∧
      (∀ᶠ k in atTop, m k ≤ 1100 * H (b k)) ∧
      Tendsto (fun k => twinTotal (b k) (m k) (t k) / (H (b k) : ℝ)^2) atTop (𝓝 0) := by
  let T (k N : ℕ) := S k N ∩ startBand N
  have hT : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, Even N →
      T k N ⊆ startBand N ∧ δ * N ≤ ((T k N).card : ℝ) := by
    intro k
    obtain ⟨δ, hd, hδ⟩ := hs k
    refine ⟨δ, hd, ?_⟩
    filter_upwards [hδ] with N hN he
    unfold T
    rw [inter_eq_left.mpr (hN he).1]
    exact hN he
  obtain ⟨b, t, m, hb, ht, hm, hdiv, hsmall⟩ := periodic_twin_sequence h T hT
  refine ⟨b, t, m, hb, (fun k => ⟨(ht k).1, mem_inter.mp (ht k).2⟩), hm, hdiv, ?_, hsmall⟩
  filter_upwards [hm.eventually (gt_mem_nhds (by norm_num : (1000 : ℝ) < 1100)),
    (height_tendsto.comp hb).eventually_ge_atTop 1] with k hk hH
  have hp : 0 < (H (b k) : ℝ) := Nat.cast_pos.mpr hH
  exact_mod_cast (div_lt_iff₀ hp).mp hk |>.le

end BilateralAnchor

open Filter Finset Topology
namespace BilateralAnchor

/-- On one and the same sequence of windows, every sufficiently large fixed
prime threshold gives an arbitrarily small two-orientation count. -/
def fixedWindowDeficit (b t m : ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ P : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
    atomTwin (b k) (m k) (t k) P ≤ η * (H (b k):ℝ)^2

theorem fixed_window_deficit (b t m : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (ht : ∀ k, t k ∈ startBand (b k))
    (hm : ∀ᶠ k in atTop, m k ≤ 1100 * H (b k))
    (h : Tendsto (fun k => twinTotal (b k) (m k) (t k) / (H (b k):ℝ)^2) atTop (𝓝 0)) :
    fixedWindowDeficit b t m := by
  intro η he
  filter_upwards [atom_twin_pass _ (half_pos he)] with P hp
  filter_upwards [hb.eventually hp,hm,h.eventually (gt_mem_nhds (half_pos he)),
    (height_tendsto.comp hb).eventually (eventually_gt_atTop 0)] with k hx hM hsmall hh
  have h₀ : 0 < H (b k) := hh
  have hu := (div_lt_iff₀ (by positivity : (0:ℝ) < (H (b k):ℝ)^2)).mp hsmall
  have hl := (abs_le.mp (hx _ _ hM (ht k))).1
  linarith only [hu,hl]

theorem fixed_window_sequence (h : deficitSequence) (S : ℕ → ℕ → Finset ℕ)
    (hs : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, Even N →
      S k N ⊆ startBand N ∧ δ * N ≤ ((S k N).card : ℝ)) :
    ∃ b t m : ℕ → ℕ, Tendsto b atTop atTop ∧
      (∀ k, Even (b k) ∧ t k ∈ S k (b k) ∧ t k ∈ startBand (b k)) ∧
      Tendsto (fun k => (m k : ℝ) / H (b k)) atTop (𝓝 1000) ∧
      (∀ q : ℕ, 0 < q → ∀ᶠ k in atTop, q ∣ m k) ∧ fixedWindowDeficit b t m := by
  obtain ⟨b,t,m,hb,ht,hr,hq,hm,hsmall⟩ := atom_select h S hs
  exact ⟨b,t,m,hb,ht,hr,hq,fixed_window_deficit b t m hb (fun k => (ht k).2.2) hm hsmall⟩

end BilateralAnchor
