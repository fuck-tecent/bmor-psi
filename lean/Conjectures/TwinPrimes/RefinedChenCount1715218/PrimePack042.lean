import Conjectures.TwinPrimes.RefinedChenCount1715218.PrimePack041
import Conjectures.TwinPrimes.RefinedChenCount1715218.PrimePack040

section PartPrimeHBRect

noncomputable section
namespace Chen1715.Prime

open Finset Filter ArithmeticFunction
open Goldbach.Dyadic2k.HighModulus

theorem centered_rect {H L P M N q : ℕ} (hLH : L ≤ H)
    {B A : ArithmeticFunction ℝ} (hp : R4Physical H P M N B A)
    (ho : ∀ n, A n ≠ 0 → Odd n) (hprod : ∀ n m, A n ≠ 0 → B m ≠ 0 → m*n < L) :
    centered L q (B*A) = r4Rect (residue q) M N B A q := by
  have hNfour := hp.short
  have hM : 2*M ≤ H := (Nat.mul_le_mul_right M (show 2 ≤ N by omega)).trans
    ((Nat.mul_comm _ _).trans_le hp.upper)
  have hN : 2*N ≤ H := (Nat.mul_le_mul_left _ hp.order).trans hM
  have hs : (Ioc M (2*M)).filter Odd ⊆ Ioc 0 H := by
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hl,hu.trans hM⟩
  have ht : Ioc N (2*N) ⊆ Ioc 0 H := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hl,hu.trans hN⟩
  rw [centered_eq_cutoff]
  have he : (∑ n ∈ Ioc 0 L, (B*A) n * cutoffKernel L q n) =
      ∑ n ∈ Ioc 0 H, (B*A) n * cutoffKernel L q n := by
    apply sum_subset (Ioc_subset_Ioc_right hLH)
    intro n hn hnot
    have hn' : ¬ n < L := fun h => hnot (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, h.le⟩)
    simp [cutoffKernel,hn']
  rw [he, hb_unfold H B A (cutoffKernel L q)
    (fun n hn => by simp [cutoffKernel, not_lt.mpr (hLH.trans hn.le)]), ← sum_subset hs]
  · refine sum_congr rfl fun m hm => ?_
    rw [← sum_subset ht]
    · refine sum_congr rfl fun n _ => ?_
      by_cases ha : A n = 0
      · simp [ha]
      by_cases hb : B m = 0
      · simp [hb]
      have hmn := Nat.odd_mul.mpr ⟨(mem_filter.mp hm).2,ho n ha⟩
      simp [cutoffKernel,r3OddKernel,hprod n m ha hb,hmn]
    · intro n _ hn
      have ha : A n = 0 := by_contra fun h => hn (hp.right n h)
      simp [ha]
  · intro m _ hm
    refine sum_eq_zero fun n _ => ?_
    by_cases hb : B m = 0
    · simp [hb]
    have hmo : ¬ Odd m := fun h => hm (mem_filter.mpr ⟨hp.left m hb,h⟩)
    simp [cutoffKernel,r3OddKernel,Nat.odd_mul,hmo]

theorem group_inside {d H L P : ℕ} {p : Fin d → ℕ × ℕ} {t : Finset (Fin d)} {j : Fin d}
    (hg : R3Grouping582 H P univ p t j) (hH : 1 < H)
    (hcut : (1+r3Rho H (P+2))^(2*(univ : Finset (Fin d)).card) *
      (∏ i ∈ univ, r3Size H (P+2) (p i)) < L)
    (f g : Fin d → ℕ → ℝ) :
    ∀ n m, r3ShortSide H (P+2) p t g n ≠ 0 →
      r3LongSide H (P+2) p univ t f g m ≠ 0 → m*n < L := by
  let s : Finset (Fin d) := univ
  have hs : t ⊆ s := hg.sub
  have ha (i : Fin d) :
      R3Band H (P+2) 1 (r3SBase H (P+2) p i) (r3Smooth H (P+2) (p i).1 (f i)) :=
    r3_smooth_band hH _ _ _
  have hb (i : Fin d) :
      R3Band H (P+2) 1 (r3TBase H (P+2) p i) (r3Rough H (P+2) (p i).2 (g i)) :=
    r3_rough_band hH _ _ _
  have hn := r3_band_prod t (fun i _ => hb i)
  have hm := (r3_band_prod s (fun i _ => ha i)).mul (r3_band_prod (s \ t) (fun i _ => hb i))
  intro n m h₁ h₂
  have hn' := (hn.2 _ h₁).2
  have hm' := (hm.2 _ h₂).2
  have hc : s.card + (s \ t).card + t.card = 2*s.card := by
    rw [Nat.add_assoc,card_sdiff_add_card_eq_card hs,two_mul]
  have hmn : (m:ℝ)*n < L := by
    refine (mul_le_mul hm' hn' (by positivity) ((Nat.cast_nonneg _).trans hm')).trans_lt ?_
    rw [mul_mul_mul_comm, ← pow_add,hc]
    have he := r3_group_product hs (r3SBase H (P+2) p) (r3TBase H (P+2) p)
    unfold r3N₀ r3M₀ at he
    rw [he]
    exact hcut
  exact_mod_cast hmn

 
def TypeII (eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop) : Prop :=
  ∀ J P A : ℕ, ∃ Good : R4Condition, R4Available582 Good ∧
    ∀ᶠ k : ℕ in atTop, ∀ (M N : ℕ) (B F : ℕ → ℝ), R4Physical (2^k) P M N B F →
      Good (2^k) N F → ∀ (Q : Finset ℕ) (c : ℕ → ℝ), eligible k Q c →
      (∀ q ∈ Q, Odd q ∧ (q : ℝ) ≤ ((2^k : ℕ) : ℝ)^(5815/10000 : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (J+1 : ℝ)*(q.divisors.card : ℝ)^J) →
      |weightedError Q c (fun q => r4Rect (residue q) M N B F q)| ≤
        ((2^k : ℕ) : ℝ) / Real.log ((2^k : ℕ) : ℝ)^A

end Chen1715.Prime
end

end PartPrimeHBRect

section PartPrimeSparse

/-!
Sparse changes for the fixed residue -2, adapted from Parts 007–008
of Dyadic2kLitHighModulusGhClosure (Goldbach-Proofs, Apache-2.0).
The two shifted divisor moments use the injections n ↦ n and n ↦ n+2.
-/

noncomputable section
namespace Chen1715.Prime

open Finset Filter
open Goldbach.Dyadic2k.HighModulus
open private Goldbach.Dyadic2k.HighModulus.r3_absMass_divisorPower_totient_sum
  Goldbach.Dyadic2k.HighModulus.r3_sparse_moment Goldbach.Dyadic2k.HighModulus.r3_dom
  from Conjectures.TwinPrimes.RefinedChenCount1715218.MergePack034

theorem fixed_kernel_bound {H n : ℕ} (hH : 0 < H) {S : Finset ℕ} (hs : S ⊆ Ioc 0 H)
    {c : ℕ → ℝ} {J : ℕ} (hc : ∀ r ∈ S, |c r| ≤ (J+1:ℝ) * (r.divisors.card : ℝ)^J) :
    |∑ r ∈ S, c r * hbKernel (residue r) r n| ≤
      (J+1:ℝ) * ((((n+2).divisors.card:ℝ) ^ (J+1)) + (1+Real.log H)^(2*2^J)) := by
  let f (r : ℕ) : ℝ := (r.divisors.card : ℝ)^J
  let U := S.filter fun r => n % r = residue r % r
  have hU : U ⊆ (n+2).divisors := by
    intro r hr
    exact Nat.mem_divisors.mpr ⟨(dvd_shift_iff (mem_Ioc.mp (hs (mem_filter.mp hr).1)).1).mpr
      (mem_filter.mp hr).2, by omega⟩
  have ha : ∑ r ∈ U, f r ≤ ((n+2).divisors.card : ℝ)^(J+1) := by
    calc
      _ ≤ ∑ _ ∈ (n+2).divisors, ((n+2).divisors.card : ℝ)^J := by
        apply (sum_le_sum_of_subset_of_nonneg hU (f := f) (fun _ _ _ => by unfold f; positivity)).trans
        refine sum_le_sum fun r hr => pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by omega : n + 2 ≠ 0)
          (Nat.dvd_of_mem_divisors hr))
      _ = _ := by rw [sum_const, nsmul_eq_mul,pow_succ',mul_comm]
  have hb : ∑ r ∈ S, f r / (r.totient:ℝ) ≤ (1+Real.log H)^(2*2^J) :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold f; positivity)).trans
      (Goldbach.Dyadic2k.HighModulus.r3_absMass_divisorPower_totient_sum hH J)
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r ∈ S, (J+1:ℝ) * ((if n % r = residue r % r then f r else 0) + f r / r.totient) := by
      refine sum_le_sum fun r hr => ?_
      rw [abs_mul]
      have ht : |hbKernel (residue r) r n| ≤
          (if n % r = residue r % r then (1:ℝ) else 0) + (r.totient:ℝ)⁻¹ := by
        unfold hbKernel
        apply (abs_sub _ _).trans
        split_ifs <;> simp [abs_of_nonneg, inv_nonneg]
      apply (mul_le_mul (hc r hr) ht (abs_nonneg _) (by positivity)).trans_eq
      dsimp only [f]
      rw [mul_assoc, mul_add, mul_ite, mul_one, mul_zero, div_eq_mul_inv]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← sum_filter]
      exact mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity)

theorem fixed_sparse_finite {H : ℕ} (hH : 0 < H) {S V : Finset ℕ}
    (hs : S ⊆ Ioc 0 H) (hv : V ⊆ Ico 1 H) (hcap : ∀ n ∈ V, n + 2 ≤ H) {c f : ℕ → ℝ} {J b : ℕ} {M : ℝ}
    (hc : ∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J)
    (hM : 0 ≤ M) (hf : ∀ n ∈ V, |f n| ≤ M*(n.divisors.card:ℝ)^b) :
    |weightedError S c (fun r => ∑ n ∈ V, f n * hbKernel (residue r) r n)| ≤
      4*(J+1:ℝ)*M*Real.sqrt ((V.card:ℝ)*H)*(1+Real.log H)^r3Loss J b := by
  let Z := 1 + Real.log H
  let N := b+(J+1)
  let B := 2*2^J
  let F (n : ℕ) : ℝ := (n.divisors.card:ℝ)^N
  have hz : 1 ≤ Z := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hH))
  have hz₀ := zero_lt_one.trans_le hz
  have hv' (n : ℕ) (hn : n ∈ V) : 1 ≤ n ∧ n < H := mem_Ico.mp (hv hn)
  have hi : Set.InjOn (fun n => n+2) V := by
    intro n hn m hm he
    have := hv' n hn
    have := hv' m hm
    dsimp at he; omega
  have hu := Goldbach.Dyadic2k.HighModulus.r3_sparse_moment hH V id (Set.injOn_id _) (fun n hn => by
    obtain ⟨h,h'⟩ := hv' n hn; exact mem_Ioc.mpr ⟨h,h'.le⟩) N
  have hw := Goldbach.Dyadic2k.HighModulus.r3_sparse_moment hH V (fun n => n+2) hi (fun n hn => by
    obtain ⟨h,h'⟩ := hv' n hn; exact mem_Ioc.mpr ⟨by omega,hcap n hn⟩) N
  have he : weightedError S c (fun r => ∑ n ∈ V, f n * hbKernel (residue r) r n) =
      ∑ n ∈ V, f n * ∑ r ∈ S, c r * hbKernel (residue r) r n := by
    simp only [weightedError,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun n _ => sum_congr rfl fun r _ => by ring
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ V, 2*(J+1:ℝ)*M*Z^B*(F n+F (n+2)) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨h,h'⟩ := hv' n hn
      rw [abs_mul]
      apply (mul_le_mul (hf _ hn) (fixed_kernel_bound hH hs hc) (abs_nonneg _) (by positivity)).trans
      have hh := Goldbach.Dyadic2k.HighModulus.r3_dom (r3_tau_one h) (r3_tau_one (show 0 < n+2 by omega))
        (one_le_pow₀ hz (n := B)) b (J+1)
      change M*(_^b)*((J+1:ℝ)*(_^(J+1) + Z^B)) ≤ _
      dsimp only [F,N]
      linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ M*(J+1:ℝ) by positivity)]
    _ ≤ 2*(J+1:ℝ)*M*Z^B * (Real.sqrt ((V.card:ℝ)*H)*Z^(2^(N*2)) +
          Real.sqrt ((V.card:ℝ)*H)*Z^(2^(N*2))) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hu hw) (by positivity)
    _ = _ := by unfold r3Loss; rw [pow_add]; dsimp only [Z,B,N]; ring

private theorem sparse_power_aux {X L v ε : ℝ} (hx : 0 < X) (hl : 1 ≤ L) (hv : 0 ≤ v)
    (he : 0 < ε) (J D A : ℕ)
    (hc : v ≤ 4 * X / L^((D+A+2)*2)) (hsize : 16*(J+1:ℝ)*2^D / ε ≤ L) :
    4*(J+1:ℝ)*(2*L)*Real.sqrt (v*X)*(1+L)^D ≤ ε * (X / L^A) := by
  have hl₀ := zero_lt_one.trans_le hl
  have hsq : Real.sqrt (v*X) ≤ 2 * X / L^(D+A+2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), div_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_right hc hx.le).trans_eq (by ring)
  have h2 : (1 + L)^D ≤ (2*L)^D := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hk := (div_le_iff₀ he).mp hsize
  calc
    _ ≤ 4*(J+1:ℝ)*(2*L)*(2*X/L^(D+A+2))*(2*L)^D := by gcongr
    _ = (16*(J+1:ℝ)*2^D)*(X/L^(A+1)) := by
      rw [pow_add, mul_pow]; field_simp; ring
    _ ≤ L*ε*(X/L^(A+1)) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

theorem fixed_sparse_saving (A J b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ (S V : Finset ℕ) (c f : ℕ → ℝ),
      S ⊆ Ioc 0 H → V ⊆ Ico 1 H → (∀ n ∈ V, n + 2 ≤ H) →
      (∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J) →
      (∀ n ∈ V, |f n| ≤ (2*Real.log H)*(n.divisors.card:ℝ)^b) →
      (V.card:ℝ) ≤ 4*(H:ℝ)/(Real.log H)^((r3Loss J b+A+2)*2) →
      |weightedError S c (fun r => ∑ n ∈ V, f n * hbKernel (residue r) r n)| ≤
        ε * ((H:ℝ)/Real.log H^A) := by
  have ht := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [eventually_gt_atTop 0, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (16*(J+1:ℝ)*2^r3Loss J b / ε)] with H hH h1 h2 S V c f hs hv hcap hc hf hcard
  have hl : 1 ≤ Real.log H := h1
  exact (fixed_sparse_finite hH hs hv hcap hc (by have := zero_lt_one.trans_le hl; positivity) hf).trans
    (sparse_power_aux (by positivity) hl (by positivity) he J (r3Loss J b) A hcard h2)

end Chen1715.Prime
end

end PartPrimeSparse

section PartPrimeTiles

/-!
The retained boxes discard the rare part and two short boundary intervals.
This is the fixed-residue version of the estimates in
PortWangSieveS1BaseCountLowerPremise/ArithmeticSums and
WeakChenLi2026S1SieveLower/Distribution/Progressions
(Goldbach-Proofs, Apache-2.0).
-/

noncomputable section
namespace Chen1715.Prime

open Finset Filter ArithmeticFunction
open Goldbach.Dyadic2k.HighModulus

variable {α : Type}

def sumCentered (L : ℕ) (f : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ (Ico 1 L).filter Odd, f n * hbKernel (residue q) q n

def RetainedValid (H L P b : ℕ) (B : ArithmeticFunction ℝ) (f : ℕ → ℝ) : Prop :=
  (∀ n ∈ Ico 1 H, |f n| ≤ Real.log H * (n.divisors.card:ℝ)^b) ∧
  ∃ E : Finset ℕ, (E.card:ℝ) ≤ (H:ℝ) / (Real.log H)^P ∧
    ∀ n ∈ Ico 1 L, Odd n → r3Core H P n → (H:ℝ) / (Real.log H)^P < ((L-n:ℕ):ℝ) →
      n ∉ E → f n = B n

def apKeep (H L P d : ℕ) (x : R3Tiles α) : Finset α :=
  x.cells.filter (fun i => (H:ℝ) / (Real.log H)^P ≤ 2*x.base i ∧
    (1+r3Rho H (P+2))^d*x.base i < L)

def apRetained (H L P d : ℕ) (x : R3Tiles α) (n : ℕ) : ℝ :=
  ∑ i ∈ apKeep H L P d x, x.wt i n

theorem ap_retained_mass582 {H L P b d : ℕ} {x : R3Tiles α} {B : ArithmeticFunction ℝ}
    (hc : R3Cover582 H (P+2) b d (Real.log H) B x) {n : ℕ} (hn : n ∈ Ico 1 H) :
    |apRetained H L P d x n| ≤ Real.log H * (n.divisors.card:ℝ)^b := by
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans
      (hc.mass n hn))

theorem ap_kept_valid582 {H L P b d : ℕ} {x : R3Tiles α} {B : ArithmeticFunction ℝ}
    (hLH : L ≤ H) (hc : R3Cover582 H (P+2) b d (Real.log H) B x) (hd : d ≤ 8)
    (hw : ((r3Walls582 H (P+2)).card:ℝ) ≤ (H:ℝ)/(Real.log H)^P)
    (hmesh : (1+r3Rho H (P+2))^8 ≤ 2 ∧
      (1+r3Rho H (P+2))^8 ≤ 1+(Real.log H ^ P)⁻¹) :
    RetainedValid H L P b B (apRetained H L P d x) := by
  refine ⟨fun _ hn => ap_retained_mass582 hc hn,r3Walls582 H (P+2),hw,?_⟩
  intro n hn _ hcore hu hs
  unfold apRetained
  have hnH : n ∈ Ico 1 H := Ico_subset_Ico_right hLH hn
  rw [← hc.agree n hnH hs]
  refine sum_subset (filter_subset _ _) fun i hi hbad => ?_
  by_contra hne
  obtain ⟨ha,hb,hd'⟩ := hc.band i hi n hne
  have ha₀ := zero_lt_one.trans_le ha
  have hl := Real.log_natCast_nonneg H
  have hr : 0 ≤ r3Rho H (P+2) := by unfold r3Rho; positivity
  have hz := pow_le_pow_right₀ (show 1 ≤ 1+r3Rho H (P+2) by linarith) hd
  have hm := hcore.1
  have hnH' := (mem_Ico.mp hnH).2
  rw [Nat.cast_sub (mem_Ico.mp hn).2.le, div_eq_mul_inv] at hu
  refine hbad (mem_filter.mpr ⟨hi,hm.le.trans (hd'.trans
    (mul_le_mul_of_nonneg_right (hz.trans hmesh.1) ha₀.le)),?_⟩)
  calc
    _ ≤ (1+(Real.log H ^ P)⁻¹)*(n:ℝ) := mul_le_mul (hz.trans hmesh.2) hb ha₀.le (by positivity)
    _ = (n:ℝ) + n*(Real.log H ^ P)⁻¹ := by ring
    _ ≤ (n:ℝ) + H*(Real.log H ^ P)⁻¹ := by gcongr
    _ < L := by linarith only [hu]

theorem ap_groupable {H L P d : ℕ} {x : R3Tiles α} (hLH : L ≤ H)
    {i : α} (hi : i ∈ apKeep H L P d x)
    (hn : ∃ n ∈ (Ico 1 L).filter Odd, x.wt i n ≠ 0) :
    i ∈ r3Keep H P d x ∧ ∃ n ∈ (Ico 1 H).filter Odd, x.wt i n ≠ 0 := by
  obtain ⟨hc, hl, hu⟩ := mem_filter.mp hi
  obtain ⟨n, hm, hne⟩ := hn
  refine ⟨mem_filter.mpr ⟨hc, hl, hu.trans_le (Nat.cast_le.mpr hLH)⟩, n, ?_, hne⟩
  exact filter_subset_filter _ (Ico_subset_Ico_right hLH) hm

private theorem bad_card {H L P : ℕ} {V E : Finset ℕ}
    (hLH : L ≤ H) (hv : V ⊆ Ico 1 L) (hH : 1 < H)
    (hr : ((r3Rare H).card:ℝ) ≤ (H:ℝ)/(Real.log H)^P)
    (hE : (E.card:ℝ) ≤ (H:ℝ)/(Real.log H)^P)
    (hbad : ∀ n ∈ V, r3Core H P n → (H:ℝ)/(Real.log H)^P < ((L-n:ℕ):ℝ) → n ∈ E) :
    (V.card:ℝ) ≤ 4*(H:ℝ)/(Real.log H)^P := by
  let U := (H:ℝ)/(Real.log H)^P
  let A := Ioc 0 ⌊U⌋₊
  have hl : 0 < Real.log H := Real.log_pos (by exact_mod_cast hH)
  have hu : 0 ≤ U := by unfold U; positivity
  have ha : (A.card:ℝ) ≤ U := by simpa [A] using Nat.floor_le hu
  have hs : V ⊆ A ∪ (A.image (fun n => L-n)) ∪ r3Rare H ∪ E := by
    intro n hn
    obtain ⟨hn₀,hnL⟩ := mem_Ico.mp (hv hn)
    by_cases h₁ : (n:ℝ) ≤ U
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_Ioc.mpr ⟨hn₀,Nat.le_floor h₁⟩)))
    by_cases h₂ : ((L-n:ℕ):ℝ) ≤ U
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨L-n,mem_Ioc.mpr ⟨by omega,Nat.le_floor h₂⟩,by omega⟩)))
    by_cases h₃ : n ∈ r3Rare H
    · exact mem_union_left _ (mem_union_right _ h₃)
    have hh : U < ((H-n:ℕ):ℝ) := (not_le.mp h₂).trans_le
      (Nat.cast_le.mpr (Nat.sub_le_sub_right hLH n))
    exact mem_union_right _ (hbad n hn ⟨not_le.mp h₁,hh,h₃⟩ (not_le.mp h₂))
  have hb : V.card ≤ A.card+A.card+(r3Rare H).card+E.card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _)) _))
  have hw : (V.card:ℝ) ≤ (A.card:ℝ)+A.card+(r3Rare H).card+E.card := by exact_mod_cast hb
  rw [mul_div_assoc]
  change (V.card:ℝ) ≤ 4*U
  change ((r3Rare H).card:ℝ) ≤ U at hr
  change (E.card:ℝ) ≤ U at hE
  linarith

theorem retained_transfer (Ap J b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ L : ℕ, L < H →
      ∀ (S : Finset ℕ) (c : ℕ → ℝ) (A B : ArithmeticFunction ℝ) (f : ℕ → ℝ),
      S ⊆ Ioc 0 H → (∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J) →
      r3Near H (Real.log H) b A B → RetainedValid H L ((r3Loss J b+Ap+2)*2) b B f →
      |weightedError S c (fun r => centered L r A) - weightedError S c (sumCentered L f)| ≤
        ε * ((H:ℝ)/Real.log H^Ap) := by
  classical
  let P := (r3Loss J b+Ap+2)*2
  filter_upwards [fixed_sparse_saving Ap J b he, r3_rare_card P, eventually_gt_atTop 1]
    with H h hr hH L hLH S c A B f hs hc hn hf
  obtain ⟨hfb,E,hE,hgood⟩ := hf
  let I := (Ico 1 L).filter Odd
  let V := I.filter (fun n => A n ≠ f n)
  have hvi : V ⊆ Ico 1 L := (filter_subset _ _).trans (filter_subset _ _)
  have hcard : (V.card:ℝ) ≤ 4*(H:ℝ) / (Real.log H)^P := by
    refine bad_card hLH.le hvi hH hr hE ?_
    intro n ha hcore hfar
    by_contra he'
    obtain ⟨hi,hne⟩ := mem_filter.mp ha
    obtain ⟨hi,ho⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    exact hne (((hn.2 n (mem_Ioc.mpr ⟨h₁,h₂.le.trans hLH.le⟩)).2.2 hcore.2.2).trans
      (hgood n hi ho hcore hfar he').symm)
  let g (n : ℕ) := A n - f n
  have hg (n : ℕ) (ha : n ∈ V) : |g n| ≤ (2*Real.log H)*(n.divisors.card:ℝ)^b := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hvi ha)
    exact (abs_sub _ _).trans ((add_le_add (hn.2 n (mem_Ioc.mpr ⟨h₁,h₂.le.trans hLH.le⟩)).1
      (hfb n (mem_Ico.mpr ⟨h₁,h₂.trans_le hLH.le⟩))).trans_eq (by ring))
  have hw : weightedError S c (fun r => centered L r A) - weightedError S c (sumCentered L f) =
      weightedError S c (fun r => ∑ n ∈ V, g n * hbKernel (residue r) r n) := by
    unfold weightedError
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    dsimp only [centered,sumCentered]
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    simp only [← sub_mul]
    exact (sum_subset (show V ⊆ I from filter_subset _ _) (fun n hi hv' => by
      have he' : A n = f n := by by_contra hne; exact hv' (mem_filter.mpr ⟨hi,hne⟩)
      simp [he'])).symm
  rw [hw]
  exact h S V c g hs (hvi.trans (Ico_subset_Ico_right hLH.le))
    (fun n hn => by have hh := (mem_Ico.mp (hvi hn)).2; omega) hc hg hcard

end Chen1715.Prime
end

end PartPrimeTiles

section PartPrimeHBShort

noncomputable section
namespace Chen1715.Prime

open Finset Filter ArithmeticFunction
open Goldbach.Dyadic2k.HighModulus

def ModulusBound (H J : ℕ) (Q : Finset ℕ) (c : ℕ → ℝ) : Prop :=
  (∀ q ∈ Q, Odd q ∧ (q : ℝ) ≤ (H : ℝ)^(5815/10000 : ℝ)) ∧
  (∀ q ∈ Q, |c q| ≤ (J+1 : ℝ)*(q.divisors.card : ℝ)^J)

def signedCentered (L : ℕ) (Q : Finset ℕ) (c : ℕ → ℝ) (F : ArithmeticFunction ℝ) : ℝ :=
  weightedError Q c (fun q => centered L q F)

theorem signedCentered_add (L : ℕ) (Q : Finset ℕ) (c : ℕ → ℝ) (F G : ArithmeticFunction ℝ) :
    signedCentered L Q c (F+G) = signedCentered L Q c F + signedCentered L Q c G := by
  simp only [signedCentered, weightedError, centered, add_apply, add_mul, mul_add, sum_add_distrib]

theorem signedCentered_congr {H L : ℕ} {Q : Finset ℕ} {c : ℕ → ℝ}
    {F G : ArithmeticFunction ℝ} (hLH : L ≤ H) (he : R4Eq H F G) :
    signedCentered L Q c F = signedCentered L Q c G := by
  unfold signedCentered weightedError centered
  refine sum_congr rfl fun q _ => congrArg (c q * ·) ?_
  refine sum_congr rfl fun n hn => congrArg (· * _) ?_
  obtain ⟨hn₀, hnL⟩ := mem_Ico.mp (mem_filter.mp hn).1
  exact he _ (mem_Ioc.mpr ⟨hn₀, hnL.le.trans hLH⟩)

private theorem separated_cell {H L P d : ℕ} (hLH : L ≤ H) (hH : 1 < H)
    (hLog : 1 ≤ Real.log H) (hTwo : 2 ∈ r3Primes H)
    (Good : R4Condition) {Q : Finset ℕ} {c : ℕ → ℝ} {C : ℝ}
    (hb : ∀ M N : ℕ, ∀ B F : ℕ → ℝ, R4Physical H P M N B F →
      Good H N F → |weightedError Q c (fun q => r4Rect (residue q) M N B F q)| ≤ C)
    {p : Fin d → ℕ × ℕ} {t : Finset (Fin d)} {j : Fin d}
    (hg : R3Grouping582 H P univ p t j)
    (hgood : ∀ g : Fin d → ℕ → ℝ, (∀ i, R4Kind (g i)) →
      Good H (r3N H P p t) (r3ShortSide H (P+2) p t g))
    (hcut : (1+r3Rho H (P+2))^(2*(univ : Finset (Fin d)).card) *
      (∏ i ∈ univ, r3Size H (P+2) (p i)) < L)
    {w : (ℕ → ℝ) → Fin d → ℕ → ℝ}
    (hw : ∀ {f}, R4Kind f → ∀ i, R4Kind (w f i))
    {F : ArithmeticFunction ℝ}
    (he : R4Eq H F
      (r4Terms H (P+2) p (w r3Log) (w r3U) + r4Terms H (P+2) p (w r3U) (w r3Log))) :
    |signedCentered L Q c F| ≤ 2*C := by
  have hrow (f g : Fin d → ℕ → ℝ) (hf : ∀ i, R4Kind (f i)) (h' : ∀ i, R4Kind (g i)) :
      |signedCentered L Q c
        (r3LongSide H (P+2) p univ t f g * r3ShortSide H (P+2) p t g)| ≤ C := by
    have hp := hg.physical hH hLog hf h'
    have hi := group_inside hg hH hcut f g
    have ho : ∀ n, r3ShortSide H (P+2) p t g n ≠ 0 → Odd n :=
      fun n hn => r4_short_odd hTwo _ _ _ _ hn
    have hh := hb _ _ _ _ hp (hgood g h')
    unfold signedCentered
    simp_rw [centered_rect hLH hp ho hi]
    exact hh
  have hl := hw (f := r3Log) (.inr (.inr rfl))
  have hu := hw (f := r3U) (.inl rfl)
  unfold r4Terms at he
  rw [r3_group_eq hg.sub,r3_group_eq hg.sub] at he
  rw [signedCentered_congr hLH he, signedCentered_add]
  exact (abs_add_le _ _).trans ((add_le_add (hrow _ _ hl hu) (hrow _ _ hu hl)).trans_eq (by ring))

def TileSaving {α : Type} (eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop)
    (d : ℕ) (X : ℕ → ℕ → R3Tiles α) : Prop :=
  ∀ J P A : ℕ, ∀ᶠ k : ℕ in atTop,
    let H := (2 : ℕ)^k
    let x := X H (P+2)
    ∀ L : ℕ, L ≤ H → ∀ i ∈ apKeep H L P d x, ∀ (Q : Finset ℕ) (c : ℕ → ℝ),
      eligible k Q c → ModulusBound H J Q c →
      |signedCentered L Q c (x.wt i)| ≤ 2*((H : ℝ) / Real.log H ^ A)

theorem twoTileSaving {eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop} (h : TypeII eligible) :
    TileSaving eligible 4 r3TwoTiles582 := by
  intro J P A
  obtain ⟨Good,hgood,hII⟩ := h J P A
  have hk : Tendsto (fun k : ℕ => (2 : ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)
  filter_upwards [hII, hk.eventually hgood, hk.eventually (r3_two_grouping582 P),
    hk.eventually r4_two_mem, hk.eventually_gt_atTop 1, hl.eventually_ge_atTop 1]
    with k hb hg hgroup hTwo hH hLog
  dsimp only
  intro L hLH i hi Q c hEligible hBound
  have hnonneg : 0 ≤ (2 * (((2^k:ℕ):ℝ) / Real.log ((2^k:ℕ):ℝ)^A)) := by
    have hlog' : 1 ≤ Real.log ((2^k:ℕ):ℝ) := hLog
    positivity
  by_cases hne : ∃ n ∈ (Ico 1 L).filter Odd, (r3TwoTiles582 (2^k) (P+2)).wt i n ≠ 0
  · obtain ⟨hi',hn'⟩ := ap_groupable hLH hi hne
    obtain ⟨t,j,ht⟩ := hgroup i hi' hn'
    have hbase : (∏ a, r3Size (2^k) (P+2) (r3TwoKeys i a)) =
        (r3TwoTiles582 (2^k) (P+2)).base i := by
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]; rfl
    refine separated_cell hLH hH hLog hTwo Good
      (fun M N B F hp hs => hb M N B F hp hs Q c hEligible hBound.1 hBound.2)
      ht (fun g hg' => hg _ P _ _ _ ht g hg') ?_
      (fun h => r4_kind₂ h) (r4_two_sep582 hH (mem_filter.mp hi).1)
    rw [hbase, card_univ, Fintype.card_fin]
    exact (mem_filter.mp hi).2.2
  · push Not at hne
    have hz (q : ℕ) : centered L q ((r3TwoTiles582 (2^k) (P+2)).wt i) = 0 :=
      sum_eq_zero fun n hn => by rw [hne n hn, zero_mul]
    simpa only [signedCentered, weightedError, hz, mul_zero, sum_const_zero, abs_zero] using hnonneg

theorem fourTileSaving {eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop} (h : TypeII eligible) :
    TileSaving eligible 8 r3FourTiles582 := by
  intro J P A
  obtain ⟨Good,hgood,hII⟩ := h J P A
  have hk : Tendsto (fun k : ℕ => (2 : ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)
  filter_upwards [hII, hk.eventually hgood, hk.eventually (r3_four_grouping582 P),
    hk.eventually r4_two_mem, hk.eventually_gt_atTop 1, hl.eventually_ge_atTop 1]
    with k hb hg hgroup hTwo hH hLog
  dsimp only
  intro L hLH i hi Q c hEligible hBound
  have hnonneg : 0 ≤ (2 * (((2^k:ℕ):ℝ) / Real.log ((2^k:ℕ):ℝ)^A)) := by
    have hlog' : 1 ≤ Real.log ((2^k:ℕ):ℝ) := hLog
    positivity
  by_cases hne : ∃ n ∈ (Ico 1 L).filter Odd, (r3FourTiles582 (2^k) (P+2)).wt i n ≠ 0
  · obtain ⟨hi',hn'⟩ := ap_groupable hLH hi hne
    obtain ⟨t,j,ht⟩ := hgroup i hi' hn'
    have hbase : (∏ a, r3Size (2^k) (P+2) (r3FourKeys i a)) =
        (r3FourTiles582 (2^k) (P+2)).base i := by
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      rw [← mul_assoc]; rfl
    refine separated_cell hLH hH hLog hTwo Good
      (fun M N B F hp hs => hb M N B F hp hs Q c hEligible hBound.1 hBound.2)
      ht (fun g hg' => hg _ P _ _ _ ht g hg') ?_
      (fun h => r4_kind₄ h) (r4_four_sep582 hH (mem_filter.mp hi).1)
    rw [hbase, card_univ, Fintype.card_fin]
    exact (mem_filter.mp hi).2.2
  · push Not at hne
    have hz (q : ℕ) : centered L q ((r3FourTiles582 (2^k) (P+2)).wt i) = 0 :=
      sum_eq_zero fun n hn => by rw [hne n hn, zero_mul]
    simpa only [signedCentered, weightedError, hz, mul_zero, sum_const_zero, abs_zero] using hnonneg

end Chen1715.Prime
end

end PartPrimeHBShort

section PartPrimeHBAssembly

noncomputable section
namespace Chen1715.Prime

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.zeta
open Goldbach.Dyadic2k.HighModulus

def SourceSaving (eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop)
    (F : ℕ → ArithmeticFunction ℝ) : Prop :=
  ∀ (A J : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ k : ℕ in atTop,
    let H := (2 : ℕ)^k
    ∀ L : ℕ, L < H → ∀ (Q : Finset ℕ) (c : ℕ → ℝ),
      eligible k Q c → ModulusBound H J Q c →
      |signedCentered L Q c (F H)| ≤ ε * ((H : ℝ) / Real.log H^A)

theorem SourceSaving.add {eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop}
    {F G : ℕ → ArithmeticFunction ℝ} (hF : SourceSaving eligible F)
    (hG : SourceSaving eligible G) : SourceSaving eligible (fun H => F H + G H) := by
  intro Ap J ε hε
  filter_upwards [hF Ap J _ (half_pos hε), hG Ap J _ (half_pos hε)] with k hF hG
  dsimp only
  intro L hL Q c he hb
  rw [signedCentered_add]
  exact (abs_add_le _ _).trans
    ((add_le_add (hF L hL Q c he hb) (hG L hL Q c he hb)).trans_eq (by ring))

theorem SourceSaving.sub {eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop}
    {F G : ℕ → ArithmeticFunction ℝ} (hF : SourceSaving eligible F)
    (hG : SourceSaving eligible G) : SourceSaving eligible (fun H => F H - G H) := by
  intro Ap J ε hε
  filter_upwards [hF Ap J _ (half_pos hε), hG Ap J _ (half_pos hε)] with k hF hG
  dsimp only
  intro L hL Q c he hb
  have hs : signedCentered L Q c (F (2^k)-G (2^k)) =
      signedCentered L Q c (F (2^k)) - signedCentered L Q c (G (2^k)) := by
    simp only [signedCentered, weightedError, centered, sub_apply, sub_mul, mul_sub, sum_sub_distrib]
  rw [hs]
  exact (abs_sub _ _).trans
    ((add_le_add (hF L hL Q c he hb) (hG L hL Q c he hb)).trans_eq (by ring))

theorem SourceSaving.congr {eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop}
    {F G : ℕ → ArithmeticFunction ℝ} (hF : SourceSaving eligible F)
    (h : ∀ H, R4Eq H (F H) (G H)) : SourceSaving eligible G := by
  intro Ap J ε hε
  filter_upwards [hF Ap J ε hε] with k hF
  dsimp only
  intro L hL Q c he hb
  rw [← signedCentered_congr hL.le (h (2^k))]
  exact hF L hL Q c he hb

private theorem retained_sum {ι : Type} {H L P d : ℕ} {x : R3Tiles ι} {Q : Finset ℕ}
    {c : ℕ → ℝ} {C : ℝ}
    (h : ∀ i ∈ apKeep H L P d x, |signedCentered L Q c (x.wt i)| ≤ C) :
    |weightedError Q c (sumCentered L (apRetained H L P d x))| ≤ ((apKeep H L P d x).card:ℝ)*C := by
  have he : weightedError Q c (sumCentered L (apRetained H L P d x)) =
      ∑ i ∈ apKeep H L P d x, signedCentered L Q c (x.wt i) := by
    have hf (q : ℕ) : sumCentered L (apRetained H L P d x) q =
        ∑ i ∈ apKeep H L P d x, centered L q (x.wt i) := by
      simp only [sumCentered, apRetained, centered, sum_mul]
      rw [sum_comm]
    simp only [weightedError, signedCentered, hf, mul_sum]
    rw [sum_comm]
  rw [he]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem shortSaving_of_tiles {ι : Type} {eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop}
    {b d : ℕ} {F B : ℕ → ArithmeticFunction ℝ} {X : ℕ → ℕ → R3Tiles ι}
    (hNear : ∀ {H : ℕ}, 0 < H → r3Near H (Real.log H) b (F H) (B H))
    (hd : d ≤ 8)
    (hCover : ∀ {H : ℕ}, 1 < H → ∀ W : ℕ, R3Cover582 H W b d (Real.log H) (B H) (X H W))
    (hCount : ∀ H W : ℕ, (X H W).cells.card ≤ (r3Count H W)^d)
    (hTile : TileSaving eligible d X) :
    SourceSaving eligible F := by
  intro Ap J ε hε
  let P := (r3Loss J b+Ap+2)*2
  let A := (P+2+2)*d
  have hk : Tendsto (fun k : ℕ => (2 : ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)
  filter_upwards [hTile J P (A+Ap+1), hk.eventually (retained_transfer Ap J b (half_pos hε)),
    hk.eventually (r3_grid_width P), hk.eventually (r3_walls_card582 P), hk.eventually_gt_atTop 1,
    hl.eventually_ge_atTop 3, hl.eventually_ge_atTop (4/ε)] with k htile htransfer hwidth hwall hH hlog hsize
  let H := (2 : ℕ)^k
  let W := Real.log H
  let x := X H (P+2)
  dsimp only
  intro L hL Q c he hb
  have hW : 3 ≤ W := hlog
  have hW₀ : 0 < W := by linarith
  have hS : Q ⊆ Ioc 0 H := by
    intro q hq
    have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH.le
    have hcap := (hb.1 q hq).2.trans
      ((Real.rpow_le_rpow_of_exponent_le hH' (by norm_num : (5815/10000 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _))
    exact mem_Ioc.mpr ⟨(hb.1 q hq).1.pos, by exact_mod_cast hcap⟩
  have hvalid := ap_kept_valid582 hL.le (hCover hH (P+2)) hd hwall hwidth
  have htr := htransfer L hL Q c (F H) (B H) (apRetained H L P d x)
    hS hb.2 (hNear (by omega : 0 < H)) hvalid
  have hcard : ((apKeep H L P d x).card : ℝ) ≤ W^A := by
    have h₁ : (apKeep H L P d x).card ≤ r3Count H (P+2)^d :=
      (card_filter_le _ _).trans (hCount _ _)
    have h₂ : ((apKeep H L P d x).card : ℝ) ≤ (r3Count H (P+2) : ℝ)^d := by exact_mod_cast h₁
    exact h₂.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (r3_count_le hW (P+2)) d).trans_eq
      (pow_mul W (P+2+2) d).symm)
  have ht : |weightedError Q c (sumCentered L (apRetained H L P d x))| ≤
      (ε/2) * ((H : ℝ) / W^Ap) := by
    refine (retained_sum (fun i hi => htile L hL.le i hi Q c he hb)).trans ?_
    calc
      _ ≤ W^A * (2*((H : ℝ) / W^(A+Ap+1))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 / W) * ((H : ℝ) / W^Ap) := by
        rw [pow_succ, pow_add]
        field_simp
      _ ≤ _ := by
        have hsize' : 4 / ε ≤ W := hsize
        have hp := (div_le_iff₀ hε).mp hsize'
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (div_le_iff₀ hW₀).mpr (by nlinarith only [hp])
  have htr' : |signedCentered L Q c (F H) -
      weightedError Q c (sumCentered L (apRetained H L P d x))| ≤ (ε/2)*((H:ℝ)/W^Ap) := htr
  have heq : (ε/2)*((H:ℝ)/W^Ap) + (ε/2)*((H:ℝ)/W^Ap) = ε*((H:ℝ)/W^Ap) := by ring
  exact (by
    simpa only [Real.norm_eq_abs] using (norm_le_norm_sub_add
      (signedCentered L Q c (F H)) (weightedError Q c (sumCentered L (apRetained H L P d x)))).trans
        ((add_le_add htr' ht).trans_eq heq))

theorem longSourceSaving {eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop}
    {B : ℕ → ArithmeticFunction ℝ} {F : ArithmeticFunction ℝ}
    (hB : ∀ H, R3Cofactor H (B H) 2) (hF : R3Increasing F) :
    SourceSaving eligible (fun H => B H * longSmooth H F) := by
  intro Ap J ε hε
  have hk : Tendsto (fun k : ℕ => (2 : ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hk.eventually (typeI_saving Ap J hε)] with k hI
  dsimp only
  intro L hL Q c _ hb
  simpa only [signedCentered] using hI L hL.le Q c hb.1 hb.2 _ _ (hB _) hF

def hbPairFull (H : ℕ) : ArithmeticFunction ℝ := ArithmeticFunction.log * r3M H

def hbQuadFull (H : ℕ) : ArithmeticFunction ℝ :=
  hbPairFull H * ((ζ : ArithmeticFunction ℝ) * r3M H)

private theorem hbShortCofactor (H : ℕ) : R3Cofactor H (r3Pair582 H * r3M H) 2 := by
  apply r3_cofactor_mul
  apply r3_cofactor_mul
  intro n hn₀ hn
  rw [pow_zero, mul_one]
  change |if n ≤ smoothCut H then ArithmeticFunction.log n else 0| ≤ _
  split
  · rw [ArithmeticFunction.log_apply, abs_of_nonneg (Real.log_natCast_nonneg _)]
    have ht := Real.log_le_log (by exact_mod_cast hn₀ : (0 : ℝ) < n)
      (by exact_mod_cast hn : (n : ℝ) ≤ H)
    linarith
  · rw [abs_zero]
    exact add_nonneg zero_le_one (Real.log_natCast_nonneg H)

theorem pairSourceSaving {eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop} (h : TypeII eligible) :
    SourceSaving eligible hbPairFull := by
  have hs := shortSaving_of_tiles r3_pair_near582 (by norm_num : 4 ≤ 8)
    r3_two_cover582 r3_two_card582 (twoTileSaving h)
  have hl := longSourceSaving (eligible := eligible)
    (B := r3M) (fun H => r3_moebius_cofactor H _ _)
    r3_log_increasing
  apply (hs.add hl).congr
  intro H n hn
  have ht : r3Pair582 H + r3M H * longSmooth H ArithmeticFunction.log = hbPairFull H := by
    unfold r3Pair582 r3L582 hbPairFull
    rw [mul_comm (r3M H), ← add_mul, shortSmooth_add_longSmooth]
  exact congrArg (fun g : ArithmeticFunction ℝ => g n) ht

theorem quadSourceSaving {eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop} (h : TypeII eligible) :
    SourceSaving eligible hbQuadFull := by
  have hs := shortSaving_of_tiles r3_quad_near582 (by norm_num : 8 ≤ 8)
    r3_four_cover582 r3_four_card582 (fourTileSaving h)
  have hl := longSourceSaving (eligible := eligible)
    (B := fun H => ((ζ : ArithmeticFunction ℝ)*r3M H)*r3M H)
    (fun H => r3_triple_cofactor r3_zeta_increasing H _) r3_log_increasing
  have hz := longSourceSaving (eligible := eligible) hbShortCofactor r3_zeta_increasing
  apply (hs.add (hl.add hz)).congr
  intro H n hn
  have ht : r3Quad582 H +
      ((((ζ : ArithmeticFunction ℝ)*r3M H)*r3M H)*longSmooth H ArithmeticFunction.log +
       (r3Pair582 H*r3M H)*longSmooth H (ζ : ArithmeticFunction ℝ)) = hbQuadFull H := by
    unfold r3Quad582 r3Pair582 r3L582 r3Z582 hbQuadFull hbPairFull
    calc
      _ = shortSmooth H ArithmeticFunction.log * r3M H *
            ((shortSmooth H (ζ : ArithmeticFunction ℝ) + longSmooth H (ζ : ArithmeticFunction ℝ)) * r3M H) +
          longSmooth H ArithmeticFunction.log * r3M H * ((ζ : ArithmeticFunction ℝ)*r3M H) := by ring
      _ = _ := by
        rw [shortSmooth_add_longSmooth, ← add_mul, ← add_mul, shortSmooth_add_longSmooth]
  exact congrArg (fun g : ArithmeticFunction ℝ => g n) ht

theorem mangoldtSourceSaving {eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop} (h : TypeII eligible) :
    SourceSaving eligible (fun _ => vonMangoldt) := by
  have hp := pairSourceSaving h
  apply ((hp.add hp).sub (quadSourceSaving h)).congr
  intro H n hn
  exact (vonMangoldt_eq_hbTwo_sqrt (mem_Ioc.mp hn).2).symm

end Chen1715.Prime
end

end PartPrimeHBAssembly
