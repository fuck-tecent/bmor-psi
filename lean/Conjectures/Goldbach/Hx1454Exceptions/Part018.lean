import Conjectures.Goldbach.Hx1454Exceptions.Part015
import Conjectures.Goldbach.Hx1454Exceptions.Part016
import Conjectures.Goldbach.Hx1454Exceptions.Part017
import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.GroupRectangle -/
section
namespace HXEX19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem sum_group_rectangle (Y : ℕ) (S E : Finset ℕ)
    (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) (hw : ∀ n, Y ≤ n → w n = 0)
    (hs : ∀ k ∈ S, 0 < k) (he : ∀ m ∈ E, 0 < m)
    (hsub : ∀ k m, k*m < Y → f k ≠ 0 → g m ≠ 0 → k ∈ S ∧ m ∈ E) :
    (∑ n ∈ range Y, (((f*g) n:ℝ):ℂ) * w n) =
      ∑ m ∈ E, (g m:ℂ) * ∑ k ∈ S, (f k:ℂ) * w (k*m) := by
  let R := S ×ˢ E
  let P : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  let F : ℕ × ℕ → ℂ := fun p => ((f p.1 * g p.2 : ℝ) : ℂ) * w (P p)
  calc
    _ = ∑ n ∈ range Y, ∑ p ∈ R with P p = n, F p := by
      refine sum_congr rfl fun n hn => ?_
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
      trans ∑ p ∈ n.divisorsAntidiagonal, F p
      · refine sum_congr rfl fun p hp => ?_
        have hpn : P p = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
        simp only [F, hpn]
      symm
      apply sum_subset
      · intro p hp
        obtain ⟨hpR, hpn⟩ := mem_filter.mp hp
        obtain ⟨hk, hm⟩ := mem_product.mp hpR
        have hpos : 0 < P p := Nat.mul_pos (hs _ hk) (he _ hm)
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨hpn, hpn ▸ hpos.ne'⟩
      · intro p hp hmiss
        by_cases hf : f p.1 = 0
        · simp [F, hf]
        by_cases hg : g p.2 = 0
        · simp [F, hg]
        have hpn := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hR := hsub _ _ (hpn.trans_lt (mem_range.mp hn)) hf hg
        exact (hmiss (mem_filter.mpr ⟨mem_product.mpr hR, hpn⟩)).elim
    _ = ∑ p ∈ R with P p ∈ range Y, F p := sum_fiberwise_eq_sum_filter R (range Y) P F
    _ = ∑ p ∈ R, F p := by
      refine sum_subset (filter_subset _ _) fun p hp hmiss => ?_
      have hy : Y ≤ P p := le_of_not_gt fun h => hmiss (mem_filter.mpr ⟨hp, mem_range.mpr h⟩)
      simp [F, hw _ hy]
    _ = _ := by
      rw [sum_product_right]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [F, P, Complex.ofReal_mul]
      ac_rfl

variable {ψ : ℝ → ℝ} {X j : ℕ}

def groupShort (X : ℕ) (s : Shape (4*X) j) (A : Finset (Part j)) : Finset ℕ :=
  Icc (mass s A) (min (4*X) (2^80 * mass s A))

def groupEnd (X : ℕ) (s : Shape (4*X) j) (A : Finset (Part j)) : ℕ :=
  min (4*X / mass s A) (2^80 * mass s Aᶜ)

theorem group_rectangle (hψ : Cutoff ψ) (hx : 0 < X) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (s : Shape (4*X) j) (A : Finset (Part j)) (hj : j ∈ Icc 1 40) :
    evaluate (4*X) (testWeight ψ X t J) (piece (4*X) j s) =
      weighted J (groupShort X s A) (Icc 1 (groupEnd X s A)) (fun k => t + sample X k)
        (phaseAt ψ X t) (fun k => (side s A k:ℂ)) (fun m => (side s Aᶜ m:ℂ)) (smooth ψ X) := by
  have hmass (B : Finset (Part j)) : 0 < mass s B := prod_pos fun _ _ => by positivity
  have hs (k : ℕ) (hk : k ∈ groupShort X s A) : 0 < k :=
    (hmass A).trans_le (mem_Icc.mp hk).1
  have hz (n : ℕ) (h : 4*X ≤ n) : testWeight ψ X t J n = 0 := by
    have h' : 4*(X:ℝ) ≤ n := by exact_mod_cast h
    simp [testWeight, weights, hψ.zero _ ((one_le_div (by positivity : 0 < 4*(X:ℝ))).mpr h')]
  have hsub (k m : ℕ) (hkm : k*m < 4*X) (hf : side s A k ≠ 0) (hg : side s Aᶜ m ≠ 0) :
      k ∈ groupShort X s A ∧ m ∈ Icc 1 (groupEnd X s A) := by
    obtain ⟨hk, hk'⟩ := side_support s A hj hf
    obtain ⟨hm, hm'⟩ := side_support s Aᶜ hj hg
    have hm0 := (hmass Aᶜ).trans_le hm
    have hkx := (Nat.le_mul_of_pos_right k hm0).trans hkm.le
    have hmx : m ≤ 4*X / mass s A := by
      rw [Nat.le_div_iff_mul_le (hmass A), Nat.mul_comm m]
      exact (Nat.mul_le_mul_right m hk).trans hkm.le
    exact ⟨mem_Icc.mpr ⟨hk, le_min hkx hk'⟩, mem_Icc.mpr ⟨hm0, le_min hmx hm'⟩⟩
  rw [evaluate, side_split s A]
  apply (sum_group_rectangle _ _ _ _ _ _ hz hs (fun _ h => (mem_Icc.mp h).1) hsub).trans
  unfold weighted
  refine sum_congr rfl fun m hm => ?_
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hkm := (Nat.mul_pos (hs k hk) (mem_Icc.mp hm).1).ne'
  unfold testWeight phase
  rw [weights, ite_eq_right hkm, Nat.cast_mul, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hphase : fourier ((k*m:ℕ):ℤ) (t + sample X a) =
      fourier (m:ℤ) (k • (t + sample X a)) := by
    rw [fourier_apply, fourier_apply, Nat.mul_comm k m, natCast_zsmul, natCast_zsmul, mul_smul]
  rw [hphase]
  unfold phaseAt smooth
  ring

end HXEX19.Boxes
end

/- Goldbach19.GroupScale -/
section
namespace HXEX19.Collision

open Finset

theorem group_scale {H Z x : ℝ} (hh : 0 < H) (hz : 1 ≤ Z) (hx : 1 ≤ x)
    (ha : Z ≤ 2^82 * x^(3/4:ℝ)) :
    ∃ L : ℕ, 0 < L ∧ (16384 * (H*L)^2 ≤ Z ∨ L = 1) ∧
      Z / (H*L) ≤ 2^49*x^(3/8:ℝ) := by
  have hz0 : 0 ≤ Z := zero_le_one.trans hz
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hp : 0 < 128 * H := by positivity
  let r := Real.sqrt Z / (128 * H)
  let L := max 1 ⌊r⌋₊
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨L, hL, ?_, ?_⟩
  · rcases le_total 1 ⌊r⌋₊ with h | h
    · left
      have hle : (L : ℝ) ≤ r := by
        unfold L
        rw [max_eq_right h]
        exact Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) hp.le)
      calc
        16384 * (H*L)^2 = ((L : ℝ) * (128 * H))^2 := by ring
        _ ≤ (Real.sqrt Z)^2 := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hp).mp hle) 2
        _ = Z := Real.sq_sqrt hz0
    · exact Or.inr (max_eq_left h)
  · have hf : (⌊r⌋₊ : ℝ) ≤ L := by exact_mod_cast (le_max_right 1 ⌊r⌋₊)
    have hr : r ≤ (L : ℝ) + L :=
      (Nat.lt_floor_add_one r).le.trans (add_le_add hf hL')
    have hs : Real.sqrt Z ≤ 2^41 * x^(3/8:ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, ← Real.rpow_mul_natCast hx0,
        show (3/8:ℝ) * ↑(2:ℕ) = 3/4 by norm_num, ← pow_mul]
      exact ha
    apply (div_le_iff₀ (mul_pos hh (zero_lt_one.trans_le hL'))).mpr
    calc
      Z = Real.sqrt Z * Real.sqrt Z := (Real.mul_self_sqrt hz0).symm
      _ ≤ (2^41 * x^(3/8:ℝ)) * (((L : ℝ) + L) * (128 * H)) :=
        mul_le_mul hs ((div_le_iff₀ hp).mp hr) (Real.sqrt_nonneg _) (by positivity)
      _ = 2^49*x^(3/8:ℝ) * (H*L) := by ring

theorem long_bound {W M Z x : ℝ} (hw : 0 < W) (hm : 0 < M) (hx : 1 ≤ x)
    (hz : 0 ≤ Z) (ha : M ≤ W^4) (hb : M ≤ 4*x) (hc : Z*W ≤ 2^80*M) :
    Z ≤ 2^82*x^(3/4:ℝ) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hpow : (x^(3/4:ℝ))^4 = x^3 := by
    rw [← Real.rpow_mul_natCast hx0,
      show (3/4:ℝ) * ↑(4:ℕ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  apply (pow_le_pow_iff_left₀ hz (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
  apply le_of_mul_le_mul_right _ (pow_pos hw 4)
  calc
    Z^4 * W^4 = (Z*W)^4 := (mul_pow Z W 4).symm
    _ ≤ (2^80*M)^4 := pow_le_pow_left₀ (by positivity) hc 4
    _ = ((2:ℝ)^80)^4 * M^3 * M := by rw [mul_pow, mul_assoc, ← pow_succ]
    _ ≤ (2^80)^4 * (4*x)^3 * W^4 := by gcongr
    _ ≤ ((2^80)^4 * 4^4) * x^3 * W^4 := by
      rw [mul_pow (4:ℝ) x, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)) (by positivity)) (by positivity)
    _ = (2^82*x^(3/4:ℝ))^4 * W^4 := by
      rw [← mul_pow, show (2:ℝ)^80 * 4 = 2^82 by norm_num, mul_pow (2^82:ℝ) _, hpow]

end HXEX19.Collision
end

/- Goldbach19.GroupEnergy -/
section
namespace HXEX19.Collision

open AddCircle Finset ArcChoice

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {X L d M : ℕ} {B V P δ H : ℝ} {J S : Finset ℕ} {ρ a : ℕ → ℂ}
  {t : AddCircle (1:ℝ)} {w : ℕ → ℕ → ℝ}

theorem weighted_group (b : ℕ → ℂ) (hx : 0 < X) (hv : 0 < V)
    (hc : Critical X δ t J V P)
    (hh : 1 ≤ H) (hz : 1 ≤ (M:ℝ)) (hl : 0 < L) (hu : (M:ℝ)/(2*L) ≤ 4*(X:ℝ))
    (hs : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ H)
    (hρ : ∀ i ∈ J, ‖ρ i‖ ≤ 1) (ha : ∀ s ∈ S, ‖a s‖ ≤ B)
    (hb : ∀ m ∈ Icc 1 M, ‖b m‖ ≤ B)
    (hS : ∀ s ∈ S, s < 2^d)
    (hw : ∀ m, AntitoneOn (w m) (S : Set ℕ) ∧
      (∀ s ∈ S, 0 ≤ w m s) ∧ (∀ s ∈ S, w m s ≤ 1)) :
    ‖weighted J S (Icc 1 M) (fun i => t + sample X i) ρ a b w‖^2 ≤
      524288*M*(B^2*((d:ℝ)+1))^2 * J.card * (H*L)^2 *
        (J.card*diagonal (H*L) M + 2*rowCost X δ V H M L) := by
  have hm (m : ℕ) (h : m ∈ Icc 1 M) : (m:ℝ) ≤ M := by
    exact_mod_cast (mem_Icc.mp h).2
  have hs' (s : ℕ) (h : s ∈ S) : 0 ≤ s ∧ s < 0 + 2^d :=
    ⟨Nat.zero_le _, by simpa using hS s h⟩
  have h := weighted_energy (fun i => t + sample X i) b hz hρ ha hm hs' hw
  rw [charge_sum] at h
  have hE : (∑ m ∈ Icc 1 M, ‖b m‖^2) ≤ (M:ℝ)*B^2 := by
    calc
      _ ≤ ∑ _m ∈ Icc 1 M, B^2 :=
        sum_le_sum fun m h' => pow_le_pow_left₀ (norm_nonneg _) (hb m h') 2
      _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have ht := all_relations hx hv hc hh hz hl hu hs
  apply h.trans
  apply (mul_le_mul hE (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 32*B^2)) (sq_nonneg ((d:ℝ)+1))) (by positivity) (by positivity)).trans_eq
  ring

end HXEX19.Collision
end

/- Goldbach19.GroupSizes -/
section
namespace HXEX19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j L : ℕ} {δ V P B : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

theorem mass_pos {Y : ℕ} (s : Shape Y j) (A : Finset (Part j)) : 0 < mass s A :=
  prod_pos fun _ _ => by positivity

theorem mass_split {Y : ℕ} (s : Shape Y j) (A : Finset (Part j)) :
    mass s A * mass s Aᶜ = length s :=
  prod_mul_prod_compl A (fun i => 2^(level s i))

theorem group_limits (A : Finset (Part j)) (hu : length s < 4*X) :
    1 ≤ groupEnd X s A ∧ groupEnd X s A ≤ 4*X ∧
    groupEnd X s A * mass s A ≤ 4*X ∧
    groupEnd X s A * mass s A ≤ 2^80 * length s := by
  have hw := mass_pos s A
  have hc := mass_pos s Aᶜ
  have ht : mass s A ≤ 4*X :=
    (Nat.le_mul_of_pos_right _ hc).trans ((mass_split s A).le.trans hu.le)
  unfold groupEnd
  refine ⟨le_min ((Nat.le_div_iff_mul_le hw).mpr (by simpa using ht))
    (show 0 < 2^80 * mass s Aᶜ by positivity), (min_le_left _ _).trans (Nat.div_le_self _ _),
    (Nat.le_div_iff_mul_le hw).mp (min_le_left _ _),?_⟩
  refine (Nat.mul_le_mul_right _ (min_le_right _ _)).trans_eq ?_
  rw [mul_assoc, Nat.mul_comm (mass s Aᶜ),mass_split]

noncomputable def groupHeight (s : Shape (4*X) j) (A : Finset (Part j)) : ℝ :=
  2^80 * (mass s A:ℝ)

theorem height_ge (s : Shape (4*X) j) (A : Finset (Part j)) :
    1 ≤ groupHeight s A := by
  have h : 1 ≤ (mass s A:ℝ) := by exact_mod_cast mass_pos s A
  exact h.trans (le_mul_of_one_le_left (zero_le_one.trans h) (by norm_num))

theorem group_sizes (hx : 0 < X) (A : Finset (Part j)) (hu : length s < 4*X)
    (ha : (length s:ℝ) ≤ (mass s A:ℝ)^4)
    (hb : (mass s A:ℝ) ≤ 2*(X:ℝ)^(3/8:ℝ)) :
    let H := groupHeight s A
    let Z := (groupEnd X s A:ℝ)
    H*Z ≤ 2^82*(X:ℝ) ∧ Z ≤ 2^82*(X:ℝ)^(3/4:ℝ) ∧
      Z*H^2 ≤ 2^163*(X:ℝ)^(11/8:ℝ) := by
  obtain ⟨hz,_,h0,h1⟩ := group_limits A hu
  have hp : 0 < (X:ℝ) := by positivity
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hw : 0 < (mass s A:ℝ) := Nat.cast_pos.mpr (mass_pos _ _)
  have hM : 0 < (length s:ℝ) := Nat.cast_pos.mpr (length_pos _)
  have h2 : groupHeight s A * groupEnd X s A ≤ 2^82*(X:ℝ) := by
    have h : (groupEnd X s A:ℝ)*mass s A ≤ 4*(X:ℝ) := by exact_mod_cast h0
    unfold groupHeight
    rw [mul_assoc,mul_comm (mass s A:ℝ)]
    exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^80)).trans_eq (by ring)
  refine ⟨h2,long_bound hw hM hx' (by positivity) ha (by exact_mod_cast hu.le)
    (by exact_mod_cast h1),?_⟩
  have h3 : groupHeight s A ≤ 2^80*(2*(X:ℝ)^(3/8:ℝ)) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have hh := height_ge s A
  rw [sq,← mul_assoc,mul_comm (groupEnd X s A:ℝ)]
  apply (mul_le_mul h2 h3 (by linarith) (by positivity)).trans_eq
  rw [show (11/8:ℝ) = 3/8+1 by norm_num,Real.rpow_add_one hp.ne']
  ring

theorem group_bound (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hx : 0 < X)
    (hb : ProductBlock ψ X δ t J V P j s) (A : Finset (Part j))
    (hc : ∀ E : Finset (Part j), ∀ k ≤ 4*X, |side s E k| ≤ B) (hl : 0 < L) :
    let Y := 4*X
    let H := groupHeight s A
    let Z := (groupEnd X s A:ℝ)
    ‖evaluate Y (testWeight ψ X t J) (piece Y j s)‖^2 ≤
      524288*Z*(B^2*((depth Y:ℝ)+1))^2*J.card*(H*L)^2*
      (J.card*diagonal (H*L) Z + 2*rowCost X δ V H Z L) := by
  obtain ⟨hz,hz',_,_⟩ := group_limits A hb.upper
  have hz1 : 1 ≤ (groupEnd X s A:ℝ) := by exact_mod_cast hz
  have hl1 : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have hu : (groupEnd X s A:ℝ)/(2*L) ≤ 4*(X:ℝ) :=
    (div_le_self (by positivity) (by linarith)).trans (by exact_mod_cast hz')
  have hs (k : ℕ) (h : k ∈ groupShort X s A) : 0 < k ∧ (k:ℝ) ≤ groupHeight s A := by
    obtain ⟨h0,h1⟩ := mem_Icc.mp h
    refine ⟨(mass_pos s A).trans_le h0,?_⟩
    unfold groupHeight
    exact_mod_cast h1.trans (min_le_right _ _)
  have ha (k : ℕ) (h : k ∈ groupShort X s A) : ‖(side s A k:ℂ)‖ ≤ B := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hc A k ((mem_Icc.mp h).2.trans (min_le_left _ _))
  have he (m : ℕ) (h : m ∈ Icc 1 (groupEnd X s A)) : ‖(side s Aᶜ m:ℂ)‖ ≤ B := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hc Aᶜ m ((mem_Icc.mp h).2.trans hz')
  have hD (k : ℕ) (h : k ∈ groupShort X s A) : k < 2^depth (4*X) :=
    lt_of_le_of_lt ((mem_Icc.mp h).2.trans (min_le_left _ _))
      (Nat.lt_pow_succ_log_self (by decide) _)
  have hcut (m : ℕ) : AntitoneOn (smooth ψ X m) (groupShort X s A : Set ℕ) ∧
      (∀ k ∈ groupShort X s A, 0 ≤ smooth ψ X m k) ∧
      (∀ k ∈ groupShort X s A, smooth ψ X m k ≤ 1) := by
    obtain ⟨h1,h2,h3⟩ := smooth_bounds hψ hm X m
    exact ⟨h1.antitoneOn _,fun k _ => h2 k,fun k _ => h3 k⟩
  dsimp only
  rw [group_rectangle hψ hx t J s A hb.order]
  exact weighted_group (fun m => (side s Aᶜ m:ℂ)) hx hb.block.2.1 hb.critical
    (height_ge _ _) hz1 hl hu hs (fun i _ => phaseAt_bound i) ha he hD hcut

end HXEX19.Boxes
end

/- Goldbach19.GroupRow -/
section
namespace HXEX19.Collision

private theorem group_row_identity {X L : ℕ} {δ V H Z : ℝ} (hx : 0 < X) (hv : 0 < V)
    (hh : 0 < H) (hl : 0 < L) :
    let x := (X:ℝ)
    let D := H*L
    let A := x^(δ/4)
    let B := H*Z+x
    Z * D^2 * rowCost X δ V H Z L * V^2 =
      5/4 * (H*Z) * B * (Z/D) * A * x + 16 * B^2 * Z * A^2 * x^2 / V^2 := by
  dsimp only [rowCost, returnBound, partnerBound]
  have h : 0 < (X:ℝ)^(δ/4) := by positivity
  field_simp
  ring

private theorem group_first_power {x Z D δ : ℝ} (hx : 1 ≤ x) (hd : 0 < δ)
    (hc : Z/D ≤ 2^49*x^(3/8:ℝ)) :
    (Z/D) * x^(δ/4) * x^3 ≤ 2^49*x^(27/8+δ/2) := by
  have hp := zero_lt_one.trans_le hx
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (show 0 ≤ x^(δ/4) by positivity)) (show 0 ≤ x^3 by positivity)).trans
  rw [mul_assoc, mul_assoc, ← Real.rpow_add_natCast hp.ne', ← Real.rpow_add hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hx
  push_cast
  linarith

private theorem group_second_power {x Z V δ : ℝ} (hx : 1 ≤ x)
    (hz : Z ≤ 2^82*x^(3/4:ℝ)) (hv : 0 < V) (hp : x^(11/16:ℝ) ≤ 2*V) :
    Z * (x^(δ/4))^2 * x^4 / V^2 ≤ 2^84*x^(27/8+δ/2) := by
  have h := zero_lt_one.trans_le hx
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz
    (sq_nonneg (x^(δ/4)))) (show 0 ≤ x^4 by positivity)).trans
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2)
    (show 0 ≤ 2^82*x^(27/8+δ/2) by positivity)
  apply le_trans _ (hu.trans_eq (by ring))
  rw [← Real.rpow_mul_natCast h.le, ← Real.rpow_mul_natCast h.le]
  rw [mul_assoc, mul_assoc, ← Real.rpow_add_natCast h.ne', ← Real.rpow_add h,
    mul_assoc, ← Real.rpow_add h]
  exact le_of_eq (by congr 2; push_cast; ring)

theorem group_row {X L : ℕ} {δ V H Z : ℝ} (hx : 0 < X) (hv : 0 < V)
    (hh : 0 < H) (hz : 0 < Z) (hl : 0 < L) (hd : 0 < δ)
    (ha : H*Z ≤ 2^82*(X:ℝ)) (hb : Z ≤ 2^82*(X:ℝ)^(3/4:ℝ))
    (hp : (X:ℝ)^(11/16:ℝ) ≤ 2*V)
    (hc : Z/(H*L) ≤ 2^49*(X:ℝ)^(3/8:ℝ)) :
    Z * (H*L)^2 * rowCost X δ V H Z L * V^2 ≤
      2^270 * (X:ℝ)^(27/8 + δ/2) := by
  rw [group_row_identity hx hv hh hl]
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hB : H*Z+(X:ℝ) ≤ 2^83*(X:ℝ) := by linarith only [ha, hx']
  let x := (X:ℝ)
  let A := x^(δ/4)
  let T := x^(27/8+δ/2)
  calc
    _ ≤ 5/4 * (2^82*x) * (2^83*x) * (Z/(H*L)) * A * x +
        16 * (2^83*x)^2 * Z * A^2 * x^2 / V^2 := by gcongr
    _ = (5/4 * 2^82 * 2^83) * (Z/(H*L) * A * x^3) +
        (16 * (2^83)^2) * (Z * A^2 * x^4 / V^2) := by ring
    _ ≤ (5/4 * 2^82 * 2^83) * (2^49*T) + (16 * (2^83)^2) * (2^84*T) := add_le_add (mul_le_mul_of_nonneg_left (group_first_power hx' hd hc) (by positivity))
        (mul_le_mul_of_nonneg_left (group_second_power hx' hb hv hp) (by positivity))
    _ ≤ 2^270*T := by
      rw [← mul_assoc, ← mul_assoc (16 * (2^83)^2 : ℝ), ← add_mul]
      apply mul_le_mul_of_nonneg_right _ (by unfold T x; positivity)
      rw [show 270 = 135+135 from rfl, pow_add]
      norm_num

end HXEX19.Collision
end
