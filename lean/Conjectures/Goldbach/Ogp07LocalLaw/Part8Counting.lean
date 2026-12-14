import Conjectures.Goldbach.Ogp07LocalLaw.Part7PET

namespace Conjectures.Goldbach.Ogp07.LawCount
open Conjectures.Goldbach.Ogp07.Common
open Conjectures.Goldbach.Ogp07.Peluse
noncomputable section

open scoped Classical
namespace PetCore
/-- Enumerate all slots except the base e 0. The first remaining slot
is the distinguished one. -/
def family {k : ℕ} (P : Fin (k+1) → Polynomial ℤ)
    (e : Equiv.Perm (Fin (k+1))) (i : Fin k) : ZPoly (PolyDeg P) 0 :=
  polyToZPoly (PolyDeg P) (P (e i.succ) - P (e 0))

lemma diffDegree {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (i b : Fin (k+1)) :
    (P i - P b).natDegree ≤ PolyDeg P :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le
    (Finset.le_sup (f := fun l => (P l).natDegree) (Finset.mem_univ i))
    (Finset.le_sup (f := fun l => (P l).natDegree) (Finset.mem_univ b)))

lemma diffPositive {k : ℕ} {P : Fin (k+1) → Polynomial ℤ}
    (hi : Function.Injective P) (he : ∀ i, (P i).eval 0 = 0)
    {i b : Fin (k+1)} (hne : i ≠ b) : 1 ≤ (P i - P b).natDegree := by
  by_contra! h
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (show (P i - P b).natDegree = 0 by omega)
  have hz : (P i - P b).eval 0 = 0 := by simp [Polynomial.eval_sub, he]
  rw [hc, Polynomial.eval_C] at hz
  rw [hz, map_zero] at hc
  exact hne (hi (sub_eq_zero.mp hc))

lemma initial {k : ℕ} {P : Fin (k+1) → Polynomial ℤ} (hk : 1 ≤ k)
    (hi : Function.Injective P) (he : ∀ i, (P i).eval 0 = 0)
    (e : Equiv.Perm (Fin (k+1))) (hj : fullSlot P (e (Fin.succ ⟨0,hk⟩))) :
    DescendsFromFull (PolyDeg P) (family P e) := by
  let a : Fin k := ⟨0,hk⟩
  have hd (i b : Fin (k+1)) (hib : i ≠ b) :=
    (degZ_leadZ_polyToZPoly (diffPositive hi he hib) (diffDegree P i b)).1
  have hd₁ (i : Fin k) : degZ (family P e i) = (P (e i.succ) - P (e 0)).natDegree :=
    hd _ _ (e.injective.ne (Fin.succ_ne_zero i))
  have hd₂ (i l : Fin k) (hil : i ≠ l) :
      degZ (family P e i - family P e l) = (P (e i.succ) - P (e l.succ)).natDegree := by
    have hsub : family P e i - family P e l =
        polyToZPoly (PolyDeg P) (P (e i.succ) - P (e l.succ)) := by
      funext n v
      simp [family, polyToZPoly]
    rw [hsub]
    exact hd _ _ (e.injective.ne (Fin.succ_injective _ |>.ne hil))
  have ha : degZ (family P e a) = PolyDeg P :=
    (hd₁ a).trans (hj _ (e.injective.ne (Fin.succ_ne_zero a).symm))
  have shape (p : ZPoly (PolyDeg P) 0) (hp : degZ p = PolyDeg P) (hp1 : 1 ≤ degZ p) :
      HasShape (PolyDeg P - degZ p) (leadZ p) := by
    refine ⟨leadZ_ne_zero_of_ne_zero ((degZ_pos_iff _).mp hp1), fun v _ => ?_⟩
    simp [hp]
  have pos (i : Fin k) : 1 ≤ degZ (family P e i) := by
    rw [hd₁]
    exact diffPositive hi he (e.injective.ne (Fin.succ_ne_zero i))
  have inj : Function.Injective (family P e) := by
    intro i l hil
    by_contra hne
    have hp := diffPositive hi he (e.injective.ne (Fin.succ_injective _ |>.ne hne))
    rw [← hd₂ i l hne, hil, sub_self, (degZ_eq_zero_iff _).mpr rfl] at hp
    omega
  refine ⟨hk, fun i => (degZ_pos_iff _).mp (pos i), inj,
    fun i => (degZ_le _).trans ha.ge, shape _ ha (pos a), ?_⟩
  intro i hne
  apply shape
  · exact (hd₂ a i (Ne.symm hne)).trans (hj _ (e.injective.ne (Fin.succ_injective _ |>.ne hne)))
  · exact (degZ_pos_iff _).mpr (sub_ne_zero.mpr (inj.ne (Ne.symm hne)))

lemma rebase {k N M : ℕ} {P : Fin (k+1) → Polynomial ℤ}
    (h0 : P 0 = 0) (he : ∀ i, (P i).eval 0 = 0)
    (e : Equiv.Perm (Fin (k+1))) (u : Fin (k+1) → ℤ → ℂ) (h : ℤ)
    (hs : ∀ i, SupportedOn (Finset.Icc 1 (M : ℤ)) (delta1 h (u i)))
    (hs0 : SupportedOn (Finset.Icc 1 (N : ℤ)) (delta1 h (u 0))) :
    ‖diffSum P N u h‖ = (N : ℝ)⁻¹ *
      ‖polyAvg (height P N) (family P e) Fin.elim0 (delta1 h (u (e 0)))
        (fun i => delta1 h (u (e i.succ)))‖ := by
  let Y := height P N
  let F := fun i => delta1 h (u i)
  have hI : Finset.Icc (1 : ℤ) (Y : ℤ) = (Finset.Icc 1 Y).image (fun n : ℕ => (n : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩; omega
  have eq : polyAvg Y (family P e) Fin.elim0 (F (e 0)) (fun i => F (e i.succ)) =
      (Y : ℂ)⁻¹ * ∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∏ i, F i (x + (P i).eval (y : ℤ)) := by
    unfold polyAvg
    rw [tsum_eq_sum (s := Finset.Icc (1 : ℤ) M) (fun x hx => by
      change F (e 0) x * _ = 0
      rw [show F (e 0) x = 0 from hs _ _ hx, zero_mul]),
      hI]
    simp_rw [PeluseExt.unweighted_diff_rebase_eq (F := F) h0 hs0 (hs (e 0))]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_image (fun a _ b _ hab => Nat.cast_injective hab), mul_left_comm, Finset.mul_sum]
    refine congrArg ((Y : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun y _ => ?_)
    rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
    simp only [sub_self, Polynomial.eval_zero, add_zero]
    refine congrArg (F (e 0) x * ·) (Finset.prod_congr rfl fun i _ => ?_)
    rw [family, evalZ_polyToZPoly (by simp [Polynomial.eval_sub, he]) (diffDegree P _ _)]
  change _ = (N : ℝ)⁻¹ * ‖polyAvg Y (family P e) Fin.elim0 (F (e 0)) (fun i => F (e i.succ))‖
  rw [eq, diffSum, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), norm_inv, Complex.norm_natCast, mul_inv, mul_assoc]

open Real in
lemma heightLarge {k N : ℕ} {P : Fin (k+1) → Polynomial ℤ}
    (hd : 1 ≤ PolyDeg P) (hN : 1 ≤ N) (hNM : N ≤ spanSize P N)
    {C t : ℝ} (ht : 1 ≤ t)
    (hlog : ((polyScale P : ℝ) + (PolyDeg P : ℝ) * (C + 2)) * t <
      log (log (spanSize P N))) :
    1 ≤ (height P N : ℝ) * exp (-(C*t)) := by
  let Y := height P N
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hm : (1 : ℝ) ≤ spanSize P N := by exact_mod_cast hN.trans hNM
  have hK : (16 : ℝ) ≤ polyScale P := by exact_mod_cast polyScale_ge_16 P
  have hd' : (0 : ℝ) < PolyDeg P := by exact_mod_cast hd
  have hy : (1 : ℝ) ≤ Y := by
    unfold Y height
    exact_mod_cast (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hn (by positivity) :
      1 ≤ (N : ℝ) ^ (1 / (PolyDeg P : ℝ)))
  have hL := (Real.log_le_self (Real.log_nonneg hm)).trans
    (Real.log_le_log (by linarith : (0 : ℝ) < spanSize P N)
      (show (spanSize P N : ℝ) ≤ (polyScale P : ℝ) * N by
        exact_mod_cast Nat.div_le_self (polyScale P * N) 2))
  rw [log_mul (by linarith) (by linarith)] at hL
  have hn' : (0 : ℝ) < N := by linarith
  have hroot : (N : ℝ) ^ (1 / (PolyDeg P : ℝ)) ≤ 2 * Y := by
    have h := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / (PolyDeg P : ℝ)))
    change _ < (Y : ℝ) + 1 at h
    linarith
  have hR := log_le_log (by positivity) hroot
  rw [log_rpow hn', log_mul (by norm_num) (by linarith), one_div, inv_mul_le_iff₀ hd'] at hR
  have hct : C * t ≤ log Y := by
    apply le_of_mul_le_mul_left _ hd'
    linarith only [hlog, hL, hR, log_le_self (by linarith : (0:ℝ) ≤ polyScale P),
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (polyScale P)),
      mul_le_mul_of_nonneg_left (show log 2 ≤ 2*t from
        (log_le_self (by norm_num)).trans (by linarith)) hd'.le]
  rw [exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _)]
  exact (exp_le_exp.mpr hct).trans_eq (exp_log (by linarith : (0:ℝ) < Y))

/-- Compare the masses on each fibre of multiplication by c. This also
covers c = 0, when all the mass goes to the origin. -/
lemma scaleDom {H : ℕ} (hH : 1 ≤ H) (c z : ℤ) :
    ((DirWeight.unifIcc 1 H (by omega)).scale c).w z ≤
      5 * ((DirWeight.unifSymm (2*H)).scale c).w z := by
  let I := Finset.Icc (1 : ℤ) H
  let J := Finset.Icc (-((2*H : ℕ) : ℤ)) ((2*H : ℕ) : ℤ)
  have hij : I ⊆ J := fun x hx => Finset.mem_Icc.mpr (by
    have := Finset.mem_Icc.mp hx
    omega)
  have hI : I.card = H := by unfold I; rw [Int.card_Icc]; omega
  have hJ : J.card = 4*H+1 := by unfold J; rw [Int.card_Icc]; omega
  dsimp only [DirWeight.scale, DirWeight.map, DirWeight.unifSymm, DirWeight.unifIcc, DirWeight.unif]
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter (fun x => c*x = z) hij) (fun _ _ _ => by split <;> positivity)) ?_
  refine Finset.sum_le_sum fun x hx => ?_
  have hxJ : x ∈ J := (Finset.mem_filter.mp hx).1
  change (if x ∈ I then (1:ℝ) / I.card else 0) ≤ 5 * (if x ∈ J then 1 / (J.card : ℝ) else 0)
  rw [ite_eq_left hxJ, hI, hJ]
  split
  · have hp : (0:ℝ) < H := by exact_mod_cast hH
    push_cast
    field_simp
    linarith [show (1:ℝ) ≤ H by exact_mod_cast hH]
  · positivity

lemma enlarge {d H M : ℕ} (Q : Directions d) (hH : 1 ≤ H)
    {g : ℤ → ℂ} (hg : SupportedOn (Finset.Icc 1 (M : ℤ)) g) :
    (((2*H+1 : ℕ) : ℝ)^Q.r)⁻¹ *
      ∑ v ∈ Fintype.piFinset (fun _ : Fin Q.r => Finset.Icc (-(H : ℤ)) H),
        (M : ℝ)⁻¹ * boxPowR (fun i =>
          (DirWeight.unifIcc 1 H (by omega)).scale (evalMPoly (Q.p i) v)) g ≤
      (25:ℝ)^Q.m * localMoment Q M H g := by
  unfold localMoment
  rw [mul_left_comm ((25:ℝ)^Q.m), Finset.mul_sum _ _ ((25:ℝ)^Q.m)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (by positivity)
  rw [mul_left_comm ((25:ℝ)^Q.m)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := boxPowR_enlarge Q.hm
    (fun i => (DirWeight.unifIcc 1 H (by omega)).scale (evalMPoly (Q.p i) v))
    (fun i => (DirWeight.unifSymm (2*H)).scale (evalMPoly (Q.p i) v))
    (fun _ => 5) (fun _ => by norm_num) (fun _ z => scaleDom hH _ z) hg
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, show (5:ℝ)^2 = 25 by norm_num] at he
  exact he

open Real in
lemma budget {A B K t : ℝ} (p : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hK : 0 < K) (ht : 1 ≤ t) :
    let C := 2 * (p : ℝ) + (A + 12*B) * (4*K)^p + 12
    12 ≤ C ∧ (A + 12*B) * exp (-(C*t)) ≤ (exp (-t)^2 / (4*K))^p := by
  intro C
  let R := (A + 12*B) * (4*K)^p
  have hR : 0 ≤ R := mul_nonneg (by linarith) (by positivity)
  constructor
  · unfold C
    change 12 ≤ 2 * (p : ℝ) + R + 12
    linarith [Nat.cast_nonneg (α := ℝ) p]
  rw [div_pow, le_div_iff₀ (by positivity), mul_right_comm, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul]
  calc
    R * exp (-(C*t)) ≤ exp ((R+12)*t) * exp (-(C*t)) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      apply le_trans _ (add_one_le_exp _)
      nlinarith
    _ = _ := by
      rw [← exp_add]
      change exp ((R+12)*t + -((2 * (p : ℝ) + R + 12)*t)) = _
      congr 1
      ring

open Real in
lemma chooseScale {C t : ℝ} {Y : ℕ} (hC : 12 ≤ C) (ht : 1 ≤ t)
    (hY : 1 ≤ (Y : ℝ) * exp (-(C*t))) :
    ∃ H : ℕ, 1 ≤ H ∧ H ≤ Y ∧ (Y : ℝ) * exp (-(C*t)) ≤ H ∧
      (H : ℝ) / Y + (H : ℝ) / Y ≤ 12 * exp (-(C*t)) := by
  let H := ⌈(Y : ℝ) * exp (-(C*t))⌉₊
  have hlo : (Y : ℝ) * exp (-(C*t)) ≤ H := Nat.le_ceil _
  have hhi : (H : ℝ) < (Y : ℝ) * exp (-(C*t)) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsum : (H : ℝ) + (H : ℝ) ≤ 12 * exp (-(C*t)) * Y := by
    linarith
  have hsmall : 12 * exp (-(C*t)) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    nlinarith [add_one_le_exp (C*t)]
  have hpos : (0 : ℝ) < Y := pos_of_mul_pos_left (by linarith : 0 < (Y : ℝ) * exp (-(C*t))) (exp_pos _).le
  refine ⟨H, by exact_mod_cast hY.trans hlo, ?_, hlo, ?_⟩
  · have h := hsum.trans (mul_le_of_le_one_left hpos.le hsmall)
    exact_mod_cast (show (H : ℝ) ≤ Y by linarith [Nat.cast_nonneg (α := ℝ) H])
  · rw [← add_div, div_le_iff₀ hpos]
    exact hsum

lemma normalize {K N M x u : ℝ} (hK : 0 < K) (hN : 0 < N) (hM : 0 < M)
    (hle : M ≤ K*N) (hu : 0 ≤ u) (hx : u/4 ≤ N⁻¹ * x) :
    u / (4*K) ≤ M⁻¹ * x := by
  rw [le_inv_mul_iff₀ hN] at hx
  rw [le_inv_mul_iff₀ hM]
  refine le_trans (mul_le_mul_of_nonneg_right hle (by positivity)) ?_
  exact le_trans (le_of_eq (by field_simp)) hx

lemma bounded {k N M : ℕ} (hNM : N ≤ M)
    (f : Fin (k+1) → ℕ → ℂ) (hf : ∀ i n, 0 < n → ‖f i n‖ ≤ 1)
    (h : ℤ) :
    let u := fun i => cut (slotLen N M i) (f i)
    (∀ i, SuppBounded M (delta1 h (u i))) ∧
    (∀ i, SupportedOn (Finset.Icc 1 (M : ℤ)) (delta1 h (u i))) ∧
    SupportedOn (Finset.Icc 1 (N : ℤ)) (delta1 h (u 0)) := by
  intro u
  have hb (i) (x) : ‖u i x‖ ≤ 1 := by
    unfold u cut
    split
    · rename_i hx
      exact hf i _ (by have := Finset.mem_Icc.mp hx; omega)
    · simp
  have hs (i) (L : ℕ) (hi : slotLen N M i ≤ L) :
      SupportedOn (Finset.Icc 1 (L : ℤ)) (delta1 h (u i)) := by
    intro x hx
    have hn : x ∉ Finset.Icc (1 : ℤ) (slotLen N M i) :=
      fun hh => hx (Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hh; omega))
    simp [delta1, u, cut, hn]
  have hs' := fun i => hs i M (by unfold slotLen; split <;> omega)
  refine ⟨fun i => ⟨fun x => ?_, _, by rw [Int.card_Icc]; omega, hs' i⟩,
    hs', hs 0 N (by simp [slotLen])⟩
  rw [delta1, norm_mul, norm_star]
  exact (mul_le_mul (hb i _) (hb i _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

end PetCore

open PetCore

set_option maxHeartbeats 1800000 in
/-- Rebase at a slot other than j, then run integer PET on each good difference.
The distinct-degree case, including every pair, is handled separately. -/
theorem pet_full {k : ℕ} {P : Fin (k+1) → Polynomial ℤ}
    (hk : 1 ≤ k) (h0 : P 0 = 0) (hi : Function.Injective P) (he : ∀ i, (P i).eval 0 = 0)
    (hnd : ¬ DistinctDegCond P) (j : Fin (k+1)) (hj : fullSlot P j) :
    ∃ (Q : Directions (PolyDeg P)) (A : ℝ), 1 ≤ A ∧
    ∀ N : ℕ, 1 ≤ N → ∀ t : ℝ, 1 ≤ t →
    A * t < Real.log (Real.log (spanSize P N)) →
    ∀ f : Fin (k+1) → ℕ → ℂ, (∀ i n, 0 < n → ‖f i n‖ ≤ 1) →
    ∀ h : ℤ,
    let u := fun i => cut (slotLen N (spanSize P N) i) (f i)
    Real.exp (-t) ^ 2 / 4 ≤ ‖diffSum P N u h‖ →
    HasBox Q (spanSize P N) (height P N) (delta1 h (u j)) (A * t) := by
  have hk2 : 2 ≤ k := by
    by_contra! hl
    apply hnd
    refine ⟨0, fun i l hi0 hl0 hil => ?_⟩
    exact (hil (Fin.ext (by omega))).elim
  let a : Fin k := ⟨0,hk⟩
  let e := Equiv.swap a.succ j
  have ej : e a.succ = j := Equiv.swap_apply_left _ _
  have hD := initial (P := P) hk hi he e (by rw [show Fin.succ ⟨0,hk⟩ = a.succ from rfl, ej]; exact hj)
  obtain ⟨r,m,_,q,A,B,hm,hA,hB,hshape,hpet⟩ := peluse_pet_boxFull _ hD
  let Q : Directions (PolyDeg P) :=
    ⟨r,m,hm hk2,q,fun i => (hshape i).1, fun i => (hshape i).2⟩
  let p : ℕ := 2 ^ (r+m)
  let K : ℝ := polyScale P
  have hK : 0 < K := by
    unfold K
    exact_mod_cast (show 0 < polyScale P by have := polyScale_ge_16 P; omega)
  let A₁ := A * (25:ℝ)^m
  have hA₁ : 1 ≤ A₁ := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by norm_num))
  let C := 2 * (p : ℝ) + (A₁ + 12*B) * (4*K)^p + 12
  let T := max C (K + (PolyDeg P : ℝ) * (C + 2))
  have hC : 12 ≤ C := (budget p hA₁ hB hK le_rfl).1
  have hCT : C ≤ T := le_max_left _ _
  refine ⟨Q,T,by linarith,?_⟩
  intro N hN t ht hlog f hf h u hh
  let M := spanSize P N
  let Y := height P N
  have hNM : N ≤ M := by
    have := Nat.mul_le_mul_right N (polyScale_ge_16 P)
    unfold M spanSize
    omega
  have hM := hN.trans hNM
  have ht0 : 0 ≤ t := by linarith
  have hy := heightLarge (polyDeg_pos hk h0 hi he) hN hNM ht
    ((mul_le_mul_of_nonneg_right (le_max_right C _) ht0).trans_lt hlog)
  obtain ⟨H,hH,hL,hlo,herr⟩ := chooseScale hC ht hy
  have hsmall : Real.exp (-(T*t)) ≤ Real.exp (-(C*t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hCT ht0))
  refine ⟨H,hH,hL,(mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)).trans hlo,
    hsmall.trans ?_⟩
  obtain ⟨hb,hs,hs0⟩ := bounded hNM f hf h
  rw [rebase h0 he e u h hs hs0] at hh
  let g := fun i : Fin k => delta1 h (u (e i.succ))
  have hnorm : Real.exp (-t)^2 / (4*K) ≤ (M : ℝ)⁻¹ *
      ‖polyAvg Y (family P e) Fin.elim0 (delta1 h (u (e 0))) g‖ :=
    normalize hK (by exact_mod_cast hN) (by exact_mod_cast hM)
      (by unfold M spanSize K; exact_mod_cast Nat.div_le_self (polyScale P * N) 2) (sq_nonneg _) hh
  have hpet' := hpet M Y H H hM (by omega) hH hL hH hL _ g (hb (e 0)) (fun i => hb (e i.succ))
  have hg : g ⟨0,hD.hs⟩ = delta1 h (u j) := by
    change delta1 h (u (e a.succ)) = _
    rw [ej]
  rw [hg] at hpet'
  have hbox := mul_le_mul_of_nonneg_left (enlarge Q hH (hs j)) (by linarith : 0 ≤ A)
  rw [← mul_assoc A ((25 : ℝ)^Q.m)] at hbox
  have hbnd : (A₁ + 12*B) * Real.exp (-(C*t)) ≤
      A₁ * localMoment Q M H (delta1 h (u j)) + B * (12 * Real.exp (-(C*t))) :=
    (budget p hA₁ hB hK ht).2.trans ((pow_le_pow_left₀ (by positivity) hnorm p).trans
      (hpet'.trans (add_le_add hbox (mul_le_mul_of_nonneg_left herr (by linarith)))))
  apply le_of_mul_le_mul_left _ (by linarith : 0 < A₁)
  linarith only [hbnd]

end
end Conjectures.Goldbach.Ogp07.LawCount

namespace Conjectures.Goldbach.Ogp07.LawCount.Concat
open scoped BigOperators Classical
open Conjectures.Goldbach.Ogp07.Peluse
open Conjectures.Goldbach.Ogp07.PeluseExt
open Conjectures.Goldbach.Ogp07.Common
noncomputable section

/- Adapted from Ogp07CancellationBoth.PeluseConcatMulti by meredith2328.
   Homogeneity controls the length at each step. Coefficients only enter
   at the leaves, so they can vary even between monomials. -/
def Shape {d r : ℕ} (e : ℕ) (p : MPoly d r) : Prop :=
  p ≠ 0 ∧ ∀ v, p v ≠ 0 → (∀ l, (v l).val ≤ 1) ∧ (∑ l, (v l).val) = e

lemma peel {d r : ℕ} (hd : 1 ≤ d) {deg : ℕ} {p : MPoly d (r + 1)}
    (hp : Shape deg p) (h : Fin r → ℤ) (a : ℤ) :
    evalMPoly p (Fin.snoc (α := fun _ => ℤ) h a) =
      evalMPoly (derivLast hd p) h * a + evalMPoly (restrictLast p) h := by
  unfold evalMPoly derivLast restrictLast
  let E : (Fin (r + 1) → Fin (d + 1)) ≃ (Fin r → Fin (d + 1)) × Fin (d + 1) :=
    { toFun := fun u => (fun k => u (Fin.castSucc k), u (Fin.last r))
      invFun := fun q => Fin.snoc (α := fun _ => Fin (d + 1)) q.1 q.2
      left_inv := fun u => by
        ext k; cases k using Fin.lastCases with
        | last => simp [Fin.snoc_last]
        | cast j => simp [Fin.snoc_castSucc]
      right_inv := fun ⟨v, b⟩ => by ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last] }
  rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hsum_b : ∀ b : Fin (d + 1), b ≠ ⟨0, Nat.succ_pos d⟩ → b ≠ ⟨1, by omega⟩ →
      p (E.symm (v, b)) * ∏ k : Fin (r + 1), (Fin.snoc (α := fun _ => ℤ) h a k) ^ (E.symm (v, b) k).val = 0 := by
    intro b hb0 hb1
    have hp0 : p (E.symm (v, b)) = 0 := by
      by_contra hne
      have hle := (hp.2 _ hne).1 (Fin.last r)
      dsimp only [E, Equiv.coe_fn_symm_mk] at hle
      rw [Fin.snoc_last] at hle
      have h0 : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
      have h1 : b.val ≠ 1 := fun h => hb1 (Fin.ext h)
      omega
    rw [hp0, zero_mul]
  let b0 : Fin (d + 1) := ⟨0, Nat.succ_pos d⟩
  let b1 : Fin (d + 1) := ⟨1, by omega⟩
  have hb01 : b0 ≠ b1 := fun h => by have := congrArg Fin.val h; simp [b0, b1] at this
  have hsub2 : ({b0, b1} : Finset (Fin (d + 1))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub2 (fun b _ hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact hsum_b b hb.1 hb.2)]
  rw [Finset.sum_pair hb01]
  dsimp only [E, Equiv.coe_fn_symm_mk, b0, b1]
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, pow_zero, pow_one, mul_one]
  ring

lemma shape_derivLast {d r : ℕ} (hd : 1 ≤ d) {deg : ℕ} {p : MPoly d (r + 1)}
    (hp : Shape deg p) (hne : derivLast hd p ≠ 0) :
    1 ≤ deg ∧ Shape (deg - 1) (derivLast hd p) := by
  have hex : ∃ v : Fin r → Fin (d + 1), derivLast hd p v ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨v₀, hv₀⟩ := hex
  have hsum₀ := (hp.2 _ hv₀).2
  rw [Fin.sum_univ_castSucc] at hsum₀
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at hsum₀
  have hdeg1 : 1 ≤ deg := by omega
  refine ⟨hdeg1, hne, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hp.2 _ hv
  rw [Fin.sum_univ_castSucc] at h2
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at h2
  refine ⟨fun k => ?_, by omega⟩
  have hk := h1 (Fin.castSucc k)
  simpa only [Fin.snoc_castSucc] using hk

lemma shape_restrictLast {d r : ℕ} (hd : 1 ≤ d) {deg : ℕ} {p : MPoly d (r + 1)}
    (hp : Shape deg p) (hzero : derivLast hd p = 0) :
    Shape deg (restrictLast p) := by
  have hne : restrictLast p ≠ 0 := by
    intro hr0
    apply hp.1
    ext u
    by_contra hu
    have hle := (hp.2 u hu).1 (Fin.last r)
    have hu_eq : u = Fin.snoc (α := fun _ => Fin (d + 1)) (fun k => u (Fin.castSucc k)) (u (Fin.last r)) := by
      ext k; cases k using Fin.lastCases with
      | last => simp [Fin.snoc_last]
      | cast j => simp [Fin.snoc_castSucc]
    by_cases h0 : (u (Fin.last r)).val = 0
    · have hl : u (Fin.last r) = ⟨0, Nat.succ_pos d⟩ := Fin.ext h0
      have := congrFun hr0 (fun k => u (Fin.castSucc k))
      dsimp only [restrictLast, Pi.zero_apply] at this
      rw [← hl, ← hu_eq] at this
      exact hu this
    · have hl : u (Fin.last r) = ⟨1, by omega⟩ := Fin.ext (by change (u (Fin.last r)).val = 1; omega)
      have := congrFun hzero (fun k => u (Fin.castSucc k))
      dsimp only [derivLast, Pi.zero_apply] at this
      rw [← hl, ← hu_eq] at this
      exact hu this
  refine ⟨hne, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hp.2 _ hv
  rw [Fin.sum_univ_castSucc] at h2
  simp only [Fin.snoc_last, Fin.snoc_castSucc, add_zero] at h2
  refine ⟨fun k => ?_, h2⟩
  have hk := h1 (Fin.castSucc k)
  simpa only [Fin.snoc_castSucc] using hk

lemma shape_zero_vars {d : ℕ} {deg : ℕ} {p : MPoly d 0}
    (hp : Shape deg p) :
    deg = 0 ∧ evalMPoly p Fin.elim0 ≠ 0 := by
  have hne : p Fin.elim0 ≠ 0 := by
    intro h0; apply hp.1; ext u
    have hu : u = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hu, h0]; rfl
  obtain ⟨_, h2⟩ := hp.2 Fin.elim0 hne
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at h2
  refine ⟨h2.symm, ?_⟩
  unfold evalMPoly
  have huniv : (Finset.univ : Finset (Fin 0 → Fin (d + 1))) = {Fin.elim0} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact funext fun i => Fin.elim0 i
  rw [huniv, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  exact hne

private lemma pow_add_le_two_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (k : ℕ) :
    (u + v) ^ k ≤ 2 ^ k * (u ^ k + v ^ k) := by
  have h1 : u + v ≤ 2 * max u v := by
    have := le_max_left u v
    have := le_max_right u v
    linarith
  have h2 : (u + v) ^ k ≤ (2 * max u v) ^ k := pow_le_pow_left₀ (by linarith) h1 k
  rw [mul_pow] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv]; linarith [pow_nonneg hu k]
  · rw [max_eq_left hvu]; linarith [pow_nonneg hv k]

set_option maxHeartbeats 4000000 in
theorem multi {d : ℕ} (hd : 1 ≤ d) :
    ∀ (r m : ℕ), 2 ≤ m → ∀ (p : Fin m → MPoly d r) (e : Fin m → ℕ),
      (∀ k : Fin m, e k ≤ d - 1) →
      (∀ k : Fin m, Shape (e k) (p k)) →
      ∃ (s_out exp C_A C_M C_H : ℕ) (C_main C_err : ℝ) (c : Fin s_out → ℤ),
        (∀ k, c k ≠ 0) ∧ 2 ≤ s_out ∧ 1 ≤ exp ∧ 1 ≤ C_main ∧ 1 ≤ C_err ∧
        ∀ {N H L₀ M_cut : ℕ},
          1 ≤ N → 1 ≤ H → 2 * H ≤ L₀ → 1 ≤ M_cut →
          ∀ {A : ℝ}, 1 ≤ A →
          ∀ {f : ℤ → ℂ}, SuppTriple N A f →
          ((((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(H : ℤ)) H),
              (N : ℝ)⁻¹ * boxPowR
                  (fun k : Fin m =>
                    (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e k) * L₀)).scale (evalMPoly (p k) h))
                f) ^ exp ≤
            A ^ C_A *
              (C_main * (M_cut : ℝ) ^ C_M *
                ((N : ℝ)⁻¹ * boxPowR
                    (fun i : Fin s_out =>
                      (DirWeight.unifSymm ((6 * H) ^ (d - 1) * L₀)).scale (c i)) f) +
              C_err * ((M_cut : ℝ)⁻¹ + (M_cut : ℝ) ^ C_H * (H : ℝ)⁻¹))
  | 0, m, hm2, p, e, _he, hp => by
    refine ⟨m, 1, 0, 0, 0, 1, 1, fun k => evalMPoly (p k) Fin.elim0,
      fun k => (shape_zero_vars (hp k)).2, hm2, le_rfl, le_rfl, le_rfl, ?_⟩
    intro N H L₀ M_cut hN hH hHL₀ hM A hA f hf
    have hpi0 : Fintype.piFinset (fun _ : Fin 0 => Finset.Icc (-(H : ℤ)) H) = {Fin.elim0} := by
      ext v; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext (fun i => Fin.elim0 i), fun _ i => Fin.elim0 i⟩
    rw [hpi0, Finset.sum_singleton]
    simp only [pow_zero, inv_one, one_mul, pow_one]
    have hdir : (fun k : Fin m =>
        (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e k) * L₀)).scale (evalMPoly (p k) Fin.elim0)) =
        fun k : Fin m => (DirWeight.unifSymm ((6 * H) ^ (d - 1) * L₀)).scale (evalMPoly (p k) Fin.elim0) := by
      ext k
      obtain ⟨he0, _⟩ := shape_zero_vars (hp k)
      rw [he0, Nat.sub_zero]
    rw [hdir]
    have hnn : (0 : ℝ) ≤ (M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹ := by positivity
    linarith
  | r + 1, m, hm2, p, e, he, hp => by
    -- Partition `Fin m` into active (`derivLast hd (p k) ≠ 0`) and passive (`derivLast hd (p k) = 0`)!
    let actList : List (Fin m) := (List.finRange m).filter (fun k => decide (derivLast hd (p k) ≠ 0))
    let passList : List (Fin m) := (List.finRange m).filter (fun k => decide (derivLast hd (p k) = 0))
    let s_act := actList.length
    let q_pass := passList.length
    have hpart : s_act + q_pass = m ∧
        ∃ eP : Fin (s_act + q_pass) ≃ Fin m,
          (∀ j : Fin s_act, eP (Fin.castAdd q_pass j) = actList.get j) ∧
          (∀ u : Fin q_pass, eP (Fin.natAdd s_act u) = passList.get u) := by
      have hna : actList.Nodup := (List.nodup_finRange m).filter _
      have hnp : passList.Nodup := (List.nodup_finRange m).filter _
      have hdisj : ∀ a ∈ actList, ∀ b ∈ passList, a ≠ b := by
        intro a ha b hb hab; subst hab
        have h1 := of_decide_eq_true (List.mem_filter.mp ha).2
        have h2 := of_decide_eq_true (List.mem_filter.mp hb).2
        exact h1 h2
      have hnodup : (actList ++ passList).Nodup := List.nodup_append.mpr ⟨hna, hnp, hdisj⟩
      have hmem : ∀ x : Fin m, x ∈ actList ++ passList := fun x => by
        rw [List.mem_append]
        by_cases h0 : derivLast hd (p x) = 0
        · exact Or.inr (List.mem_filter.mpr ⟨List.mem_finRange x, by simp [h0]⟩)
        · exact Or.inl (List.mem_filter.mpr ⟨List.mem_finRange x, by simp [h0]⟩)
      have hlen : (actList ++ passList).length = m := by
        have hperm : (actList ++ passList).Perm (List.finRange m) :=
          (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange m)).mpr
            fun x => ⟨fun _ => List.mem_finRange x, fun _ => hmem x⟩
        simpa using hperm.length_eq
      have hsum : s_act + q_pass = m := by simpa [s_act, q_pass] using hlen
      let fn : Fin (s_act + q_pass) → Fin m := fun x =>
        (actList ++ passList).get ⟨x.val, by rw [List.length_append]; exact x.isLt⟩
      have hinj : Function.Injective fn := fun x₁ x₂ h =>
        Fin.ext (by simpa using congrArg Fin.val ((List.Nodup.get_inj_iff hnodup).mp h))
      have hbij : Function.Bijective fn :=
        (Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, by simp [hsum]⟩
      refine ⟨hsum, Equiv.ofBijective fn hbij, ?_, ?_⟩
      · intro j; change (actList ++ passList).get ⟨j.val, _⟩ = actList.get j
        exact List.getElem_append_left j.isLt
      · intro u; change (actList ++ passList).get ⟨s_act + u.val, _⟩ = passList.get u
        simp [s_act]
    obtain ⟨hsum_part, eP, heP_a, heP_p⟩ := hpart
    -- The affine step keeps the passive polynomials and differentiates the active ones.
    obtain ⟨d_dep, d_pass, exp₁, C_A1, depJ, passU, hge2, hge_sact, hsurj_pass, hexp₁, haff⟩ :=
      affine_concat_step s_act q_pass (by omega)
    let p_next : Fin (d_dep + d_pass) → MPoly d r :=
      Fin.append
        (fun k : Fin d_dep => derivLast hd (p (actList.get (depJ k))))
        (fun u : Fin d_pass => restrictLast (p (passList.get (passU u))))
    let e_next : Fin (d_dep + d_pass) → ℕ :=
      Fin.append
        (fun k : Fin d_dep => e (actList.get (depJ k)) - 1)
        (fun u : Fin d_pass => e (passList.get (passU u)))
    have he_next : ∀ k : Fin (d_dep + d_pass), e_next k ≤ d - 1 := fun k => by
      cases k using Fin.addCases with
      | left j => simp only [e_next, Fin.append_left]; exact (Nat.sub_le _ 1).trans (he _)
      | right u => simp only [e_next, Fin.append_right]; exact he _
    have hp_next : ∀ k : Fin (d_dep + d_pass), Shape (e_next k) (p_next k) := fun k => by
      cases k using Fin.addCases with
      | left j =>
        simp only [e_next, p_next, Fin.append_left]
        have hne := of_decide_eq_true (List.mem_filter.mp (List.get_mem _ (depJ j))).2
        exact (shape_derivLast hd (hp _) hne).2
      | right u =>
        simp only [e_next, p_next, Fin.append_right]
        have h0 := of_decide_eq_true (List.mem_filter.mp (List.get_mem _ (passU u))).2
        exact shape_restrictLast hd (hp _) h0
    -- Apply IH for `r` variables!
    obtain ⟨s_out, exp₂, C_A2, C_M2, C_H2, C_main2, C_err2, c, hc, hsq_out, hexp₂, hCm2, hCe2, hIH⟩ :=
      multi hd r (d_dep + d_pass) hge2 p_next e_next he_next hp_next
    -- Exponent `P_pow` so that `M_cut^(4 * d_dep * exp₂)` cancels cleanly against `(M_cut ^ P_pow)⁻¹`!
    let P_pow : ℕ := 4 * d_dep * exp₂ + 1
    let C_A_tot : ℕ := C_A1 * exp₂ + C_A2
    let C_M_tot : ℕ := 4 * d_dep * exp₂ + P_pow * C_M2
    let C_H_tot : ℕ := 4 * d_dep * exp₂ + P_pow * C_H2
    let C_main_tot : ℝ := 2 ^ exp₂ * (80 : ℝ) ^ (2 * d_dep * exp₂) * C_main2
    let C_err_tot : ℝ :=
      2 ^ exp₂ * (80 : ℝ) ^ (2 * d_dep * exp₂) * C_err2 +
      2 ^ exp₂ * (10 * (d_dep : ℝ)) ^ exp₂ * 2 ^ exp₂
    have hCm_tot : 1 ≤ C_main_tot := by
      have h2 : (1 : ℝ) ≤ 2 ^ exp₂ := one_le_pow₀ (by norm_num)
      have h80 : (1 : ℝ) ≤ (80 : ℝ) ^ (2 * d_dep * exp₂) := one_le_pow₀ (by norm_num)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h80) hCm2
    have hCe_tot : 1 ≤ C_err_tot := by
      have h1 : (1 : ℝ) ≤ 2 ^ exp₂ * (80 : ℝ) ^ (2 * d_dep * exp₂) * C_err2 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))) hCe2
      have h2 : (0 : ℝ) ≤ 2 ^ exp₂ * (10 * (d_dep : ℝ)) ^ exp₂ * 2 ^ exp₂ := by positivity
      linarith
    refine ⟨s_out, exp₁ * exp₂, C_A_tot, C_M_tot, C_H_tot, C_main_tot, C_err_tot,
      c, hc, hsq_out, Nat.mul_pos hexp₁ hexp₂, hCm_tot, hCe_tot, ?_⟩
    intro N H L₀ M_cut hN hH hHL₀ hM A hA f hf
    set I := Finset.Icc (-(H : ℤ)) (H : ℤ)
    have hIcard : I.card = 2 * H + 1 := by rw [Int.card_Icc]; omega
    set P_r := Fintype.piFinset (fun _ : Fin r => I)
    have hPr_card : P_r.card = (2 * H + 1) ^ r := by simp [P_r, Fintype.card_piFinset, hIcard]
    obtain ⟨B_supp, _, _, hBsupp⟩ := hf.2
    -- Split `∑ v ∈ I^(r+1)` into `∑ h ∈ I^r, ∑ a ∈ I` via `Fin.snoc`!
    let Es : (Fin (r + 1) → ℤ) ≃ (Fin r → ℤ) × ℤ :=
      { toFun := fun v => (fun k => v (Fin.castSucc k), v (Fin.last r))
        invFun := fun q => Fin.snoc (α := fun _ => ℤ) q.1 q.2
        left_inv := fun v => by
          ext k; cases k using Fin.lastCases with
          | last => simp [Fin.snoc_last]
          | cast j => simp [Fin.snoc_castSucc]
        right_inv := fun ⟨h, a⟩ => by ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last] }
    have hpi_split : Fintype.piFinset (fun _ : Fin (r + 1) => I) = (P_r ×ˢ I).map Es.symm.toEmbedding := by
      ext v
      simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply, P_r]
      constructor
      · intro hv
        exact ⟨(fun k => v (Fin.castSucc k), v (Fin.last r)),
          ⟨fun k => hv _, hv _⟩, Es.left_inv v⟩
      · rintro ⟨⟨h, a⟩, ⟨hh, ha⟩, rfl⟩ k
        dsimp only [Es, Equiv.coe_fn_symm_mk]
        cases k using Fin.lastCases with
        | last => simpa [Fin.snoc_last] using ha
        | cast j => simpa [Fin.snoc_castSucc] using hh j
    let G_inner : (Fin r → ℤ) → ℝ := fun h =>
      ((2 * H + 1 : ℕ) : ℝ)⁻¹ * ∑ a ∈ I, (N : ℝ)⁻¹ * boxPowR
          (fun k : Fin m =>
            (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e k) * L₀)).scale
              (evalMPoly (p k) (Fin.snoc (α := fun _ => ℤ) h a))) f
    have hsplit_avg :
        (((2 * H + 1 : ℕ) : ℝ) ^ (r + 1))⁻¹ *
          ∑ v ∈ Fintype.piFinset (fun _ : Fin (r + 1) => I),
            (N : ℝ)⁻¹ * boxPowR
                (fun k : Fin m =>
                  (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e k) * L₀)).scale (evalMPoly (p k) v)) f =
        (((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h ∈ P_r, G_inner h := by
      rw [hpi_split, Finset.sum_map, Finset.sum_product]
      have hpow : (((2 * H + 1 : ℕ) : ℝ) ^ (r + 1))⁻¹ =
          (((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ((2 * H + 1 : ℕ) : ℝ)⁻¹ := by
        rw [pow_succ, mul_inv]
      rw [hpow, mul_assoc, Finset.mul_sum]
      congr 1
    have hG_nn : ∀ h ∈ P_r, 0 ≤ G_inner h := fun h _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ =>
        mul_nonneg (by positivity) (boxPowR_nonneg (by omega) _ hBsupp))
    -- Apply Jensen `sum_mul_pow_le_of_prob` to pull `^ exp₁` inside `∑ h ∈ P_r`!
    have hJ1 :
        ((((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h ∈ P_r, G_inner h) ^ exp₁ ≤
        (((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h ∈ P_r, (G_inner h) ^ exp₁ := by
      have hW_sum : ∑ _h ∈ P_r, (((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, hPr_card, Nat.cast_pow,
          mul_inv_cancel₀ (by positivity)]
      have hj := sum_mul_pow_le_of_prob P_r (fun _ => (((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹)
        (fun _ _ => by positivity) hW_sum G_inner hG_nn exp₁
      simpa only [← Finset.mul_sum] using hj
    -- Apply `haff` pointwise for each `h ∈ P_r`!
    have hpt_aff : ∀ h ∈ P_r,
        (G_inner h) ^ exp₁ ≤
          A ^ C_A1 *
            ((80 * (M_cut : ℝ) * (M_cut : ℝ)) ^ (2 * d_dep) *
              ((N : ℝ)⁻¹ * boxPowR
                  (fun k : Fin (d_dep + d_pass) =>
                    (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e_next k) * L₀)).scale
                      (evalMPoly (p_next k) h)) f) +
            (d_dep : ℝ) * (1 / (M_cut : ℝ) + 1 / (H : ℝ) + 8 / (M_cut : ℝ))) := by
      intro h _
      let L_act : Fin s_act → ℕ := fun j => (6 * H) ^ ((d - 1) - e (actList.get j)) * L₀
      have hL_act : ∀ j : Fin s_act, 2 * H ≤ L_act j := fun j =>
        hHL₀.trans (Nat.le_mul_of_pos_left L₀ (Nat.pow_pos (by omega)))
      let A_act : Fin s_act → ℤ := fun j => evalMPoly (derivLast hd (p (actList.get j))) h
      let B_act : Fin s_act → ℤ := fun j => evalMPoly (restrictLast (p (actList.get j))) h
      let L_pass : Fin q_pass → DirWeight :=
          (fun u : Fin q_pass =>
            (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e (passList.get u)) * L₀)).scale
              (evalMPoly (restrictLast (p (passList.get u))) h))
      have hG_eq : G_inner h =
          ((2 * H + 1 : ℕ) : ℝ)⁻¹ * ∑ a ∈ I, (N : ℝ)⁻¹ *
            boxPowR (Fin.append (fun j => (DirWeight.unifSymm (L_act j)).scale (A_act j * a + B_act j)) L_pass) f := by
        dsimp only [G_inner]
        refine congrArg (((2 * H + 1 : ℕ) : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun a _ =>
          congrArg ((N : ℝ)⁻¹ * ·) ?_)
        have hcomp :
            Fin.append (fun j => (DirWeight.unifSymm (L_act j)).scale (A_act j * a + B_act j)) L_pass =
              (fun k : Fin m =>
                (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e k) * L₀)).scale
                  (evalMPoly (p k) (Fin.snoc (α := fun _ => ℤ) h a))) ∘ eP := by
          funext i
          cases i using Fin.addCases with
          | left j =>
            simp only [Function.comp_apply, Fin.append_left, heP_a, peel hd (hp (actList.get j))]
            rfl
          | right u =>
            have h0 := of_decide_eq_true (List.mem_filter.mp (List.get_mem _ u)).2
            simp only [Function.comp_apply, Fin.append_right, heP_p, peel hd (hp (passList.get u)),
              h0, evalMPoly_zero, zero_mul, zero_add]
            rfl
        exact (boxPowR_equiv eP _ f).symm.trans (congrArg (fun ν => boxPowR ν f) hcomp.symm)
      rw [hG_eq]
      have h1 := haff hN hH hM hM hA L_act hL_act A_act B_act L_pass hf
      refine h1.trans (le_of_eq ?_)
      refine congrArg (A ^ C_A1 * ·) (congrArg (· + (d_dep : ℝ) * (1 / (M_cut : ℝ) + 1 / (H : ℝ) + 8 / (M_cut : ℝ)))
        (congrArg ((80 * (M_cut : ℝ) * (M_cut : ℝ)) ^ (2 * d_dep) * ·) (congrArg ((N : ℝ)⁻¹ * ·) ?_)))
      have hcomp_out :
            (fun k : Fin (d_dep + d_pass) =>
              (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e_next k) * L₀)).scale
                (evalMPoly (p_next k) h)) =
          (Fin.append
            (fun k : Fin d_dep => (DirWeight.unifSymm (6 * H * L_act (depJ k))).scale (A_act (depJ k)))
            (fun u : Fin d_pass => L_pass (passU u))) := by
        funext i
        cases i using Fin.addCases with
        | left j =>
          simp only [p_next, e_next, L_act, A_act, Fin.append_left]
          have hne := of_decide_eq_true (List.mem_filter.mp (List.get_mem _ (depJ j))).2
          have h1e := (shape_derivLast hd (hp _) hne).1
          have hle_e := he (actList.get (depJ j))
          have hexp_eq : 6 * H * ((6 * H) ^ ((d - 1) - e (actList.get (depJ j))) * L₀) =
              (6 * H) ^ ((d - 1) - (e (actList.get (depJ j)) - 1)) * L₀ := by
            have hsub : (d - 1) - (e (actList.get (depJ j)) - 1) =
                ((d - 1) - e (actList.get (depJ j))) + 1 := by omega
            rw [hsub, pow_succ']; ring
          rw [hexp_eq]
        | right u => simp only [p_next, e_next, Fin.append_right]; rfl
      exact congrArg (fun ν => boxPowR ν f) hcomp_out.symm
    -- Average `hpt_aff` over `h ∈ P_r`!
    set Avg_next := (((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ *
      ∑ h ∈ P_r, (N : ℝ)⁻¹ * boxPowR
          (fun k : Fin (d_dep + d_pass) =>
            (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e_next k) * L₀)).scale
              (evalMPoly (p_next k) h)) f
    have hAvg_nn : 0 ≤ Avg_next :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun h _ =>
        mul_nonneg (by positivity) (boxPowR_nonneg (by omega) _ hBsupp))
    have hstep1 :
        ((((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h ∈ P_r, G_inner h) ^ exp₁ ≤
        A ^ C_A1 * ((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep) * Avg_next +
          (10 * (d_dep : ℝ)) * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹)) := by
      refine hJ1.trans ?_
      calc (((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h ∈ P_r, (G_inner h) ^ exp₁
          ≤ (((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h ∈ P_r,
              (A ^ C_A1 * ((80 * (M_cut : ℝ) * (M_cut : ℝ)) ^ (2 * d_dep) *
                ((N : ℝ)⁻¹ * boxPowR
                    (fun k : Fin (d_dep + d_pass) =>
                      (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e_next k) * L₀)).scale
                        (evalMPoly (p_next k) h)) f) +
                (d_dep : ℝ) * (1 / (M_cut : ℝ) + 1 / (H : ℝ) + 8 / (M_cut : ℝ)))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_aff) (by positivity)
        _ = A ^ C_A1 * ((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep) * Avg_next +
              (d_dep : ℝ) * (9 * (M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              nsmul_eq_mul, hPr_card, Nat.cast_pow]
            have hne : ((2 * H + 1 : ℕ) : ℝ) ^ r ≠ 0 := by positivity
            have hsq : 80 * (M_cut : ℝ) * (M_cut : ℝ) = 80 * (M_cut : ℝ) ^ 2 := by ring
            have hAvg_mul :
                ∑ h ∈ P_r, (N : ℝ)⁻¹ * boxPowR
                    (fun k : Fin (d_dep + d_pass) =>
                      (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e_next k) * L₀)).scale
                        (evalMPoly (p_next k) h)) f =
                ((2 * H + 1 : ℕ) : ℝ) ^ r * Avg_next := by
              dsimp only [Avg_next]
              rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
            rw [hsq, hAvg_mul]
            field_simp; ring
        _ ≤ A ^ C_A1 * ((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep) * Avg_next +
              (10 * (d_dep : ℝ)) * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
            have hMnn : (0 : ℝ) ≤ (M_cut : ℝ)⁻¹ := by positivity
            have hHnn : (0 : ℝ) ≤ (H : ℝ)⁻¹ := by positivity
            have hdnn : (0 : ℝ) ≤ (d_dep : ℝ) := Nat.cast_nonneg _
            nlinarith only [hMnn, hHnn, hdnn]
    -- Raise `hstep1` to `exp₂` and apply IH with `M_cut' = M_cut ^ P_pow`!
    let M_cut' : ℕ := M_cut ^ P_pow
    have hM' : 1 ≤ M_cut' := Nat.pow_pos hM
    have hIH_app := hIH hN hH hHL₀ hM' hA hf
    have hM'_cast : (M_cut' : ℝ) = (M_cut : ℝ) ^ P_pow := Nat.cast_pow M_cut P_pow
    rw [hsplit_avg, pow_mul]
    have hlhs_nn : 0 ≤ ((((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h ∈ P_r, G_inner h) ^ exp₁ :=
      pow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg hG_nn)) _
    have hpow2 :
        (((((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h ∈ P_r, G_inner h) ^ exp₁) ^ exp₂ ≤
        (A ^ C_A1) ^ exp₂ *
          (2 ^ exp₂ * ((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep * exp₂) * Avg_next ^ exp₂ +
            (10 * (d_dep : ℝ)) ^ exp₂ * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹) ^ exp₂)) := by
      calc _ ≤ (A ^ C_A1 * ((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep) * Avg_next +
                (10 * (d_dep : ℝ)) * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹))) ^ exp₂ :=
              pow_le_pow_left₀ hlhs_nn hstep1 exp₂
        _ = (A ^ C_A1) ^ exp₂ * (((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep) * Avg_next +
              (10 * (d_dep : ℝ)) * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹)) ^ exp₂) := mul_pow _ _ _
        _ ≤ (A ^ C_A1) ^ exp₂ * (2 ^ exp₂ *
              (((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep) * Avg_next) ^ exp₂ +
               ((10 * (d_dep : ℝ)) * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹)) ^ exp₂)) :=
            mul_le_mul_of_nonneg_left (pow_add_le_two_pow (by positivity) (by positivity) exp₂) (by positivity)
        _ = _ := by
            rw [mul_pow ((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep)) Avg_next exp₂,
              ← pow_mul (80 * (M_cut : ℝ) ^ 2) (2 * d_dep) exp₂,
              mul_pow (10 * (d_dep : ℝ)) ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹) exp₂]
    refine hpow2.trans ?_
    have herr_pow : ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹) ^ exp₂ ≤ 2 ^ exp₂ * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹) := by
      have hle2 : ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹) ^ exp₂ ≤
          2 ^ exp₂ * (((M_cut : ℝ)⁻¹) ^ exp₂ + ((H : ℝ)⁻¹) ^ exp₂) :=
        pow_add_le_two_pow (by positivity) (by positivity) exp₂
      have hM1 : ((M_cut : ℝ)⁻¹) ^ exp₂ ≤ (M_cut : ℝ)⁻¹ :=
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hM)) (by omega)
      have hH1 : ((H : ℝ)⁻¹) ^ exp₂ ≤ (H : ℝ)⁻¹ :=
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hH)) (by omega)
      exact hle2.trans (mul_le_mul_of_nonneg_left (add_le_add hM1 hH1) (by positivity))
    have h1leA2 : (1 : ℝ) ≤ A ^ C_A2 := one_le_pow₀ hA
    have hM_cancel : (M_cut : ℝ) ^ (4 * d_dep * exp₂) * (M_cut' : ℝ)⁻¹ = (M_cut : ℝ)⁻¹ := by
      rw [hM'_cast]
      have hP : P_pow = 4 * d_dep * exp₂ + 1 := rfl
      rw [hP, pow_succ, mul_inv]
      have hne : (M_cut : ℝ) ^ (4 * d_dep * exp₂) ≠ 0 := by positivity
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hM_split : (80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep * exp₂) =
        (80 : ℝ) ^ (2 * d_dep * exp₂) * (M_cut : ℝ) ^ (4 * d_dep * exp₂) := by
      rw [mul_pow, ← pow_mul]
      congr 1; ring
    have hM_ge1 : (1 : ℝ) ≤ (M_cut : ℝ) ^ C_H_tot := one_le_pow₀ (by exact_mod_cast hM)
    have hM_main_pow : (M_cut : ℝ) ^ (4 * d_dep * exp₂) * (M_cut' : ℝ) ^ C_M2 = (M_cut : ℝ) ^ C_M_tot := by
      rw [hM'_cast, ← pow_mul, ← pow_add]
    have hM_H_pow : (M_cut : ℝ) ^ (4 * d_dep * exp₂) * (M_cut' : ℝ) ^ C_H2 = (M_cut : ℝ) ^ C_H_tot := by
      rw [hM'_cast, ← pow_mul, ← pow_add]
    have hA_comb : (A ^ C_A1) ^ exp₂ * A ^ C_A2 = A ^ C_A_tot := by
      rw [← pow_mul, ← pow_add]
    set BoxFinal := (N : ℝ)⁻¹ * boxPowR
        (fun i : Fin s_out => (DirWeight.unifSymm ((6 * H) ^ (d - 1) * L₀)).scale (c i)) f
    calc (A ^ C_A1) ^ exp₂ *
          (2 ^ exp₂ * ((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep * exp₂) * Avg_next ^ exp₂ +
            (10 * (d_dep : ℝ)) ^ exp₂ * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹) ^ exp₂))
        ≤ (A ^ C_A1) ^ exp₂ *
            (2 ^ exp₂ * ((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep * exp₂) *
              (A ^ C_A2 * (C_main2 * (M_cut' : ℝ) ^ C_M2 * BoxFinal +
                C_err2 * ((M_cut' : ℝ)⁻¹ + (M_cut' : ℝ) ^ C_H2 * (H : ℝ)⁻¹))) +
              A ^ C_A2 * ((10 * (d_dep : ℝ)) ^ exp₂ * (2 ^ exp₂ * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)) (by positivity)
          · exact mul_le_mul_of_nonneg_left hIH_app (by positivity)
          · calc (10 * (d_dep : ℝ)) ^ exp₂ * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹) ^ exp₂
                ≤ (10 * (d_dep : ℝ)) ^ exp₂ * (2 ^ exp₂ * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹)) :=
                  mul_le_mul_of_nonneg_left herr_pow (by positivity)
              _ ≤ A ^ C_A2 * ((10 * (d_dep : ℝ)) ^ exp₂ * (2 ^ exp₂ * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹))) :=
                  le_mul_of_one_le_left (by positivity) h1leA2
      _ = A ^ C_A_tot *
            (C_main_tot * (M_cut : ℝ) ^ C_M_tot * BoxFinal +
            (2 ^ exp₂ * (80 : ℝ) ^ (2 * d_dep * exp₂) * C_err2) *
              ((M_cut : ℝ)⁻¹ + (M_cut : ℝ) ^ C_H_tot * (H : ℝ)⁻¹) +
            (2 ^ exp₂ * (10 * (d_dep : ℝ)) ^ exp₂ * 2 ^ exp₂) * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹)) := by
          rw [hM_split, ← hA_comb]
          dsimp only [C_main_tot]
          calc _ = ((A ^ C_A1) ^ exp₂ * A ^ C_A2) *
              (2 ^ exp₂ * (80 : ℝ) ^ (2 * d_dep * exp₂) * C_main2 *
                ((M_cut : ℝ) ^ (4 * d_dep * exp₂) * (M_cut' : ℝ) ^ C_M2) * BoxFinal +
              (2 ^ exp₂ * (80 : ℝ) ^ (2 * d_dep * exp₂) * C_err2) *
                ((M_cut : ℝ) ^ (4 * d_dep * exp₂) * (M_cut' : ℝ)⁻¹ +
                 (M_cut : ℝ) ^ (4 * d_dep * exp₂) * (M_cut' : ℝ) ^ C_H2 * (H : ℝ)⁻¹) +
              (2 ^ exp₂ * (10 * (d_dep : ℝ)) ^ exp₂ * 2 ^ exp₂) * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹)) := by ring
            _ = _ := by rw [hM_main_pow, hM_cancel, hM_H_pow]
      _ ≤ A ^ C_A_tot *
            (C_main_tot * (M_cut : ℝ) ^ C_M_tot * BoxFinal +
            C_err_tot * ((M_cut : ℝ)⁻¹ + (M_cut : ℝ) ^ C_H_tot * (H : ℝ)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hH_le : (M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹ ≤ (M_cut : ℝ)⁻¹ + (M_cut : ℝ) ^ C_H_tot * (H : ℝ)⁻¹ := by
            exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hM_ge1)
          have h2le :
              (2 ^ exp₂ * (10 * (d_dep : ℝ)) ^ exp₂ * 2 ^ exp₂) * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹) ≤
              (2 ^ exp₂ * (10 * (d_dep : ℝ)) ^ exp₂ * 2 ^ exp₂) * ((M_cut : ℝ)⁻¹ + (M_cut : ℝ) ^ C_H_tot * (H : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hH_le (by positivity)
          dsimp only [C_err_tot]
          linarith

/-- For each starting point of the small interval there is a translate
covering x. Averaging over these translates gives a uniform lower bound. -/
lemma smooth_lower (α : DirWeight) (R : ℕ) (x : ℤ)
    (hx : ∀ a ∈ α.supp, |x - a| ≤ (R : ℤ)) :
    1 / ((2 * R + 1 : ℕ) : ℝ) ≤ (α.add (DirWeight.unifSymm R)).w x := by
  let β := DirWeight.unifSymm R
  let S := (α.supp ×ˢ β.supp).filter (fun p => p.1 + p.2 = x)
  let φ : ℤ ↪ ℤ × ℤ := ⟨fun a => (a, x - a), fun _ _ h => congrArg Prod.fst h⟩
  have hsub : α.supp.map φ ⊆ S := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨ha, Finset.mem_Icc.mpr (abs_le.mp (hx a ha))⟩, by change a + (x - a) = x; ring⟩
  change _ ≤ ∑ p ∈ S, α.w p.1 * β.w p.2
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => mul_nonneg (α.nonneg p.1) (β.nonneg p.2)))
  rw [Finset.sum_map]
  have hw (a : ℤ) (ha : a ∈ α.supp) : β.w (x-a) = 1 / ((2 * R + 1 : ℕ) : ℝ) := by
    have hm := Finset.mem_Icc.mpr (abs_le.mp (hx a ha))
    have hcard : (Finset.Icc (-(R : ℤ)) R).card = 2 * R + 1 := by rw [Int.card_Icc]; omega
    simp only [β, DirWeight.unifSymm, DirWeight.unifIcc, DirWeight.unif, ite_eq_left hm, hcard]
  change _ ≤ ∑ a ∈ α.supp, α.w a * β.w (x-a)
  rw [Finset.sum_congr rfl (fun a ha => congrArg (α.w a * ·) (hw a ha)),
    ← Finset.sum_mul, α.sum_eq_one, one_mul]

lemma dilate_dom {R C : ℕ} {c : ℤ} (hc : c ≠ 0) (hC : c.natAbs ≤ C)
    (α : DirWeight) (hα : ∀ a ∈ α.supp, |a| ≤ (R : ℤ)) (x : ℤ) :
    ((DirWeight.unifSymm R).scale c).w x ≤
      ((C : ℝ) + 1) * (α.add (DirWeight.unifSymm ((C+1)*R))).w x := by
  let μ := (DirWeight.unifSymm R).scale c
  by_cases hm : x ∈ μ.supp
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hm
    have hval : μ.w (c*y) = 1 / ((2 * R + 1 : ℕ) : ℝ) := by
      unfold μ DirWeight.scale DirWeight.map
      dsimp only
      rw [Finset.sum_eq_single y]
      · have hcard : (Finset.Icc (-(R : ℤ)) R).card = 2 * R + 1 := by rw [Int.card_Icc]; omega
        change y ∈ Finset.Icc (-(R : ℤ)) R at hy
        simp only [DirWeight.unifSymm, DirWeight.unifIcc, DirWeight.unif, ite_eq_left hy, hcard]
      · intro z hz hzy
        exact (hzy (mul_left_cancel₀ hc (Finset.mem_filter.mp hz).2)).elim
      · exact fun h => (h (Finset.mem_filter.mpr ⟨hy, rfl⟩)).elim
    have hxy : |c*y| ≤ (C : ℤ) * R := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr (by omega)) (abs_le.mpr (Finset.mem_Icc.mp hy)) (abs_nonneg _) (by omega)
    have hb : ∀ a ∈ α.supp, |c*y-a| ≤ (((C+1)*R : ℕ) : ℤ) := by
      intro a ha
      push_cast
      rw [add_mul, one_mul]
      exact (abs_sub _ _).trans (add_le_add hxy (hα a ha))
    rw [show ((DirWeight.unifSymm R).scale c).w (c*y) = _ from hval]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (smooth_lower _ _ _ hb) (by positivity))
    push_cast
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) C]
  · exact (μ.zero_of_not_mem x hm).le.trans
      (mul_nonneg (by positivity) (DirWeight.nonneg _ _))

lemma shorten {s R J C : ℕ} (hs : 2 ≤ s) (hJ : 1 ≤ J) (hJR : J ≤ R)
    (c : Fin s → ℤ) (hc : ∀ i, c i ≠ 0) (hC : ∀ i, (c i).natAbs ≤ C)
    {B : Finset ℤ} {g : ℤ → ℂ} (hg : SupportedOn B g) :
    boxPowR (fun i => (DirWeight.unifSymm R).scale (c i)) g ≤
      (((C : ℝ) + 1) ^ 2) ^ s * boxPowR
        (fun _ : Fin s => (DirWeight.unifIcc 1 (J : ℤ) (by omega)).scale (1 : ℤ)) g := by
  let α := (DirWeight.unifIcc 1 (J : ℤ) (by omega)).scale (1 : ℤ)
  have hα : ∀ a ∈ α.supp, |a| ≤ (R : ℤ) := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    change x ∈ Finset.Icc (1 : ℤ) J at hx
    rw [Finset.mem_Icc] at hx
    rw [one_mul]
    exact abs_le.mpr (by omega)
  let β := DirWeight.unifSymm ((C+1)*R)
  have h := boxPowR_enlarge hs (fun i => (DirWeight.unifSymm R).scale (c i))
    (fun _ => α.add β) (fun _ => (C : ℝ) + 1) (fun _ => by positivity)
    (fun i => dilate_dom (hc i) (hC i) α hα) hg
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (boxPowR_trim_add (by omega : 1 ≤ s) (fun _ => α) (fun _ => β) hg) (by positivity))

lemma per_delta {M L N : ℕ} (hNL : N ≤ L) (hLM : L ≤ M) (f : ℕ → ℂ)
    {h : ℤ} (hh : h ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)) :
    periodizeIcc (5*M+1) 1 L (delta1 h (cut L f)) =
      zDelta1 (h : Cyc M) (padded M L f) := by
  have hSupp : SupportedOn (Finset.Icc (1 : ℤ) (1 + (L : ℤ) - 1)) (cut L f) := by
    intro n hn
    rw [show 1 + (L : ℤ) - 1 = L by ring] at hn
    exact ite_eq_right hn
  rw [Finset.mem_Icc] at hh
  funext z
  by_cases hz : z.val < L
  · have he := periodizeIcc_add_int (M := 5*M+1) (L := L) (B := N)
      (a := 1) hSupp (by omega) hz (d := h) (abs_le.mpr (by omega))
    rw [ZMod.natCast_zmod_val] at he
    unfold zDelta1 padded
    rw [he]
    simp only [periodizeIcc, ite_eq_left hz, delta1]
  · simp only [periodizeIcc, zDelta1, padded, ite_eq_right hz, zero_mul]

/- Keep the full power of the box moment. The common length is at most
M / s, which leaves room for all s increments in the padded group. -/
set_option maxHeartbeats 800000 in
lemma embed {s M L R C : ℕ} (hs : 2 ≤ s) (hsM : s ≤ M)
    (hL : 1 ≤ L) (hLM : L ≤ M) (hR : 1 ≤ R)
    (c : Fin s → ℤ) (hc : ∀ i, c i ≠ 0) (hC : ∀ i, (c i).natAbs ≤ C)
    {t : ℝ} (ht : 6 ≤ t) (hst : 2 * (s : ℝ) ≤ t) (hMR : (M : ℝ) ≤ t * R)
    {g : ℤ → ℂ} (hg : SupportedOn (Finset.Icc (1 : ℤ) (1 + (L : ℤ) - 1)) g) :
    (M : ℝ)⁻¹ * boxPowR (fun i => (DirWeight.unifSymm R).scale (c i)) g ≤
      (6 * (((C : ℝ) + 1)^2)^s) * t^(2*s) *
        gU (5*M+1) s (periodizeIcc (5*M+1) 1 L g) := by
  let J := min R (M / s)
  have hs0 : 0 < s := by omega
  have hJ : 1 ≤ J := le_min hR (Nat.div_pos hsM hs0)
  have hpad : L + 2*s*1*J < 5*M+1 := by
    have hsj := (Nat.mul_le_mul_left s (min_le_right R (M/s))).trans (Nat.mul_div_le M s)
    rw [mul_one, mul_assoc]
    change s*J ≤ M at hsj
    omega
  have hMJ : (M : ℝ) ≤ t * J := by
    rcases le_total R (M / s) with h | h
    · simpa only [J, min_eq_left h] using hMR
    · have h0 : M < (M / s + 1) * s := (Nat.div_lt_iff_lt_mul hs0).mp (by omega)
      have h1 : 1 ≤ M/s := Nat.div_pos hsM hs0
      have h2 : M ≤ 2*s*(M/s) := by
        calc M ≤ (M/s+1)*s := h0.le
             _ ≤ (2*(M/s))*s := Nat.mul_le_mul_right _ (by omega)
             _ = _ := by ring
      rw [show J = M / s from min_eq_right h]
      exact (show (M : ℝ) ≤ 2*s*((M/s : ℕ) : ℝ) by exact_mod_cast h2).trans
        (mul_le_mul_of_nonneg_right hst (by positivity))
  let Z := 5*M+1
  have hM : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hZ : (Z : ℝ) ≤ 6*M := by exact_mod_cast (show Z ≤ 6*M by unfold Z; omega)
  have hr : (Z : ℝ) / J ≤ t^2 := by
    rw [div_le_iff₀ (by positivity), sq, mul_assoc]
    exact hZ.trans (mul_le_mul ht hMJ hM.le (by linarith))
  have hp := boxPowR_le_gU_zmod (M := 5*M+1) (a := 1) (q₀ := 1) hs hL
    (by decide) hJ hpad hg
  dsimp only [Nat.cast_one] at hp
  have hshort := shorten hs hJ (min_le_left R (M/s)) c hc hC hg
  let K := (((C : ℝ) + 1)^2)^s
  let G := gU (5*M+1) s (periodizeIcc (5*M+1) 1 L g)
  have hG : 0 ≤ G := (gUC_real_nonneg _ _ hs _).2
  have hz0 : 0 < (Z : ℝ) := by unfold Z; positivity
  refine (mul_le_mul_of_nonneg_left hshort (inv_nonneg.mpr hM.le)).trans ?_
  let X := boxPowR (fun _ : Fin s =>
    (DirWeight.unifIcc 1 (J : ℤ) (by omega)).scale (1 : ℤ)) g
  change (M : ℝ)⁻¹ * (K * X) ≤ 6*K*t^(2*s)*G
  calc
    _ = ((Z : ℝ) / M * K) * ((Z : ℝ)⁻¹ * X) := by field_simp
    _ ≤ ((Z : ℝ) / M * K) * (((Z : ℝ) / J)^s * G) :=
      mul_le_mul_of_nonneg_left hp (by unfold K; positivity)
    _ ≤ (6 * K) * ((t^2)^s * G) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ((div_le_iff₀ hM).mpr hZ) (by unfold K; positivity))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr s) hG)
        (by positivity) (by unfold K; positivity)
    _ = _ := by rw [pow_mul]; ring

lemma threshold {w u : ℝ} {M n : ℕ} (hw : 1 ≤ w) (hu : 1 ≤ u)
    (hM : 1 ≤ M) (h : (n : ℝ) * w * u < Real.log (Real.log M)) :
    Real.exp (w*u) ^ n < M := by
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hp : 0 < (M : ℝ) := by linarith
  rw [← Real.exp_nat_mul, ← mul_assoc, ← Real.lt_log_iff_exp_lt hp]
  have hpos : 0 < Real.log M := by
    have h0 := Real.log_nonneg hm
    have hw0 : 0 ≤ (n : ℝ) * w * u := by positivity
    exact lt_of_le_of_ne h0 (fun he => by rw [← he, Real.log_zero] at h; linarith)
  exact h.trans_le (by linarith [Real.log_le_sub_one_of_pos hpos])

lemma scale_bound {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (hd : 1 ≤ PolyDeg P)
    {H N : ℕ} (hH : 1 ≤ H) (hHY : H ≤ height P N)
    {u w : ℝ} (hu : 1 ≤ u) (hY : (height P N : ℝ) * Real.exp (-u) ≤ H)
    (hw : (PolyDeg P : ℝ) + (polyScale P : ℝ) * 2 ^ PolyDeg P ≤ w) :
    (spanSize P N : ℝ) ≤ Real.exp (w*u) * (H : ℝ) ^ PolyDeg P := by
  let d := PolyDeg P
  let Y := height P N
  have h₁ : (1 : ℝ) ≤ Y := by exact_mod_cast hH.trans hHY
  have h₂ : (N : ℝ) ^ (1 / (d : ℝ)) < (Y : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₃ : (N : ℝ) ^ (1 / (d : ℝ)) ≤ 2 * (Y : ℝ) := by linarith
  have hn := pow_le_pow_left₀ (by positivity) h₃ d
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by unfold d; omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N), one_div_mul_cancel hd0,
    Real.rpow_one, mul_pow] at hn
  have hy : (Y : ℝ) ≤ Real.exp u * H := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm] at hY
    exact hY
  have hscale : (polyScale P : ℝ) * 2^d ≤ Real.exp ((w - d)*u) := by
    have h0 : (polyScale P : ℝ) * 2^d ≤ w - d := by dsimp [d]; linarith
    have h1 := le_mul_of_one_le_right ((by positivity : 0 ≤ (polyScale P : ℝ) * 2^d).trans h0) hu
    exact h0.trans (h1.trans (by linarith [Real.add_one_le_exp ((w - d)*u)]))
  have hm : (spanSize P N : ℝ) ≤ (polyScale P : ℝ) * N := by
    exact_mod_cast (Nat.div_le_self (polyScale P * N) 2)
  calc
    _ ≤ (polyScale P : ℝ) * (2^d * (Y : ℝ)^d) :=
      hm.trans (mul_le_mul_of_nonneg_left hn (by positivity))
    _ = ((polyScale P : ℝ) * 2^d) * (Y : ℝ)^d := (mul_assoc _ _ _).symm
    _ ≤ Real.exp ((w-d)*u) * (Real.exp u * H)^d :=
      mul_le_mul hscale (pow_le_pow_left₀ (by positivity) hy _) (by positivity) (by positivity)
    _ = Real.exp (w*u) * (H : ℝ)^d := by
      rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Take the ceiling of t^(e+1), where t is exponential in u. -/
lemma cut_choice {e b H : ℕ} {t : ℝ} (ht : 2 ≤ t)
    (hH : t^((e+2)*(b+1)) ≤ (H : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ t^(e+2) ∧
      (m : ℝ)⁻¹ + (m : ℝ)^b * (H : ℝ)⁻¹ ≤ 2 * (t^(e+1))⁻¹ := by
  let m := ⌈t^(e+1)⌉₊
  have ht1 : 1 ≤ t := by linarith
  have h1 : 1 ≤ t^(e+1) := one_le_pow₀ ht1
  have hm : t^(e+1) ≤ (m : ℝ) := Nat.le_ceil _
  have hm1 : 1 ≤ m := by exact_mod_cast h1.trans hm
  have hm2 : (m : ℝ) ≤ t^(e+2) := by
    have hlt : (m : ℝ) < t^(e+1)+1 := Nat.ceil_lt_add_one (by positivity)
    rw [pow_succ t (e+1)]
    nlinarith
  have hmH : (m : ℝ)^b * t^(e+1) ≤ H := by
    rw [pow_mul, pow_succ] at hH
    exact le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hm2 b)
      (pow_le_pow_right₀ ht1 (by omega : e+1 ≤ e+2)) (by positivity) (by positivity)) hH
  refine ⟨m, hm1, hm2, ?_⟩
  have hHp : 0 < (H : ℝ) := lt_of_lt_of_le (by positivity) hH
  rw [two_mul]
  refine add_le_add (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hm) ?_
  rw [← div_eq_mul_inv, div_le_iff₀ hHp, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hmH

set_option maxHeartbeats 600000 in
lemma absorb {e a b s : ℕ} {t X Y G K A E : ℝ}
    (ht : 2 ≤ t) (hA : 0 ≤ A) (hE : 0 ≤ E) (hK : 0 ≤ K) (hG : 0 ≤ G)
    (hm : X ≤ t^(e+2)) (hm0 : 0 ≤ X) (hsmall : Y ≤ 2 * (t^(e+1))⁻¹)
    (hmain : 3^a * A * K ≤ t) (herr : 4 * 3^a * E ≤ t)
    (h : (t^e)⁻¹ ≤ 3^a * (A * X^b * (K * t^(2*s) * G) + E * Y)) :
    (t^(e+1+1+(e+2)*b+2*s))⁻¹ ≤ G := by
  have h' : (t^e)⁻¹ ≤
      3^a * (A * (t^(e+2))^b * (K * t^(2*s) * G) + E * (2 * (t^(e+1))⁻¹)) := by
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hm b) hA) (by positivity)
    · exact mul_le_mul_of_nonneg_left hsmall hE
  have h'' := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ t^(e+1))
  have h₁ : t^(e+1)*(t^e)⁻¹ = t := by rw [pow_succ]; field_simp
  have h₂ : t^(e+1) * (3^a * (A * (t^(e+2))^b * (K * t^(2*s) * G) +
        E * (2 * (t^(e+1))⁻¹))) =
      (3^a * A * K) * (t^(e+1) * (t^(e+2))^b * t^(2*s) * G) + 2 * 3^a * E := by
    field_simp
  rw [h₁, h₂] at h''
  have h₃ := mul_le_mul_of_nonneg_right hmain
    (by positivity : 0 ≤ t^(e+1) * (t^(e+2))^b * t^(2*s) * G)
  rw [inv_le_iff_one_le_mul₀ (by positivity), pow_add, pow_add, pow_mul t (e+2),
    pow_succ t (e+1)]
  rw [pow_succ t (e+1)] at h₃ h''
  linarith only [h'', h₃, ht, herr]

end
end Conjectures.Goldbach.Ogp07.LawCount.Concat

namespace Conjectures.Goldbach.Ogp07.LawCount
open Conjectures.Goldbach.Ogp07.Common
open Conjectures.Goldbach.Ogp07.PeluseExt
noncomputable section

open Conjectures.Goldbach.Ogp07.Peluse
open Concat

private lemma cut_delta_bounds {M L : ℕ} (hL : 1 ≤ L) (hLM : L ≤ M)
    {f : ℕ → ℂ} (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (h : ℤ) :
    SuppTriple M 3 (delta1 h (cut L f)) ∧
    SupportedOn (Finset.Icc (1 : ℤ) (1 + (L : ℤ) - 1)) (delta1 h (cut L f)) := by
  have hb (x : ℤ) : ‖cut L f x‖ ≤ 1 := by
    unfold cut
    split
    · next hx => exact hf _ (by have := (Finset.mem_Icc.mp hx).1; omega)
    · simp
  have hs (R : ℕ) (hr : L ≤ R) :
      SupportedOn (Finset.Icc (1 : ℤ) (1 + (R : ℤ) - 1)) (delta1 h (cut L f)) := by
    intro x hx
    have hx' : x ∉ Finset.Icc (1 : ℤ) L := by
      simp only [Finset.mem_Icc] at hx ⊢
      omega
    simp only [delta1, cut, ite_eq_right hx', zero_mul]
  refine ⟨suppTriple_of_Icc (hL.trans hLM) 1 ?_ (hs M hLM), hs L le_rfl⟩
  intro x
  rw [delta1, norm_mul, norm_star]
  exact (mul_le_mul (hb _) (hb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

set_option maxHeartbeats 1500000 in
/-- Concatenate the multilinear directions and embed a small common box
in a cyclic group. The quantity gU is the moment, before taking roots. -/
theorem concat_full {k : ℕ} (P : Fin (k+1) → Polynomial ℤ)
    (hd : 1 ≤ PolyDeg P) (Q : Directions (PolyDeg P)) :
    ∃ (s : ℕ) (B : ℝ), 2 ≤ s ∧ 1 ≤ B ∧
    ∀ N : ℕ, 1 ≤ N → ∀ u : ℝ, 1 ≤ u →
    B * u < Real.log (Real.log (spanSize P N)) →
    ∀ (L : ℕ), N ≤ L → L ≤ spanSize P N →
    ∀ f : ℕ → ℂ, (∀ n, 0 < n → ‖f n‖ ≤ 1) →
    ∀ h ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1),
    HasBox Q (spanSize P N) (height P N) (Peluse.delta1 h (cut L f)) u →
    Real.exp (-(B * u)) ≤ gU (5 * spanSize P N + 1) s
      (zDelta1 (h : Cyc (spanSize P N)) (padded (spanSize P N) L f)) := by
  obtain ⟨s, e, a, b, j, A, E, c, hc, hs, _, hA, hE, hmulti⟩ :=
    multi hd Q.r Q.m Q.hm Q.p (fun _ => PolyDeg P - 1) (fun _ => le_rfl)
      (fun i => ⟨Q.nz i, Q.shape i⟩)
  let C := Finset.univ.sup (fun i => (c i).natAbs)
  have hC : ∀ i, (c i).natAbs ≤ C := fun i => Finset.le_sup (f := fun i => (c i).natAbs)
    (Finset.mem_univ i)
  let K : ℝ := 6 * (((C : ℝ)+1)^2)^s
  have hK : 0 ≤ K := by unfold K; positivity
  let d := PolyDeg P
  -- F bounds the loss in the moment. T ensures that the inverse height error
  -- is at most the reciprocal of the truncation parameter.
  let F := e+1+1+(e+2)*b+2*s
  let T := (e+2)*(j+1)
  let n := max F (1+T*d)
  let w : ℝ := 6 + 2*(s : ℝ) + ((d : ℝ) + (polyScale P : ℝ)*2^d) +
    3^a * A * K + 4*3^a*E
  have hw₁ : 6 ≤ w ∧ 2*(s : ℝ) ≤ w ∧
      (d : ℝ) + (polyScale P : ℝ)*2^d ≤ w ∧ 3^a * A * K ≤ w ∧ 4*3^a*E ≤ w := by
    have h₁ : 0 ≤ 3^a * A * K := by positivity
    have h₂ : 0 ≤ 4*3^a*E := by positivity
    have h₃ : 0 ≤ (d : ℝ) + (polyScale P : ℝ)*2^d := by positivity
    have h₄ : 0 ≤ 2*(s : ℝ) := by positivity
    unfold w
    constructor
    · linarith only [h₁,h₂,h₃,h₄]
    constructor
    · linarith only [h₁,h₂,h₃]
    constructor
    · linarith only [h₁,h₂,h₄]
    constructor <;> linarith only [h₁,h₂,h₃,h₄]
  obtain ⟨hw6, hws, hwd, hwA, hwE⟩ := hw₁
  have hw : 1 ≤ w := by linarith only [hw6]
  have hn : 1 ≤ n := le_trans (Nat.le_add_right _ _) (le_max_right _ _)
  refine ⟨s, (n : ℝ) * w, hs, one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) hw, ?_⟩
  intro N hN u hu hlarge L hNL hLM f hf h hh hbox
  obtain ⟨H, hH, hHY, hY, hlocal⟩ := hbox
  let M := spanSize P N
  let t := Real.exp (w*u)
  have hwt : w ≤ t := by
    have h₁ := le_mul_of_one_le_right (by linarith only [hw] : 0 ≤ w) hu
    exact h₁.trans (by unfold t; linarith only [Real.add_one_le_exp (w*u)])
  have ht := hw6.trans hwt
  have ht1 := hw.trans hwt
  have hM : t^n < (M : ℝ) := threshold hw hu (hN.trans (hNL.trans hLM)) hlarge
  have hsM : s ≤ M := by
    have hs' : (s : ℝ) ≤ t := by linarith only [hws, hwt, Nat.cast_nonneg (α := ℝ) s]
    have h₁ : t ≤ t^n := by simpa using pow_le_pow_right₀ ht1 hn
    exact_mod_cast hs'.trans (h₁.trans hM.le)
  have hscale : (M : ℝ) ≤ t * (H : ℝ)^d := scale_bound P hd hH hHY hu hY hwd
  have hbig : t^T ≤ (H : ℝ) := by
    have h₁ : t^(1+T*d) < (M : ℝ) :=
      (pow_le_pow_right₀ ht1 (le_max_right _ _)).trans_lt hM
    rw [pow_add, pow_one, pow_mul] at h₁
    have h₂ := lt_of_mul_lt_mul_left (h₁.trans_le hscale) (by positivity : 0 ≤ t)
    exact le_of_not_gt (fun hgt => h₂.not_ge (pow_le_pow_left₀ (by positivity) hgt.le _))
  obtain ⟨m, hm, hm₂, herr⟩ := cut_choice (e := e) (b := j) (by linarith only [ht] : 2 ≤ t) hbig
  let R := (6*H)^(d-1)*(2*H)
  have hR : H^d ≤ R := by
    have hd' : d = (d-1)+1 := by dsimp [d]; omega
    calc
      _ = H^(d-1)*H := by rw [← pow_succ, ← hd']
      _ ≤ R := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : H ≤ 6*H) _) (by omega)
  let g := delta1 h (cut L f)
  obtain ⟨hg, hsup⟩ := cut_delta_bounds (hN.trans hNL) hLM hf h
  have hstep := hmulti (hN.trans (hNL.trans hLM)) hH (le_refl (2*H)) hm
    (by norm_num : (1 : ℝ) ≤ 3) hg
  simp only [Nat.sub_self, pow_zero, one_mul] at hstep
  let X := (M : ℝ)⁻¹ * boxPowR (fun i => (DirWeight.unifSymm R).scale (c i)) g
  let G := gU (5*M+1) s (periodizeIcc (5*M+1) 1 L g)
  have hG : 0 ≤ G := (gUC_real_nonneg _ _ hs _).2
  have hx : X ≤ K * t^(2*s) * G :=
    embed hs hsM (hN.trans hNL) hLM (le_trans (show 1 ≤ H^d from Nat.pow_pos hH) hR) c hc hC
      ht (hws.trans hwt) (hscale.trans (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hR : (H : ℝ)^d ≤ R) (by positivity))) hsup
  have hlow : (t^e)⁻¹ ≤ (localMoment Q M H g)^e := by
    have h0 : t⁻¹ ≤ Real.exp (-u) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr
        (le_mul_of_one_le_left (by positivity) hw))
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (h0.trans hlocal) _
  have hfinal : (t^F)⁻¹ ≤ G := by
    apply absorb (e := e) (a := a) (b := b) (s := s)
      (by linarith only [ht]) (by linarith only [hA] : 0 ≤ A)
      (by linarith only [hE] : 0 ≤ E) hK hG hm₂ (by positivity) herr
      (hwA.trans hwt) (hwE.trans hwt)
    refine hlow.trans (hstep.trans ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hx (by positivity)) le_rfl) (by positivity)
  rw [← per_delta hNL hLM f hh, Real.exp_neg, mul_assoc, Real.exp_nat_mul]
  exact (inv_anti₀ (by positivity : 0 < t^F) (pow_le_pow_right₀ ht1 (le_max_left F (1+T*d)))).trans hfinal

end
end Conjectures.Goldbach.Ogp07.LawCount

namespace Conjectures.Goldbach.Ogp07.LawCount
open Conjectures.Goldbach.Ogp07.Common

private lemma absorb_shift_cost {N K R A B t : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K)
    (ht : 1 ≤ t) (hR : R ≤ 6 * K * N) :
    R * Real.exp (-((B * A + 2 + 12 * K) * t)) ≤
      Real.exp (-t) ^ 2 * N / 2 * Real.exp (-(B * (A * t))) := by
  have hcost : 12 * K ≤ Real.exp (12 * K * t) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith
  calc
    _ ≤ (Real.exp (12 * K * t) * N / 2) *
        Real.exp (-((B * A + 2 + 12 * K) * t)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact hR.trans (by linarith [mul_le_mul_of_nonneg_right hcost hN])
    _ = (Real.exp (12 * K * t) * Real.exp (-((B * A + 2 + 12 * K) * t))) * N / 2 := by ring
    _ = _ := by
      rw [← Real.exp_add, show 12 * K * t + -((B * A + 2 + 12 * K) * t) =
        (-t + -t) + -(B * (A * t)) by ring, Real.exp_add, Real.exp_add]
      ring

theorem count_inverse {k : ℕ} {P : Fin (k+1) → Polynomial ℤ}
    (hk : 1 ≤ k) (h0 : P 0 = 0) (hi : Function.Injective P) (he : ∀ i, (P i).eval 0 = 0)
    (hnd : ¬ DistinctDegCond P) (j : Fin (k+1)) (hj : fullSlot P j) :
    ∃ (s : ℕ) (C : ℝ), 2 ≤ s ∧ 1 ≤ C ∧
    ∀ N : ℕ, 1 ≤ N → ∀ t : ℝ, 1 ≤ t →
    ∀ (f : Fin (k+1) → ℕ → ℂ) (w : ℕ → ℂ),
    (∀ i n, 0 < n → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
    ((polyBox P N).card : ℝ) * Real.exp (-t) < ‖corr P N f w‖ →
    Real.log (Real.log (spanSize P N)) ≤ C * t ∨
    Real.exp (-(C * t)) ≤ PeluseExt.gU (5 * spanSize P N + 1) s
      (padded (spanSize P N) (slotLen N (spanSize P N) j) (f j)) := by
  have hD := polyDeg_pos hk h0 hi he
  obtain ⟨Q, A, hA, hpet⟩ := pet_full hk h0 hi he hnd j hj
  obtain ⟨s, B, hs, hB, hconcat⟩ := concat_full P hD Q
  let C := B * A + 2 + 12 * (polyScale P : ℝ)
  have hAB : A ≤ B * A := le_mul_of_one_le_left (by linarith) hB
  have hC : B * A ≤ C := by
    unfold C
    linarith [Nat.cast_nonneg (α := ℝ) (polyScale P)]
  refine ⟨1 + s, C, by omega, hA.trans (hAB.trans hC), ?_⟩
  intro N hN t ht f w hf hw hbig
  rcases le_or_gt (Real.log (Real.log (spanSize P N))) (C * t) with hsmall | hlarge
  · exact Or.inl hsmall
  right
  let M := spanSize P N
  let L := slotLen N M j
  have hscale : 2 * M = polyScale P * N := two_mul_half_polyScale_mul P N
  have hNM : N ≤ M := by
    have hmul := Nat.mul_le_mul_right N (polyScale_ge_16 P)
    omega
  have hL : N ≤ L ∧ L ≤ M := by
    unfold L slotLen
    split <;> omega
  have ht0 : 0 ≤ t := by linarith
  have hsmallA := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hAB.trans hC) ht0) hlarge
  have hsmallB := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hC ht0) hlarge
  rw [mul_assoc] at hsmallB
  let u := fun i => cut (slotLen N M i) (f i)
  let I := Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)
  let T := I.filter (fun h => Real.exp (-t) ^ 2 / 4 ≤ ‖diffSum P N u h‖)
  have hcard : Real.exp (-t) ^ 2 * (N : ℝ) / 2 ≤ (T.card : ℝ) :=
    shifts_of_corr hD h0 hN f w hf hw hbig
  let v := padded M L (f j)
  have hgood : ∀ h ∈ T, Real.exp (-(B * (A * t))) ≤
      PeluseExt.gU (5 * M + 1) s (PeluseExt.zDelta1 (h : Cyc M) v) := by
    intro h hh
    obtain ⟨hh1, hh2⟩ := Finset.mem_filter.mp hh
    exact hconcat N hN (A * t) (one_le_mul_of_one_le_of_one_le hA ht) hsmallB
      L hL.1 hL.2 (f j) (hf j) h hh1 (hpet N hN t ht hsmallA f hf h hh2)
  have hlift := lift_moment hN hNM hs v T (Finset.filter_subset _ _) hgood
  have hR : ((5 * M + 1 : ℕ) : ℝ) ≤ 6 * (polyScale P : ℝ) * N := by
    have hRnat : 5 * M + 1 ≤ 6 * polyScale P * N := by
      rw [mul_assoc 6]
      omega
    exact_mod_cast hRnat
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < ((5 * M + 1 : ℕ) : ℝ))
  exact (absorb_shift_cost (A := A) (B := B) (Nat.cast_nonneg N)
    (Nat.cast_nonneg (polyScale P)) ht hR).trans
    ((mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans hlift)

end Conjectures.Goldbach.Ogp07.LawCount
