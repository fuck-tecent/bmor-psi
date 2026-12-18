import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part035

abbrev Erdos322Aux.rootInvZero := @inv_zero

open Finsupp
open Matrix
open MeasureTheory
open MvPolynomial

namespace Port322
section Source488
section
namespace OAI.NumberTheory.ABC.Zero
open Matrix
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wronskian_kernel [IsDomain S] (D : Derivation R S S) {n : ℕ}
    (v : ℕ → Fin n → S) (hv : ∀ i j, D (v i j) = v (i + 1) j)
    (hzero : (Matrix.of (fun i : Fin n => v i.val)).det = 0) :
    ∃ x : Fin n → S, x ≠ 0 ∧ ∀ i : ℕ, v i ⬝ᵥ x = 0 := by
  classical
  let M := Matrix.of (fun i : Fin n => v i.val)
  obtain ⟨y, hy, hyM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hzero
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => y i ≠ 0))
    Fin.val (by simpa [Function.ne_iff, Finset.Nonempty] using hy)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmax
  let ann (x : Fin n → S) := ∀ i : ℕ, i ≤ k.val → v i ⬝ᵥ x = 0
  have dep (x : Fin n → S) (h : ∀ i : ℕ, i < k.val → v i ⬝ᵥ x = 0) : ann x := by
    have t : y ⬝ᵥ (M *ᵥ x) = 0 := by rw [dotProduct_mulVec, hyM, zero_dotProduct]
    change ∑ i : Fin n, y i * (v i.val ⬝ᵥ x) = 0 at t
    rw [Finset.sum_eq_single k] at t
    · intro i hi
      rcases hi.eq_or_lt with rfl | lt
      · exact (mul_eq_zero.mp t).resolve_left hk
      · exact h i lt
    · intro i _ hi
      by_cases hz : y i = 0
      · rw [hz, zero_mul]
      · rw [h i.val (lt_of_le_of_ne (hmax i hz) (by omega)), mul_zero]
    · simp
  have leib (i : ℕ) (x : Fin n → S) :
      D (v i ⬝ᵥ x) = v i ⬝ᵥ (D ∘ x) + v (i + 1) ⬝ᵥ x := by
    simp only [dotProduct, map_sum, D.leibniz, smul_eq_mul, hv, Finset.sum_add_distrib,
      Function.comp_apply]
    simp [mul_comm]
  have stable (x : Fin n → S) (h : ann x) : ann (D ∘ x) := by
    apply dep
    intro i hi
    have e := leib i x
    rwa [h i hi.le, map_zero, h (i + 1) hi, add_zero, eq_comm] at e
  have all (i : ℕ) (x : Fin n → S) (h : ann x) : v i ⬝ᵥ x = 0 := by
    induction i generalizing x with
    | zero => exact h 0 (Nat.zero_le _)
    | succ i ih =>
      have e := leib i x
      rwa [ih x h, map_zero, ih _ (stable x h), zero_add, eq_comm] at e
  obtain ⟨x, hx, hxM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  exact ⟨x, hx, fun i => all i x (fun j hj => congrFun hxM ⟨j, lt_of_le_of_lt hj k.isLt⟩)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem killed_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Derivation R S S) (M : Matrix ι ι S) (h : ∀ i j, D (M i j) = 0) :
    D M.det = 0 := by
  have : M.map D = 0 := by ext i j; exact h i j
  rw [OAI.LinearAlgebra.Determinant.jacobi, this, mul_zero, trace_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wronskian_kill [IsDomain S] (D Q : Derivation R S S) (p : ℕ)
    (hD : D^[p] = (Q : S → S)) (f : S) (d : ℕ)
    (hd : Q^[d] f ≠ 0) (hkill : ∀ j : ℕ, d < j → Q^[j] f = 0) :
    let w := (Matrix.of (fun i j : Fin (d + 1) => D^[i.val] (Q^[j.val] f))).det
    w ≠ 0 ∧ Q w = 0 := by
  let v (i : ℕ) (j : Fin (d + 1)) := D^[i] (Q^[j.val] f)
  let M := Matrix.of (fun i : Fin (d + 1) => v i.val)
  change M.det ≠ 0 ∧ Q M.det = 0
  constructor
  · intro h
    obtain ⟨x, hx, hann⟩ := wronskian_kernel D v
      (fun i j => (Function.iterate_succ_apply' _ i _).symm) h
    apply hx
    ext i
    change x i = 0
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      specialize hann (p * (d - i.val))
      simp only [dotProduct, v, Function.iterate_mul, hD, ← Function.iterate_add_apply] at hann
      rw [Finset.sum_eq_single i] at hann
      · rw [show d - i.val + i.val = d by omega] at hann
        exact (mul_eq_zero.mp hann).resolve_left hd
      · intro j _ ne
        rcases lt_or_gt_of_ne ne with lt | lt
        · rw [ih j lt, mul_zero]
        · rw [hkill _ (by omega), zero_mul]
      · simp
  · rw [OAI.LinearAlgebra.Determinant.jacobi]
    change ∑ j, (M.adjugate *ᵥ fun i => Q (M i j)) j = 0
    have step (i j) : Q (M i j) = D^[i.val] (Q^[j.val + 1] f) := by
      rw [Function.iterate_succ_apply']
      have : Function.Commute Q (D^[i.val]) := by
        rw [← hD]
        exact (Function.Commute.refl _).iterate_iterate _ _
      exact this _
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← cramer_eq_adjugate_mulVec, cramer_apply]
    by_cases h : j.val < d
    · let k : Fin (d + 1) := ⟨j.val + 1, by omega⟩
      have ne : j ≠ k := by simp [k, Fin.ext_iff]
      refine Matrix.det_zero_of_column_eq ne (fun i => ?_)
      rw [updateCol_self, step, updateCol_apply, ite_eq_right ne.symm]
      rfl
    · refine Matrix.det_eq_zero_of_column_eq_zero j (fun i => ?_)
      rw [updateCol_self, step, hkill _ (by omega)]
      exact Function.iterate_fixed (map_zero D) _
end OAI.NumberTheory.ABC.Zero
end
end Source488
section Source489
section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt
variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {S : Set (σ → W p s K)} {f : WP σ s K} {d r : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Good (S : Set (σ → W p s K)) (d r : ℝ) (f : WP σ s K) : Prop where
  ne : f ≠ 0
  deg : Deg (wt p) d f
  low : ∀ z ∈ S, Low (wt p) r (shift z f)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.mono (hf : Good S d r f) {d' r' : ℝ} (hd : d ≤ d') (hr : r' ≤ r) :
    Good S d' r' f :=
  ⟨hf.ne, hf.deg.mono hd, fun z hz => (hf.low z hz).mono hr⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.pow (hf : Good S d r f) (n : ℕ) : Good S (n * d) (n * r) (f ^ n) :=
  ⟨pow_ne_zero _ hf.ne, hf.deg.pow n, by
    intro z hz; rw [map_pow]; exact (hf.low z hz).pow n⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.root [CharP K p] (hf : Good S (p * d) (p * r) (f ^ p)) :
    Good S d r f := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  refine ⟨(pow_ne_zero_iff hp).mp hf.ne, hf.deg.of_frobenius, fun z hz => ?_⟩
  have h := hf.low z hz
  rw [map_pow] at h
  exact h.of_frobenius
section
variable (i : σ) (k : Fin s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem degD (hf : Deg (wt p) d f) (n : ℕ) :
    Deg (wt p) (d - n * ((p : ℝ) ^ Fin.val (k : Fin s))) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub,
      D_apply]
    simpa [Finsupp.weight_single, wt] using ih.invDeriv (Finsupp.single (i, k) 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem degD' (hf : Deg (wt p) d f) (n : ℕ) :
    Deg (wt p) d ((D p i k)^[n] f) :=
  (degD i k hf n).mono (sub_le_self _ (by positivity))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem lowD {z : σ → W p s K} (hf : Low (wt p) r (shift z f)) (n : ℕ) :
    Low (wt p) (r - n * ((p : ℝ) ^ Fin.val (k : Fin s))) (shift z ((D p i k)^[n] f)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub,
      D_apply, shift_invDeriv]
    simpa [Finsupp.weight_single, wt] using ih.invDeriv (Finsupp.single (i, k) 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem preserve {j : σ} {l : Fin s} (hf : D p j l f = 0) (n : ℕ) :
    D p j l ((D p i k)^[n] f) = 0 := by
  rw [(commute_D p j i l k).iterate_right n f, hf]
  exact Function.iterate_fixed (map_zero _) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem lastD (hf : f ≠ 0) {a : ℕ} (ha : (D p i k)^[a] f = 0) :
    ∃ n < a, (D p i k)^[n] f ≠ 0 ∧ ∀ m > n, (D p i k)^[m] f = 0 := by
  induction a with
  | zero => exact (hf ha).elim
  | succ a ih =>
    by_cases hz : (D p i k)^[a] f = 0
    · obtain ⟨n, hn, h⟩ := ih hz
      exact ⟨n, by omega, h⟩
    refine ⟨a, by omega, hz, ?_⟩
    intro m hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_add_apply, ha]
    exact Function.iterate_fixed (map_zero _) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem vanishD {a : ℕ} (hf : Deg (wt p) (a * ((p : ℝ) ^ Fin.val (k : Fin s))) f) :
    (D p i k)^[a + 1] f = 0 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine High.eq_zero ((Low.any (wt_nonneg p)).high ?_) (degD i k hf (a + 1))
  rw [sub_neg]
  gcongr
  simp
end
variable [CharP K p] {k l : Fin s} {a : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eliminate (hkl : k.val = l.val + 1) (i : σ)
    (hf : Good S (a * ((p : ℝ) ^ Fin.val (k : Fin s))) r f) :
    ∃ g, Good S (jump a * ((p : ℝ) ^ Fin.val (k : Fin s))) (r - a * ((p : ℝ) ^ Fin.val (l : Fin s))) g ∧
      D p i k g = 0 ∧ ∀ j, D p j k f = 0 → D p j k g = 0 := by
  obtain ⟨n, hn, hne, hkill⟩ := lastD i k hf.ne (vanishD i k hf.deg)
  let M := Matrix.of fun x y : Fin (n + 1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] f)
  obtain ⟨hne', hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) f n hne hkill
  refine ⟨M.det, ⟨hne', ?_, ?_⟩, hz, ?_⟩
  · have hM (x y : Fin (n + 1)) : Deg (wt p) (a * ((p : ℝ) ^ Fin.val (k : Fin s))) (M x y) :=
      degD' i l (degD' i k hf.deg _) _
    refine (Deg.det (c := fun _ => _) hM).mono ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      jump, Nat.cast_mul, mul_assoc]
    gcongr
    omega
  · intro z hz
    rw [AlgHom.map_det]
    refine Low.det_col (wt_nonneg p) 0 (fun x => (lowD i l (hf.low z hz) x.val).mono ?_)
    gcongr
    omega
  · intro j hj
    exact killed_det _ _ (fun x y => preserve i l (preserve i k hj _) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem double_le_jump (a : ℕ) : a + a ≤ jump a := by
  cases a with
  | zero => simp [jump]
  | succ a =>
    rw [jump, ← two_mul]
    exact Nat.mul_le_mul_right _ (by omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem eliminate_set (hkl : k.val = l.val + 1)
    (hf : Good S (a * ((p : ℝ) ^ Fin.val (k : Fin s))) r f) (t : Finset σ) :
    ∃ g, Good S (jump^[t.card] a * ((p : ℝ) ^ Fin.val (k : Fin s))) (r - jump^[t.card] a * ((p : ℝ) ^ Fin.val (l : Fin s))) g ∧
      ∀ i ∈ t, D p i k g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨f, hf.mono le_rfl (sub_le_self _ (by positivity)), by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg, hkill⟩ := ih
    obtain ⟨q, hq, hqi, hpres⟩ := eliminate hkl i hg
    rw [Finset.card_insert_of_notMem hit, Function.iterate_succ_apply']
    refine ⟨q, hq.mono le_rfl ?_, ?_⟩
    · rw [sub_sub, ← add_mul, ← Nat.cast_add]
      gcongr
      exact double_le_jump _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem double_iterate_le_rise (n a : ℕ) : 2 * jump^[n] a ≤ rise n a :=
  Nat.mul_le_mul_right _ (by omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eliminate_all [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise (Fintype.card σ) a ≤ p) (hf : Good S (a * ((p : ℝ) ^ Fin.val (k : Fin s))) ((p : ℝ) ^ Fin.val (k : Fin s)) f) :
    ∃ g, Good S (rise (Fintype.card σ) a * ((p : ℝ) ^ Fin.val (k : Fin s))) (((Fintype.card σ) + 1 : ℝ) * ((p : ℝ) ^ Fin.val (k : Fin s))) g ∧
      ∀ i, D p i k g = 0 := by
  obtain ⟨q, hq, hkill⟩ := eliminate_set hkl hf Finset.univ
  rw [Finset.card_univ] at hq
  refine ⟨_, (hq.pow (2 * ((Fintype.card σ) + 1))).mono ?_ ?_, ?_⟩
  · simp [rise, mul_assoc]
  · rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one, mul_comm 2, mul_assoc]
    gcongr
    rw [mul_sub, two_mul (((p : ℝ) ^ Fin.val (k : Fin s))), le_sub_iff_add_le]
    gcongr
    rw [← mul_assoc, hkl, pow_succ']
    gcongr
    exact_mod_cast (double_iterate_le_rise (Fintype.card σ) a).trans ha
  · intro i
    rw [Derivation.leibniz_pow, hkill i (Finset.mem_univ i), smul_zero, smul_zero]
variable [NeZero s]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kill_base (hf : Good S d r f) (h : ∀ i, D p i k f = 0) (t : Finset σ) :
    ∃ g, Good S d (r - t.card * ((p : ℝ) ^ Fin.val (k : Fin s))) g ∧
      (∀ i, D p i k g = 0) ∧ ∀ i ∈ t, D p i 0 g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨f, by simpa, h, by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg, htop, hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n, hn, hne, hz⟩ := lastD i 0 hg.ne he
    rw [Finset.card_insert_of_notMem hit]
    refine ⟨_, ⟨hne, degD' i 0 hg.deg _, ?_⟩,
      fun j => preserve i 0 (htop j) n, ?_⟩
    · intro z hz
      refine (lowD i 0 (hg.low z hz) n).mono ?_
      rw [Fin.val_zero, pow_zero, mul_one, Nat.cast_add_one,
        (add_mul), one_mul, ← sub_sub]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n + 1) (by omega)
      · exact preserve i 0 (hbase j h) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem descend [PerfectRing K p] [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise (Fintype.card σ) a ≤ p) (hf : Good S (a * ((p : ℝ) ^ Fin.val (k : Fin s))) ((p : ℝ) ^ Fin.val (k : Fin s)) f) :
    ∃ g, Good S (rise (Fintype.card σ) a * ((p : ℝ) ^ Fin.val (l : Fin s))) ((p : ℝ) ^ Fin.val (l : Fin s)) g := by
  obtain ⟨q, hq, hkill⟩ := eliminate_all hkl ha hf
  obtain ⟨u, hu, _, hbase⟩ := kill_base hq hkill Finset.univ
  obtain ⟨g, rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ, add_mul, add_sub_cancel_left, one_mul, hkl,
    pow_succ', mul_left_comm] at hu
  exact ⟨g, hu.root⟩
end OAI.NumberTheory.ABC.Zero
end
end
end Source489
section Source490
section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt Filter MvPolynomial Port322.MvPolynomial
variable {σ K : Type*} [Fintype σ] [Field K]
variable {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p] [PerfectRing K p]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem le_jump_iter (n a : ℕ) : a ≤ jump^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_left ..).trans (double_le_jump _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem le_rise_iter (b n a : ℕ) : a ≤ (rise b)^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans (le_trans (le_jump_iter b _) (le_trans ?_ (double_iterate_le_rise ..)))
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem project {S : Set (σ → W p s K)} {f : WP σ s K}
    (k a : ℕ) (hk : k < s) (ha : (rise (Fintype.card σ))^[k] a < p)
    (hf : Good S (a * (p : ℝ) ^ k) ((p : ℝ) ^ k) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧
      g.totalDegree ≤ (rise (Fintype.card σ))^[k] a ∧
      ∀ z ∈ S, eval (fun i => (z i).slot 0) g = 0 := by
  induction k generalizing a f with
  | zero =>
    rw [Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero, mul_one] at hf
    obtain ⟨g, rfl, hd⟩ := hf.deg.exists_base (by exact_mod_cast ha)
    refine ⟨g, fun h => hf.ne (by rw [h, map_zero]), (deg_one_nat_iff _).mp hd, ?_⟩
    intro z hz
    have he := (hf.low z hz).constantCoeff_eq_zero zero_lt_one
    rw [constantCoeff_shift, waeval, aeval_rename] at he
    exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ha ⊢
    obtain ⟨q, hq⟩ := descend (k := ⟨_, hk⟩) (l := ⟨k, by omega⟩) rfl
      ((le_rise_iter ..).trans ha.le) hf
    exact ih _ (by omega) ha hq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem projection : Projection := by
  intro s _ σ _ A
  filter_upwards [eventually_gt_atTop ((rise (Fintype.card σ))^[s - 1] A)] with p hp
  intro _ K _ _ _ f hn hd
  exact project (S := {z | Low (wt p) _ (shift z f)}) (s - 1) A
    (Nat.sub_lt (NeZero.pos s) (by decide)) hp ⟨hn, hd, fun _ h => h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rise_one (a : ℕ) : 8 * rise 1 a ≤ (8 * a) ^ 2 := by
  cases a with
  | zero => decide
  | succ n =>
    rw [rise, Function.iterate_one, jump]
    calc 8 * (2 * (1 + 1) * (((n + 1) + 1) * (n + 1)))
      _ ≤ 8 * (2 * (1 + 1) * (((n + 1) + (n + 1)) * (n + 1))) := by
        gcongr
        omega
      _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rise_iter_one (a k : ℕ) :
    8 * (rise 1)^[k] a ≤ (8 * a) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ 2, pow_mul]
    exact (rise_one _).trans (Nat.pow_le_pow_left ih _)
omit [Fintype σ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem root_bound [Unique σ] (f : MvPolynomial σ K) (hn : f ≠ 0) :
    ∃ T : Finset K, T.card ≤ f.totalDegree ∧
      ∀ x : σ → K, eval x f = 0 → x default ∈ T := by
  classical
  let g := MvPolynomial.uniqueAlgEquiv K σ f
  have h : g ≠ 0 := map_ne_zero_iff _ (MvPolynomial.uniqueAlgEquiv ..).injective |>.mpr hn
  refine ⟨g.roots.toFinset, (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans ?_), ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_uniqueAlgEquiv]
    exact (Deg.total f).coeff_eq_zero (by simpa [Finsupp.weight_single])
  · intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h]
    exact (eval₂_uniqueAlgEquiv (φ := RingHom.id K) (a := x)).trans hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem badBound : BadBound := by
  intro s _ A
  filter_upwards [projection s Unit A] with p hp
  intro _ K _ _ _ f hn hd
  obtain ⟨g, hg, dg, hz⟩ := hp f hn hd
  obtain ⟨T, hT, hroot⟩ := root_bound g hg
  refine ⟨T, hT.trans (dg.trans ?_), fun z h => hroot _ (hz z h)⟩
  simp only [Fintype.card_unit]
  apply le_trans _ (rise_iter_one A s)
  obtain (_ | s) := s
  · exact False.elim (NeZero.ne (0 : ℕ) rfl)
  rw [Function.iterate_succ_apply', Nat.add_sub_cancel]
  have h : ∀ a, a ≤ rise 1 a := fun a => le_rise_iter 1 1 a
  exact (h _).trans (by omega)
end OAI.NumberTheory.ABC.Zero
end
end Source490
end Port322
namespace Port322
section Source452
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial
variable {σ α : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def charge [Fintype σ] (q : α → MvPolynomial σ ℤ) (c : α → σ → ℝ)
    (x : σ → ℤ) (a : α) (v : Place ℚ) : ℝ :=
  letI := @Gauge.placeSystem.{0}
  log (v.abv (eval x (q a) : ℚ)) + Gauge.arch v (∑ i, c a i * log (x i))
variable {m p : ℕ} [Fact p.Prime]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Reps [DecidableEq σ] (pts : Set (σ → ℤ)) (q : α → MvPolynomial σ ℤ) (c : α → σ → ℝ)
    (D : ℕ) (δ : ℝ) (Ψ : WP σ (m+1) (ZMod p)) : Prop :=
  letI := @W.ringData.{0}
  ∀ a, ∃ R : WP σ (m+1) (ZMod p),
    (∀ i, Deg (scaledWt p (Pi.single i (1 : ℝ))) (c a i * D) R) ∧
    ∀ x ∈ pts, Jet (fun i => (x i : W p (m+1) (ZMod p))) (δ * D)
      (aeval (fun i => X (i, 0)) (q a) ^ D * R) Ψ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ArithmeticObstruction : Prop :=
  letI := @Gauge.placeSystem.{0}
  ∀ {σ α τ : Type} [Fintype σ] [DecidableEq σ] [Fintype α] [Nontrivial α] [Fintype τ]
    (pr : τ → σ) (_ : Function.Injective pr)
    (pts : ℕ → Set (σ → ℤ)) (q : α → MvPolynomial σ ℤ) (c : α → σ → ℝ),
    (∀ a i, 0 ≤ c a i) →
    ∀ (m : ℕ) (δ B : ℝ), 10^6 ≤ m+1 → 0 < δ → 0 < B →
    (∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ m
      ∃ Ψ : WP τ (m+1) (ZMod p), Ψ ≠ 0 ∧ Deg (wt p) (B * D) Ψ ∧
        Reps (pts p) q c D δ (rename (Prod.map pr id) Ψ)) →
    ∀ ε : ℝ, 0 < ε →
    ∃ g : MvPolynomial τ ℤ, g ≠ 0 ∧ ∃ H₀ : ℝ,
      ∀ H ≥ H₀, ∀ x : σ → ℤ, (∀ᶠ p in atTop, p.Prime → x ∈ pts p) →
        (∀ i, |(x i : ℝ)| ≤ exp H) → eval (x ∘ pr) g ≠ 0 →
        (∀ a, eval x (q a) ≠ 0) →
        ∀ a : Place ℚ → α, -ε * H ≤ Gauge.mean fun v => charge q c x (a v) v
end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end
end Source452
section Source453
section
noncomputable section
variable {σ : Type*}
namespace Finsupp
open Finsupp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [Finsupp.single_add, ← add_assoc]
      exact add_single _ _ hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose
variable (n k : σ →₀ ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_of_support_subset {s : Finset σ} (h : k.support ⊆ s) :
    (Port322.Finsupp.choose n) k = ∏ i ∈ s, (n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_fintype [Fintype σ] : (Port322.Finsupp.choose n) k = ∏ i, (n i).choose (k i) :=
  choose_of_support_subset _ _ (Finset.subset_univ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_zero_right : (Port322.Finsupp.choose n) 0 = 1 := by simp [choose]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_self : (Port322.Finsupp.choose n) n = 1 := by simp [choose, prod]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_single (i : σ) (m : ℕ) : (Port322.Finsupp.choose n) (single i m) = (n i).choose m := by
  rw [choose_of_support_subset _ _ support_single_subset]
  simp
variable {n k}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_ne_zero_iff : (Port322.Finsupp.choose n) k ≠ 0 ↔ k ≤ n := by
  simp only [choose, prod, Finset.prod_ne_zero_iff, Finsupp.mem_support_iff, Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : k i = 0
  · simp [hi]
  exact h i hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_eq_zero_iff : (Port322.Finsupp.choose n) k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_symm (h : k ≤ n) : (Port322.Finsupp.choose n) (n - k) = (Port322.Finsupp.choose n) k := by
  rw [choose_of_support_subset _ _ support_tsub, choose_of_support_subset _ _ (support_mono h)]
  exact Finset.prod_congr rfl fun i _ => (tsub_apply n k i) ▸ Nat.choose_symm (h i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_symm_add : (Port322.Finsupp.choose (n + k)) n = (Port322.Finsupp.choose (n + k)) k := by
  rw [← choose_symm (show k ≤ n + k from le_add_self), add_tsub_cancel_right]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_mul {s : σ →₀ ℕ} (hs : s ≤ k) :
    (Port322.Finsupp.choose n) k * (Port322.Finsupp.choose k) s = (Port322.Finsupp.choose n) s * (Port322.Finsupp.choose (n - s)) (k - s) := by
  rw [choose_of_support_subset _ _ (Finset.Subset.refl k.support),
    choose_of_support_subset k _ (support_mono hs), choose_of_support_subset n _ (support_mono hs),
    choose_of_support_subset _ _ support_tsub, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tsub_apply, tsub_apply, Nat.choose_mul (hs i)]
variable (n k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_le_two_pow : (Port322.Finsupp.choose n) k ≤ 2 ^ n.degree := by
  by_cases h : k ≤ n
  · rw [degree_apply, ← Finset.prod_pow_eq_pow_sum, choose_of_support_subset _ _ (support_mono h)]
    exact Finset.prod_le_prod fun _ _ => Nat.choose_le_two_pow _ _
  simp [choose_eq_zero_iff.mpr h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_add_single (i : σ) :
    (Port322.Finsupp.choose (n + single i 1)) k =
      (Port322.Finsupp.choose n) k + (if k i = 0 then 0 else (Port322.Finsupp.choose n) (k - single i 1)) := by
  classical
  let s := insert i k.support
  have hi : i ∈ s := Finset.mem_insert_self ..
  have hk : k.support ⊆ s := Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk), ← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i, ((n + single i 1 : σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i, (n x).choose ((k - single i 1 : σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    Erdos322Aux.rootAlias15, tsub_apply, single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h), add_mul, add_comm]
end Finsupp
namespace MvPolynomial
open MvPolynomial
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_hasseSeries : coeff k (hasseSeries p) = hasse k p := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := MvPolynomial.mem_support_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasse_mul [DecidableEq σ] :
    hasse k (p * q) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, hasse ij.1 p * hasse ij.2 q := by
  rw [← coeff_hasseSeries, map_mul, coeff_mul_apply]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasse_C [DecidableEq σ] (a : R) :
    hasse k (C a) = if k = 0 then C a else 0 := by
  simp only [← coeff_hasseSeries, hasseSeries_C, coeff_C, eq_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasse_X_mul (i : σ) :
    hasse k (X i * p) =
      X i * hasse k p + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  classical
  rw [← coeff_hasseSeries, map_mul, hasseSeries_X, add_mul, coeff_add_apply, coeff_C_mul_apply, coeff_X_mul_apply]
  simp only [coeff_hasseSeries, Finsupp.mem_support_iff, Ne, ite_not]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasse_mul_X (i : σ) :
    hasse k (p * X i) =
      hasse k p * X i + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  rw [mul_comm, hasse_X_mul, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasse_monomial (a : R) :
    hasse k (monomial n a) = monomial (n - k) ((Port322.Finsupp.choose n) k * a) := by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply, hasse_C]
    split_ifs with h
    · simp [h, Finsupp.choose_zero_right]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa), Nat.cast_zero, zero_mul, map_zero]
  | add_single n i ih =>
    rw [monomial_add_single, pow_one, hasse_mul_X, ih, ih, Finsupp.choose_add_single,
      Nat.cast_add, add_mul, map_add]
    congr 1
    · by_cases h : k ≤ n
      · rw [← tsub_add_eq_add_tsub h, monomial_add_single, pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasse_monomial_eq_zero {k n : σ →₀ ℕ} (h : ¬ k ≤ n) (a : R) :
    hasse k (monomial n a) = 0 := by simp [hasse_monomial, Finsupp.choose_eq_zero_iff.mpr h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_hasse :
    coeff n (hasse k p) = (Port322.Finsupp.choose (n + k)) k * coeff (n + k) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [coeff_monomial_apply]
    by_cases h : k ≤ m
    · rw [hasse_monomial, coeff_monomial_apply]
      simp only [tsub_eq_iff_eq_add_of_le h]
      split_ifs with hm
      · rw [hm]
      · rw [mul_zero]
    have hm : m ≠ n + k := by rintro rfl; exact h le_add_self
    rw [ite_eq_right hm, hasse_monomial_eq_zero h, coeff_zero_apply, mul_zero]
  | add p q hp hq =>
    rw [map_add, coeff_add_apply, hp, hq, coeff_add_apply, mul_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem constantCoeff_hasse : constantCoeff (hasse k p) = coeff k p := by
  rw [constantCoeff_eq]
  change coeff 0 (hasse k p) = coeff k p
  rw [coeff_hasse, zero_add, Finsupp.choose_self, Nat.cast_one, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasse_zero_apply : hasse 0 p = p := by
  ext i
  change coeff i (hasse 0 p) = coeff i p
  rw [coeff_hasse, add_zero, Finsupp.choose_zero_right, Nat.cast_one, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasse_zero : hasse 0 = (LinearMap.id : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :=
  LinearMap.ext hasse_zero_apply
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasse_hasse :
    hasse k (hasse n p) = (Port322.Finsupp.choose (k + n)) n • hasse (k + n) p := by
  ext i
  change coeff i (hasse k (hasse n p)) = coeff i ((Port322.Finsupp.choose (k + n)) n • hasse (k + n) p)
  rw [coeff_hasse, coeff_hasse, coeff_smul_apply, coeff_hasse, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
    ← Nat.cast_mul, ← Nat.cast_mul, add_assoc, mul_comm ((Port322.Finsupp.choose (k + n)) n),
    Finsupp.choose_mul le_add_self, ← add_assoc, add_tsub_cancel_right, add_tsub_cancel_right,
    mul_comm ((Port322.Finsupp.choose (i + k)) k)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasse_comm : hasse k (hasse n p) = hasse n (hasse k p) := by
  rw [hasse_hasse, hasse_hasse, add_comm k n, Finsupp.choose_symm_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasse_map (f : R →+* S) :
    hasse k (map f p) = map f (hasse k p) := by
  ext i
  change coeff i (hasse k (map f p)) = coeff i (map f (hasse k p))
  rw [coeff_hasse, coeff_map_apply, coeff_map_apply, coeff_hasse, map_mul, map_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasseSeries_map (f : R →+* S) :
    hasseSeries (map f p) = map (map f) (hasseSeries p) := by
  ext1 i
  change coeff i (hasseSeries (map f p)) = coeff i (map (map f) (hasseSeries p))
  rw [coeff_hasseSeries, hasse_map, coeff_map_apply, coeff_hasseSeries]
section Support
variable {k n p}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_support_of_mem_support_hasse (h : n ∈ (hasse k p).support) :
    n + k ∈ p.support := by
  rw [MvPolynomial.mem_support_iff] at h
  change coeff n (hasse k p) ≠ 0 at h
  rw [coeff_hasse] at h
  exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : ∃ n ∈ p.support, k ≤ n := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  exact ⟨_, mem_support_of_mem_support_hasse hn, le_add_self⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : k.degree ≤ p.totalDegree := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  calc
    k.degree ≤ (n + k).degree := by rw [map_add]; exact le_add_self
    _ ≤ _ := le_totalDegree (mem_support_of_mem_support_hasse hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasse_eq_zero_of_lt (h : p.totalDegree < k.degree) : hasse k p = 0 := by
  by_contra hp
  exact h.not_ge (degree_le_of_hasse_ne_zero hp)
variable (k p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totalDegree_hasse_le :
    (hasse k p).totalDegree ≤ p.totalDegree - k.degree := by
  refine Finset.sup_le fun n hn => Nat.le_sub_of_add_le ?_
  change n.degree + _ ≤ _
  rw [← map_add]
  exact le_totalDegree (mem_support_of_mem_support_hasse hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degreeOf_hasse_le (i : σ) :
    degreeOf i (hasse k p) ≤ degreeOf i p - k i :=
  degreeOf_le_iff.mpr fun _ h => Nat.le_sub_of_add_le
    (degreeOf_le_iff.mp le_rfl _ (mem_support_of_mem_support_hasse h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem support_subset_support_hasseSeries : p.support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [MvPolynomial.mem_support_iff] at hk
  change coeff k p ≠ 0 at hk
  rw [← constantCoeff_hasse] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totalDegree_hasseSeries : (hasseSeries p).totalDegree = p.totalDegree := by
  refine le_antisymm (Finset.sup_le fun k hk =>
    degree_le_of_hasse_ne_zero ((mem_support_hasseSeries k p).mp hk)) ?_
  exact Finset.sup_mono (support_subset_support_hasseSeries p)
end Support
section Taylor
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval₂Hom_hasseSeries (f : R →+* S) (a b : σ → S) :
    eval₂Hom (eval₂Hom f a) b (hasseSeries p) = eval₂Hom f (a + b) p := by
  have : (eval₂Hom (eval₂Hom f a) b).comp hasseSeries.toRingHom =
      eval₂Hom f (a + b) := by ext : 2 <;> simp [hasseSeries_X]
  exact RingHom.congr_fun this p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval₂Hom_add_vars (f : R →+* S) (a b : σ → S) :
    eval₂Hom f (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval₂Hom f a (hasse k p) * k.prod fun i n => b i ^ n := by
  rw [← eval₂Hom_hasseSeries]
  conv_lhs => rw [(hasseSeries p).as_sum, map_sum]
  simp only [eval₂Hom_monomial, coeff_hasseSeries]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_add_vars (a b : σ → R) :
    eval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (RingHom.id R) a b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aeval_add_vars [Algebra R S] (a b : σ → S) :
    aeval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, aeval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (algebraMap R S) a b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bind₁_add {τ : Type*} (a b : σ → MvPolynomial τ R) :
    bind₁ (a + b) p =
      ∑ k ∈ (hasseSeries p).support, bind₁ a (hasse k p) * k.prod fun i n => b i ^ n :=
  aeval_add_vars p a b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bind₁_X_add (b : σ → MvPolynomial σ R) :
    bind₁ (X + b) p =
      ∑ k ∈ (hasseSeries p).support, hasse k p * k.prod fun i n => b i ^ n := by
  rw [bind₁_add, bind₁_X_left]; rfl
end Taylor
section Translate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i
variable (a b : σ → R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp [translate_X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate_add : translate (a + b) = (translate a).comp (translate b) := by
  ext; simp [translate_X, add_left_comm, add_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate_translate : translate a (translate b p) = translate (a + b) p := by
  rw [translate_add]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval₂Hom_translate (f : R →+* S) (b : σ → S) :
    eval₂Hom f b (translate a p) = eval₂Hom f (f ∘ a + b) p := by
  rw [translate, eval₂Hom_bind₁]
  simp
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_translate : eval b (translate a p) = eval (a + b) p :=
  eval₂Hom_translate p a (RingHom.id R) b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_translate (f : R →+* S) :
    map f (translate a p) = translate (f ∘ a) (map f p) := by
  simp [translate, map_bind₁, Function.comp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate_eq_map_eval : translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [translate_X, hasseSeries_X, hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_translate : coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval, coeff_map_apply, coeff_hasseSeries]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem constantCoeff_translate : constantCoeff (translate a p) = eval a p := by
  rw [constantCoeff_eq]
  change coeff 0 (translate a p) = eval a p
  rw [coeff_translate, hasse_zero_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasse_translate : hasse k (translate a p) = translate a (hasse k p) := by
  ext n
  change coeff n (hasse k (translate a p)) = coeff n (translate a (hasse k p))
  rw [coeff_hasse, coeff_translate, coeff_translate, hasse_hasse, map_nsmul, nsmul_eq_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate_eq_sum : translate a p =
    ∑ k ∈ (hasseSeries p).support, (k.prod fun i n => a i ^ n) • hasse k p := by
  rw [translate, show (fun i => C (a i) + X i) = ((C ∘ a) + X) by rfl]
  rw [add_comm, bind₁_X_add]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [smul_eq_C_mul, Finsupp.prod, map_prod, map_pow, Function.comp_apply]
    exact mul_comm ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_translate_monomial (c : R) :
    coeff k (translate a (monomial n c)) =
      ((Port322.Finsupp.choose n) k * c) * (n - k).prod fun i j => a i ^ j := by
  rw [coeff_translate, hasse_monomial, eval_monomial]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem support_translate_subset : (translate a p).support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [MvPolynomial.mem_support_iff] at hk
  change coeff k (translate a p) ≠ 0 at hk
  rw [coeff_translate] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totalDegree_translate_le : (translate a p).totalDegree ≤ p.totalDegree :=
  (Finset.sup_mono (support_translate_subset p a)).trans_eq (totalDegree_hasseSeries p)
end Translate
end MvPolynomial
end
end
end Source453
section Source454
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial Port322.MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Plan (σ α : Type) where
  q : α → MvPolynomial σ ℤ
  K : α → ℝ
  K_nn : ∀ a, 0 ≤ K a
namespace Plan
variable {σ α : Type} (g : Plan σ α)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def price (z : σ → ℤ) (r : ℝ) (a : α) (v : Place ℚ) : ℝ :=
  letI := @Gauge.placeSystem.{0}
  log (v.abv (eval z (g.q a) : ℚ)) + Gauge.arch v (r * g.K a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Point (u k h : ℝ) (z : σ → ℤ) (r : ℝ) : Prop where
  floor : 1 ≤ u * h
  small : ∀ i, |(z i : ℝ)| ≤ exp (2 * h / k)
  nn : 0 ≤ r
  width : r ≤ h
  bound : ∀ i, |(z i : ℝ)| + 1 ≤ exp r
  width_deg : ∀ a, r * (g.q a).totalDegree ≤ h
  width_budget : ∀ a, r * g.K a ≤ h
  q_ne : ∀ a, eval z (g.q a) ≠ 0
  q_bound : letI := mvSemi (σ := σ) (R := ℤ); ∀ a, ‖translate z (g.q a)‖ ≤ exp h
  saved : letI := @Gauge.placeSystem.{0}; ∃ a : Place ℚ → α,
    (Gauge.mean fun v => g.price z r (a v) v) ≤ -(50 * u) * h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Covered (s : ℕ) [NeZero s] (E u : ℝ) (pts : Set (σ → ℤ)) : Prop :=
  letI := @W.ringData.{0}
  ∀ sel : Finset (σ → ℤ), (sel : Set (σ → ℤ)) ⊆ pts →
    ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ (s - 1)
      let zw (z : σ → ℤ) (i : σ) : W p s (ZMod p) := z i
      ∃ Ψ : WP σ s (ZMod p),
        (∀ z ∈ sel, ¬ Low (wt p) (u * D) (shift (zw z) Ψ)) ∧
        ∀ a, ∃ R : WP σ s (ZMod p),
          Deg (wt p) (g.K a * D) R ∧ Deg (energy p) (E * D) R ∧
          ∀ z ∈ sel, Jet (zw z) (2 * u * D)
            (aeval (fun i => X (i, 0)) (g.q a) ^ D * R) Ψ
end Plan
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Obstruction : Prop :=
  ∀ {α : Type} [Fintype α] [Nontrivial α]
    (s : ℕ) [NeZero s] (E u : ℝ), 10^6 ≤ s → 0 ≤ E → 0 < u → u ≤ 1/100 →
    ∀ᶠ k : ℝ in atTop,
      ∀ {σ : Type} [Fintype σ] [Nonempty σ] (g : Plan σ α) (pts : Set (σ → ℤ)),
        g.Covered s E u pts → ∀ᶠ h : ℝ in atTop, ∀ z ∈ pts, ∀ r, ¬ g.Point u k h z r
end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end
end Source454
section Source455
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Mon (σ : Type*) (d : ℕ) where
  val : σ →₀ ℕ
  le : val.degree ≤ d
variable {σ τ : Type*} {d : ℕ}
namespace Mon
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev monZero : Zero (Mon σ d) := ⟨⟨0, by simp⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_zero : letI := @monZero; (0 : Mon σ d).val = 0 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ext {x y : Mon σ d} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem val_injective : Function.Injective (@val σ d) := fun _ _ => Mon.ext
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def equivSubtype : Mon σ d ≃ {v : σ →₀ ℕ | v.degree ≤ d} where
  toFun m := ⟨m.val, m.le⟩
  invFun v := ⟨v.val, v.property⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev monFintype [Finite σ] : Fintype (Mon σ d) :=
  letI := (Finsupp.finite_of_degree_le (σ := σ) d).fintype
  Fintype.ofEquiv _ equivSubtype.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev monDecidableEq [DecidableEq σ] : DecidableEq (Mon σ d) :=
  val_injective.decidableEq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev monInhabited : Inhabited (Mon σ d) := letI := @monZero; ⟨0⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem apply_le (m : Mon σ d) (i : σ) : m.val i ≤ d :=
  (Finsupp.le_degree i m.val).trans m.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_le (σ : Type*) [Fintype σ] (d : ℕ) :
    letI := @monFintype
    Fintype.card (Mon σ d) ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let _fm := @monFintype
  let f (m : Mon σ d) (i : σ) : Fin (d+1) := ⟨m.val i, Nat.lt_succ_iff.mpr (m.apply_le i)⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Mon.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf
end Mon
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def evalVec {R : Type*} [CommMonoid R] (d : ℕ) (x : σ → R) : Mon σ d → R :=
  fun m => m.val.prod (fun i n => x i ^ n)
open MvPolynomial Port322.MvPolynomial
variable {R : Type*} [CommSemiring R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def subMat {I J : Type*} (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    (f : τ → MvPolynomial σ R) : Matrix I J R :=
  .of fun i j => coeff (inp j) ((out i).prod fun k n => f k ^ n)
variable [Fintype σ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def affine (M : Matrix τ σ R) (b : τ → R) (i : τ) : MvPolynomial σ R :=
  (∑ j, C (M i j) * X j) + C (b i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def affMat (d : ℕ) (M : Matrix τ σ R) (b : τ → R) : Matrix (Mon τ d) (Mon σ d) R :=
  subMat Mon.val Mon.val (affine M b)
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end Source455
section Source456
end Source456
section Source457
section
namespace OAI.NumberTheory.ABC.Residual
open MvPolynomial Port322.MvPolynomial
variable {R σ ι : Type*} [CommSemiring R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dvd_coeff_pow (g : MvPolynomial σ R) (b : ℕ) (k : σ →₀ ℕ) :
    constantCoeff g ^ (b - k.degree) ∣ (g ^ b).coeff k := by
  classical
  induction b generalizing k with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, Erdos322Aux.rootAlias11]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    change _ ∣ AddMonoidAlgebra.coeff _ i * AddMonoidAlgebra.coeff _ j
    rw [map_add]
    by_cases hj : j = 0
    · subst j
      rw [map_zero, ← constantCoeff_eq]
      have hm := mul_dvd_mul (ih i) (dvd_refl (constantCoeff g))
      rw [← pow_succ] at hm
      exact dvd_trans (pow_dvd_pow _ (by omega)) hm
    · have hj' : j.degree ≠ 0 := mt j.degree_eq_zero_iff.mp hj
      exact dvd_trans (pow_dvd_pow _ (by omega)) (dvd_mul_of_dvd_left (ih i) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dvd_coeff_prod_pow_mul (s : Finset ι) (g : ι → MvPolynomial σ R)
    (b : ι → ℕ) (r : MvPolynomial σ R) (k : σ →₀ ℕ) {n : ℕ} (hk : k.degree ≤ n) :
    (∏ i ∈ s, constantCoeff (g i) ^ (b i - n)) ∣ ((∏ i ∈ s, g i ^ b i) * r).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_assoc, Erdos322Aux.rootAlias11]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [map_add] at hk
    exact mul_dvd_mul
      (dvd_trans (pow_dvd_pow _ (by omega)) (dvd_coeff_pow _ _ i))
      (ih j (by omega))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dvd_hasse_prod_pow_mul (s : Finset ι) (g : ι → MvPolynomial σ R)
    (b : ι → ℕ) (r : MvPolynomial σ R) (k : σ →₀ ℕ) {n : ℕ} (hk : k.degree ≤ n) :
    (∏ i ∈ s, g i ^ (b i - n)) ∣ hasse k ((∏ i ∈ s, g i ^ b i) * r) := by
  simp only [← coeff_hasseSeries, map_mul, map_prod, map_pow]
  simpa only [constantCoeff_eq, coeff_hasseSeries, hasse_zero, LinearMap.id_coe, id_eq]
    using dvd_coeff_prod_pow_mul s (fun i => hasseSeries (g i)) b (hasseSeries r) k hk
end OAI.NumberTheory.ABC.Residual
end
end Source457
section Source458
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial Port322.MvPolynomial
open OAI.NumberTheory.Transcendence.PolyAction
variable {σ α : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def J (u : ℝ) (T : ℕ) : ℕ := ⌊2 * u * T⌋₊
namespace Plan
variable (g : Plan σ α)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def L (T j : ℕ) (a : α) : ℕ := ⌈g.K a * T + 2 * j * (g.q a).totalDegree⌉₊ + j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Row (T j : ℕ) := (a : α) × Mon σ (g.L T j a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def S [DecidableEq α] (T j : ℕ) (z : σ → ℤ) (a : α) : Matrix (g.Row T j) (Mon σ j) ℤ :=
  Matrix.of fun b m => if b.1 = a then
    coeff m.val (translate z (g.q a ^ (T - 2*j) * monomial b.2.val 1)) else 0
end Plan
open scoped NNReal
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev scale (h : ℝ) : RingSeminorm (MvPolynomial σ ℤ) :=
  l1 (SeminormedRing.toRingSeminorm ℤ) (fun _ => NNReal.mk (exp (-h)) (exp_pos _).le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem scale_le_norm {h : ℝ} (hh : 0 ≤ h) (P : MvPolynomial σ ℤ) :
    letI := mvSemi (σ := σ) (R := ℤ)
    scale h P ≤ ‖P‖ := by
  let _np := mvSemi (σ := σ) (R := ℤ)
  rw [norm_eq_l1, ← mul_one (l1 _ 1 P)]
  refine l1_le_of_radiusWeight_le _ fun d _ => ?_
  rw [radiusWeight_const]
  exact pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr hh))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem after_shrink {h : ℝ} (hh : 0 ≤ h) (P : MvPolynomial σ ℤ)
    (hp : constantCoeff P ≠ 0) (hbig : letI := mvSemi (σ := σ) (R := ℤ); ‖P‖ ≤ exp h) :
    scale h P ≤ 2 * ‖constantCoeff P‖ := by
  let _np := mvSemi (σ := σ) (R := ℤ)
  classical
  have h0 : 0 ∈ P.support := MvPolynomial.mem_support_iff.mpr hp
  have hb : 1 ≤ ‖constantCoeff P‖ := by
    rw [Int.norm_eq_abs]
    exact_mod_cast (Int.one_le_abs hp)
  rw [two_mul, scale, l1_apply, ← Finset.add_sum_erase _ _ h0, radiusWeight_zero, mul_one]
  refine add_le_add le_rfl (le_trans ?_ hb)
  calc
    _ ≤ ∑ d ∈ P.support.erase 0, ‖coeff d P‖ * exp (-h) := by
      refine Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (norm_nonneg (coeff d P))
      rw [radiusWeight_const]
      exact pow_le_of_le_one (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr hh))
        (mt d.degree_eq_zero_iff.mp (Finset.mem_erase.mp hd).1)
    _ ≤ ‖P‖ * exp (-h) := by
      rw [← Finset.sum_mul, norm_eq_sum]
      exact mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; positivity))
        (exp_pos _).le
    _ ≤ exp h * exp (-h) := by gcongr
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem scale_coeff_le {h : ℝ} (hh : 0 ≤ h) {B : ℝ} {j : ℕ} (m : Mon σ j)
    {P : MvPolynomial σ ℤ} (hP : scale h P ≤ exp B) :
    ‖coeff m.val P‖ ≤ exp (B + j * h) := by
  have h1 := le_trans (coeff_weight_le_l1 _ _ m.val P) hP
  rw [radiusWeight_const, NNReal.coe_mk, ← exp_nat_mul] at h1
  refine (mul_le_mul_iff_left₀ (exp_pos _)).mp (h1.trans ?_)
  rw [← exp_add]
  apply exp_le_exp.mpr
  linear_combination h * ((Nat.cast_le (α := ℝ)).mpr m.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_translate_le {r : ℝ} (hr : 0 ≤ r) {z : σ → ℤ}
    (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp r) (P : MvPolynomial σ ℤ) :
    letI := mvSemi (σ := σ) (R := ℤ)
    ‖translate z P‖ ≤ ‖P‖ * exp (P.totalDegree * r) := by
  let _np := mvSemi (σ := σ) (R := ℤ)
  rw [exp_nat_mul]
  have hb (i : σ) : ‖C (z i) + X i‖ ≤ exp r := by
    refine (norm_add_le ..).trans ?_
    rw [norm_X, norm_C, Int.norm_eq_abs]
    exact hz i
  exact norm_bind₁_le_pow (one_le_exp hr) hb P
namespace Plan.Point
variable {g : Plan σ α} {u k h r : ℝ} {z : σ → ℤ} (pt : g.Point u k h z r)
include pt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem h_nn : 0 ≤ h := pt.nn.trans pt.width
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_le (a : α) : log (eval z (g.q a)) ≤ h := by
  let _np := mvSemi (σ := σ) (R := ℤ)
  rw [← Real.log_abs, ← Int.norm_eq_abs, ← constantCoeff_translate, constantCoeff_eq]
  have hn := pt.q_ne a
  rw [← constantCoeff_translate, constantCoeff_eq] at hn
  exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hn)).mpr
    ((norm_coeff_le ..).trans (pt.q_bound a))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem scale_power (b : ℕ) (hb : b ≠ 0) (a : α) :
    scale h ((translate z (g.q a)) ^ b) ≤ exp (b * (1 + log (eval z (g.q a)))) := by
  let _np := mvSemi (σ := σ) (R := ℤ)
  rw [exp_nat_mul]
  refine (map_pow_le_pow _ _ hb).trans (pow_le_pow_left₀ (apply_nonneg ..) ?_ b)
  have hn := pt.q_ne a
  rw [← constantCoeff_translate] at hn
  refine (after_shrink pt.h_nn _ hn (pt.q_bound a)).trans ?_
  rw [exp_add, ← Real.log_abs, ← Int.norm_eq_abs, ← constantCoeff_translate,
    Real.exp_log (norm_pos_iff.mpr hn)]
  gcongr
  exact (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem scale_monomial {d : ℕ} (i : Mon σ d) :
    scale h (translate z (monomial i.val 1)) ≤ exp (d * r) := by
  let _np := mvSemi (σ := σ) (R := ℤ)
  refine (scale_le_norm pt.h_nn _).trans ((norm_translate_le pt.nn pt.bound _).trans ?_)
  rw [norm_monomial, norm_one, one_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((totalDegree_monomial_le ..).trans i.le)) pt.nn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem arch_book {T j : ℕ} (hj : 1 ≤ j) (hjT : (j : ℝ) ≤ 2 * u * T)
    (a : α) :
    let t := log (eval z (g.q a))
    ((T : ℝ) - 2*j) * (1+t) + g.L T j a * r + j*h ≤
      ((T : ℝ) - 3*j) * (t + r * g.K a) + 19*u*T*h := by
  intro t
  have hh := pt.h_nn
  have hr := pt.nn
  have hw := pt.width
  have hK := g.K_nn a
  have hj' : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
  have ht : t ≤ h := pt.log_le a
  unfold L
  rw [Nat.cast_add]
  let B := g.K a * T + 2 * j * (g.q a).totalDegree
  have hB : 0 ≤ B := by unfold B; positivity
  have hceil := (Nat.ceil_lt_add_one hB).le
  unfold B at hceil
  linear_combination
    r * hceil + (j : ℝ) * ht + 3 * (j : ℝ) * pt.width_budget a + 2 * (j : ℝ) * pt.width_deg a +
    hw + h * hj' + (j : ℝ) * hw +
    9 * h * hjT + (T : ℝ) * pt.floor +
    (2 * (Nat.cast_nonneg (α := ℝ) j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem norm_S [DecidableEq α] {T j : ℕ} (hj : 1 ≤ j)
    (hjT : (j : ℝ) ≤ 2 * u * T) (hjt : 3*j ≤ T)
    (a : α) (b : g.Row T j) (m : Mon σ j) :
    ‖g.S T j z a b m‖ ≤ exp (((T : ℝ) - 3*j) *
      (log (eval z (g.q a)) + r * g.K a) + 19*u*T*h) := by
  rcases b with ⟨a', i⟩
  rw [S, Matrix.of_apply]
  by_cases h' : a' = a
  swap
  · rw [ite_eq_right (by exact h'), norm_zero]
    exact (exp_pos _).le
  subst a'
  rw [ite_eq_left rfl]
  refine le_trans ?_ (exp_le_exp.mpr (pt.arch_book hj hjT a))
  apply scale_coeff_le pt.h_nn m
  rw [map_mul, map_pow, Real.exp_add,
    show (T : ℝ) - 2*j = ((T - 2*j : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; push_cast; rfl]
  exact (map_mul_le_mul _ _ _).trans
    (mul_le_mul (pt.scale_power _ (by omega) a) (pt.scale_monomial i)
      (apply_nonneg ..) (exp_pos _).le)
omit pt in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem dvd_S [DecidableEq α] (g : Plan σ α) (T j : ℕ) (z : σ → ℤ)
    (a : α) (b : g.Row T j) (m : Mon σ j) :
    eval z (g.q a) ^ (T - 3*j) ∣ g.S T j z a b m := by
  rw [S, Matrix.of_apply]
  split
  · rw [map_mul, map_pow]
    rw [show T - 3*j = T - 2*j - j by omega]
    simpa only [Finset.prod_singleton, constantCoeff_translate] using
      OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul ({()} : Finset Unit) (fun _ => translate z (g.q a))
        (fun _ => T - 2*j) (translate z (monomial b.2.val 1)) m.val m.le
  · exact dvd_zero _
omit pt in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem inf_int (v : Place ℚ) (hv : v.IsInf) (x : ℤ) : v.abv (x : ℚ) = ‖x‖ := by
  cases v with
  | inf w => exact w.map_intCast _
  | fin v => exact (Place.not_isInf_fin _ hv).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cost [DecidableEq α] {T j : ℕ} (hj : 1 ≤ j)
    (hjT : (j : ℝ) ≤ 2 * u * T) (hjt : 3*j ≤ T)
    (a : α) (v : Place ℚ) (b : g.Row T j) (m : Mon σ j) :
    letI := @Gauge.placeSystem.{0}
    v.abv (g.S T j z a b m : ℚ) ≤ exp (((T : ℝ) - 3*j) * g.price z r a v +
      Gauge.arch v (19*u*T*h)) := by
  let _ps := @Gauge.placeSystem.{0}
  by_cases hv : v.IsInf
  · rw [price, inf_int v hv, Gauge.arch_eq (v := v) hv, Gauge.arch_eq (v := v) hv,
      inf_int v hv, Int.norm_eq_abs (eval z _), Real.log_abs]
    exact pt.norm_S hj hjT hjt a b m
  rw [price, Gauge.arch_eq_zero (v := v) hv, Gauge.arch_eq_zero (v := v) hv, add_zero, add_zero,
    show (T : ℝ) - 3*j = ((T - 3*j : ℕ) : ℝ) by rw [Nat.cast_sub hjt]; push_cast; rfl,
    Real.exp_nat_mul]
  obtain ⟨d, hd⟩ := dvd_S g T j z a b m
  rw [hd, Int.cast_mul, Int.cast_pow, map_mul, map_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (v.abv.nonneg _) _)
    ((v.isNonarchimedean hv).apply_intCast_le_one (by simp) (by simp) (by simp))).trans
    (pow_le_pow_left₀ (v.abv.nonneg _) (Real.le_exp_log _) _)
end Plan.Point
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem light_select [Finite α] {f : α → Place ℚ → ℝ}
    (hf : letI := @Gauge.placeSystem.{0}; ∀ a, Gauge.Light (f a)) (a : Place ℚ → α) :
    letI := @Gauge.placeSystem.{0}
    Gauge.Light (fun v => f (a v) v) := by
  have h (a) : (Function.support (f a)).Finite := hf a
  change (Function.support (fun v => f (a v) v)).Finite
  exact (Set.finite_iUnion h).subset (fun v hv => Set.mem_iUnion.mpr ⟨a v, hv⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem J_le {u : ℝ} (hu : 0 ≤ u) (T : ℕ) : (J u T : ℝ) ≤ 2*u*T :=
  Nat.floor_le (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_J_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/100) (T : ℕ) :
    (3 : ℝ) * J u T ≤ T/2 := by
  linear_combination
    3 * J_le hu T + 6 * (T : ℝ) * hu' + 44/100 * (Nat.cast_nonneg (α := ℝ) T)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_J_le_nat {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/100) (T : ℕ) :
    3 * J u T ≤ T := by
  exact_mod_cast (three_J_le hu hu' T).trans (half_le_self (by positivity))
namespace Plan
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem light_price [Finite α] (g : Plan σ α) (z : σ → ℤ)
    (r : ℝ) (a : Place ℚ → α) :
    letI := @Gauge.placeSystem.{0}
    Gauge.Light (fun v => g.price z r (a v) v) :=
  letI := @Gauge.placeSystem.{0}
  letI := @Gauge.placeLaws.{0}
  light_select (f := g.price z r) (fun _ =>
    ((Gauge.hasMean_log _).add (Gauge.hasMean_arch _)).light) a
namespace Point
variable {g : Plan σ α} {u k h r : ℝ} {z : σ → ℤ} (pt : g.Point u k h z r)
include pt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upper [DecidableEq α] (hu : 0 < u) (hu' : u ≤ 1/100)
    (T : ℕ) (hj : 1 ≤ J u T)
    (a : α) (v : Place ℚ) (b : g.Row T (J u T)) (m : Mon σ (J u T)) :
    letI := @Gauge.placeSystem.{0}
    v.abv (g.S T (J u T) z a b m : ℚ) ≤ exp (Gauge.arch v (3*(T*h))) := by
  let _ps := @Gauge.placeSystem.{0}
  by_cases hv : v.IsInf
  · rw [inf_int v hv, Gauge.arch_eq (v := v) hv]
    refine (pt.norm_S hj (J_le hu.le T) (three_J_le_nat hu.le hu' T) a b m).trans
      (exp_le_exp.mpr ?_)
    have ht : (0 : ℝ) ≤ T - 3 * (J u T : ℝ) := sub_nonneg.mpr
      (by exact_mod_cast three_J_le_nat hu.le hu' T)
    have hh := pt.h_nn
    have hu'' : u ≤ 1/19 := by linarith only [hu']
    linear_combination
      ((T : ℝ)-3*(J u T : ℝ)) * pt.log_le a +
      ((T : ℝ)-3*(J u T : ℝ)) * pt.width_budget a +
      (19 * (T : ℝ) * h) * hu'' +
      6 * h * (Nat.cast_nonneg (α := ℝ) (J u T))
  rw [Gauge.arch_eq_zero (v := v) hv, exp_zero]
  exact (v.isNonarchimedean hv).apply_intCast_le_one (by simp) (by simp) (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem saving [Finite α] [DecidableEq α] (hu : 0 < u) (hu' : u ≤ 1/100)
    (T : ℕ) (hj : 1 ≤ J u T) :
    letI := @Gauge.placeSystem.{0}
    ∃ f : Place ℚ → ℝ, Gauge.Light f ∧ Gauge.mean f ≤ -u * (T*h) ∧
      ∀ v, ∃ a, ∀ b m,
        v.abv (g.S T (J u T) z a b m : ℚ) ≤ exp (f v) := by
  let _ps := @Gauge.placeSystem.{0}
  let _pl := @Gauge.placeLaws.{0}
  obtain ⟨a, ha⟩ := pt.saved
  have mean := ((g.light_price z r a).hasMean.const_mul ((T : ℝ) - 3*J u T)).add
    (Gauge.hasMean_arch (19*u*T*h))
  refine ⟨_, mean.light, ?_, fun v =>
    ⟨a v, pt.cost hj (J_le hu.le T) (three_J_le_nat hu.le hu' T) _ _⟩⟩
  rw [mean.eq]
  have ht : (0 : ℝ) ≤ T - 3 * (J u T : ℝ) := sub_nonneg.mpr
    (by exact_mod_cast three_J_le_nat hu.le hu' T)
  have hh := pt.h_nn
  linear_combination
    ((T : ℝ)-3*(J u T : ℝ)) * ha +
    (50*u*h) * three_J_le hu.le hu' T + (5*u*h) * (Nat.cast_nonneg (α := ℝ) T)
end Point
end Plan
end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end
end Source458
end Port322
namespace Port322
section Source522
section
noncomputable section
open Module MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure GloballyValuedField (K : Type) [Field K] (V : Type) [MeasurableSpace V] where
  μ : Measure V
  abs : V → AbsoluteValue K ℝ
  nonarch (v) : IsNonarchimedean (abs v)
  integrable (x : K) : Integrable (fun v => Real.log (abs v x)) μ
  prod_eq (x : K) : ∫ v, Real.log (abs v x) ∂μ = 0
  small : Countable K ∨ ∀ s : Set V, MeasurableSet s
variable {K : Type} [Field K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure UltrametricSeminorm (v : AbsoluteValue K ℝ) (E : Type) [AddCommGroup E] [Module K E] where
  /- field -/ toFun : E → ℝ
  /- field -/ nonneg' (x) : 0 ≤ toFun x
  /- field -/ add_le' (x y) : toFun (x+y) ≤ max (toFun x) (toFun y)
  /- field -/ smul' (a : K) (x) : toFun (a • x) = v a * toFun x
namespace UltrametricSeminorm
variable {v : AbsoluteValue K ℝ} {E : Type} [AddCommGroup E] [Module K E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev seminormFunLike : FunLike (UltrametricSeminorm v E) E ℝ where
  coe := toFun
  coe_injective := by rintro ⟨_⟩ ⟨_⟩ h; cases h; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ext (p q : UltrametricSeminorm v E) (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  let _ := @seminormFunLike
  exact DFunLike.ext p q h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma nonneg (p : UltrametricSeminorm v E) (x) : 0 ≤ p.toFun x := p.nonneg' x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma add_le (p : UltrametricSeminorm v E) (x y) : p.toFun (x+y) ≤ max (p.toFun x) (p.toFun y) := p.add_le' ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma smul (p : UltrametricSeminorm v E) (a : K) (x) : p.toFun (a • x) = v a * p.toFun x := p.smul' ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma zero (p : UltrametricSeminorm v E) : p.toFun 0 = 0 := by simpa using p.smul 0 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def comp {F : Type} [AddCommGroup F] [Module K F] (p : UltrametricSeminorm v E) (f : F →ₗ[K] E) : UltrametricSeminorm v F := {
  toFun x := p.toFun (f x)
  nonneg' _ := p.nonneg _
  , add_le' _ _ := by rw [map_add]; apply p.add_le
  smul' _ _ := by rw [map_smul]; apply p.smul }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def det {ι : Type} [Fintype ι] (p : UltrametricSeminorm v E) (x : ι → E) : ℝ := by
  classical
  exact ⨅ b : Basis ι K E, v (b.det x) * ∏ i, p.toFun (b i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Nondegenerate (p : UltrametricSeminorm v E) : Prop :=
  ∀ f : E →ₗ[K] K, ∃ C : ℝ, ∀ x, v (f x) ≤ C * p.toFun x
end UltrametricSeminorm
variable {V : Type} [MeasurableSpace V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def AdelicMetric (G : GloballyValuedField K V) (E : Type) [AddCommGroup E] [Module K E] :=
  ∀ v : V, UltrametricSeminorm (G.abs v) E
namespace AdelicMetric
variable {G : GloballyValuedField K V} {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
example (m : AdelicMetric G E) (v : V) (x : E) : ℝ := (m v).toFun x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Good (m : AdelicMetric G E) : Prop where
  measurable (x : E) : AEMeasurable (fun v => (m v).toFun x) G.μ
  bounded (x : E) : ∃ g : V → ℝ, Integrable g G.μ ∧ ∀ᵐ v ∂G.μ, (m v).toFun x ≤ Real.exp (g v)
  lower (f : E →ₗ[K] K) : ∃ g : V → ℝ, Integrable g G.μ ∧
    ∀ᵐ v ∂G.μ, ∀ x, G.abs v (f x) ≤ Real.exp (g v) * (m v).toFun x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def comp (m : AdelicMetric G E) (f : F →ₗ[K] E) : AdelicMetric G F := fun v => (m v).comp f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sub (m : AdelicMetric G E) (S : Submodule K E) : AdelicMetric G S := m.comp S.subtype
variable [FiniteDimensional K E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def deg (m : AdelicMetric G E) : ℝ :=
  - ∫ v, Real.log ((m v).det (finBasis K E)) ∂G.μ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def MaxLE (m : AdelicMetric G E) (r : ℝ) : Prop :=
  ∀ S : Submodule K E, (m.sub S).deg ≤ r * finrank K S
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def MinGE (m : AdelicMetric G E) (r : ℝ) : Prop :=
  ∀ S : Submodule K E, r * ((finrank K E : ℝ) - finrank K S) ≤ m.deg - (m.sub S).deg
end AdelicMetric
end OAI.NumberTheory.Vojta.Geometry
end
end
end Source522
section Source523
section
noncomputable section
open MeasureTheory Module
namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
variable {K V : Type} [Field K] [MeasurableSpace V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Steps (G : GloballyValuedField K V) (τ : V → ℝ) : Prop where
  meas : AEMeasurable τ G.μ
  nonneg : ∀ᵐ v ∂G.μ, 0 ≤ τ v
  discrete : ∀ᵐ v ∂G.μ, ∀ x : K, Real.log (G.abs v x) ≤ 0 ∨ τ v ≤ Real.log (G.abs v x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def logJacAt (G : GloballyValuedField K V) (τ : V → ℝ)
    {k : Type} [Field k] [Algebra k K] {E : IntermediateField k K}
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι E Ω[E⁄k])
    (y : ι → E) (v : V) : ℝ :=
  Real.log (G.abs v (b.det (fun i => dlog k (y i)) : K)) -
    if (∀ i, G.abs v (y i : K) = 1) then 0 else τ v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def LogJac (G : GloballyValuedField K V) (k : Type) [Field k] [Algebra k K] (τ : V → ℝ) : Prop :=
  ∀ (E : IntermediateField k K) (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : ι → E),
    AlgebraicIndependent k x →
    IntermediateField.adjoin k (Set.range x) = ⊤ →
    ∀ (b : Basis ι E Ω[E⁄k]) (α : Type) [Fintype α] [Nonempty α]
    (y : α → ι → E),
    (∀ a i, y a i ≠ 0) →
    (∀ a, b.det (fun i => dlog k (y a i)) ≠ 0) →
    ∫ v, (⨆ a, G.logJacAt τ b (y a) v) ∂G.μ ≤ 0
end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end Source523
section Source524
noncomputable section
open Filter
namespace OAI.NumberTheory.Vojta.Geometry
variable {ι : Type*} (u : Ultrafilter ι) (F : ι → Type*) [∀ i, CommRing (F i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def ultraCon : RingCon (∀ i, F i) where
  r x y := ∀ᶠ i in u, x i = y i
  iseqv := {
    refl := fun _ => .of_forall fun _ => rfl
    symm := fun h => h.mono fun _ => Eq.symm
    trans := fun h k => (h.and k).mono fun _ e => e.1.trans e.2
  }
  mul' h k := (h.and k).mono fun _ e => congrArg₂ (· * ·) e.1 e.2
  add' h k := (h.and k).mono fun _ e => congrArg₂ (· + ·) e.1 e.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma ultraCon_isField (F : ι → Type*) [∀ i, Field (F i)] :
    IsField (ultraCon u F).Quotient := by
  refine ⟨⟨0, 1, fun h => ?_⟩, mul_comm, ?_⟩
  · have h : ∀ᶠ i in u, (0 : F i) = 1 :=
      ((ultraCon u F).eq (a := 0) (b := 1)).mp h
    obtain ⟨_, hi⟩ := h.exists
    exact zero_ne_one hi
  · intro a
    obtain ⟨x, rfl⟩ := (ultraCon u F).mk'_surjective a
    intro h
    have hx : ∀ᶠ i in u, x i ≠ 0 :=
      Ultrafilter.frequently_iff_eventually.mp <| not_eventually.mp
        (fun e => h (((ultraCon u F).eq (a := x) (b := 0)).mpr e))
    refine ⟨(ultraCon u F).mk' x⁻¹, ?_⟩
    rw [← map_mul]
    exact ((ultraCon u F).eq (a := _) (b := 1)).mpr
      (hx.mono fun _ e => mul_inv_cancel₀ e)
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Ultrafield : Type _ := (ultraCon u F).Quotient
namespace Ultrafield
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev instCommRing : CommRing (Ultrafield u F) :=
  inferInstanceAs (CommRing (ultraCon u F).Quotient)
variable {u F}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mk : letI := instCommRing u F; (∀ i, F i) →+* Ultrafield u F := (ultraCon u F).mk'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mk_surjective : Function.Surjective (mk (u := u) (F := F)) :=
  (ultraCon u F).mk'_surjective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mk_eq_mk {x y : ∀ i, F i} :
    mk (u := u) x = mk y ↔ ∀ᶠ i in u, x i = y i := (ultraCon u F).eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rep (x : Ultrafield u F) : ∀ i, F i :=
  (mk_surjective x).choose
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mk_rep (x : Ultrafield u F) : mk (rep x) = x :=
  (mk_surjective x).choose_spec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mk_ne_mk {x y : ∀ i, F i} :
    mk (u := u) x ≠ mk y ↔ ∀ᶠ i in u, x i ≠ y i := by
  rw [Ne, mk_eq_mk, not_eventually, Ultrafilter.frequently_iff_eventually]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mk_eq_zero {x : ∀ i, F i} :
    letI := instCommRing u F; mk (u := u) x = 0 ↔ ∀ᶠ i in u, x i = 0 := by
  let _ := instCommRing u F
  rw [← map_zero mk, mk_eq_mk]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mk_ne_zero {x : ∀ i, F i} :
    letI := instCommRing u F; mk (u := u) x ≠ 0 ↔ ∀ᶠ i in u, x i ≠ 0 := by
  let _ := instCommRing u F
  rw [← map_zero mk, mk_ne_mk]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mk_eq_iff {x : ∀ i, F i} {y : Ultrafield u F} :
    mk x = y ↔ ∀ᶠ i in u, x i = rep y i := by
  rw [← mk_eq_mk, mk_rep]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eventually_rep_mk (u : Ultrafilter ι) (x : ∀ i, F i) :
    ∀ᶠ i in u, rep (mk (u := u) x) i = x i :=
  mk_eq_mk.mp (mk_rep _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ultrafieldCharZero [∀ i, CharZero (F i)] :
    letI := instCommRing u F
    CharZero (Ultrafield u F) := by
  let _ := instCommRing u F
  constructor
  intro m n h
  have H : mk (u := u) (m : ∀ i, F i) = mk n := by rw [map_natCast, map_natCast, h]
  simp only [mk_eq_mk, Pi.natCast_apply, Nat.cast_inj] at H
  exact H.exists.choose_spec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lift {R : Type*} [NonAssocSemiring R] (f : (∀ i, F i) →+* R)
    (h : ∀ x y, (∀ᶠ i in u, x i = y i) → f x = f y) :
    letI := instCommRing u F; Ultrafield u F →+* R :=
  (ultraCon u F).lift f (fun _ _ => h _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma lift_mk {R : Type*} [NonAssocSemiring R] (f : (∀ i, F i) →+* R)
    (h : ∀ x y, (∀ᶠ i in u, x i = y i) → f x = f y)
    (x : ∀ i, F i) :
    lift f h (mk x) = f x := by rfl
variable {G : ι → Type*} [∀ i, CommRing (G i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def map (f : ∀ i, F i →+* G i) :
    letI := instCommRing u F
    letI := instCommRing u G
    Ultrafield u F →+* Ultrafield u G :=
  letI := instCommRing u F
  letI := instCommRing u G
  lift (mk.comp (RingHom.pi fun i => (f i).comp (Pi.evalRingHom F i)))
    (fun _ _ h => mk_eq_mk.mpr (h.mono fun i e => congrArg (f i) e))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_mk (f : ∀ i, F i →+* G i) (x : ∀ i, F i) :
    map f (mk (u := u) x) = mk (fun i => f i (x i)) := by rfl
variable {κ : Type*} {v : Ultrafilter κ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def reindex (σ : κ → ι) (h : Tendsto σ v u) :
    letI := instCommRing u F
    letI := instCommRing v (fun j => F (σ j))
    Ultrafield u F →+* Ultrafield v (fun j => F (σ j)) :=
  letI := instCommRing u F
  letI := instCommRing v (fun j => F (σ j))
  lift (mk.comp (RingHom.pi fun j => Pi.evalRingHom F (σ j)))
    (fun _ _ e => mk_eq_mk.mpr (h.eventually e))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma reindex_mk (σ : κ → ι) (h : Tendsto σ v u) (x : ∀ i, F i) :
    reindex σ h (mk x) = mk (fun j => x (σ j)) := by rfl
section Germ
variable (u) (K : Type*) [CommRing K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def germEquiv :
    letI := instCommRing u (fun _ => K)
    Ultrafield u (fun _ => K) ≃+* Germ (u : Filter ι) K := by
  let _ := instCommRing u (fun _ => K)
  refine RingEquiv.ofBijective
    (lift (Germ.coeRingHom _) (fun _ _ h => Germ.coe_eq.mpr h)) ⟨?_, ?_⟩
  · intro x y e
    obtain ⟨_, rfl⟩ := mk_surjective x
    obtain ⟨_, rfl⟩ := mk_surjective y
    exact mk_eq_mk.mpr (Germ.coe_eq.mp e)
  · intro x
    refine Germ.inductionOn x fun f => ⟨mk f, ?_⟩
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma germEquiv_mk (x : ι → K) :
    germEquiv u K (mk x) = (x : Germ (u : Filter ι) K) := by rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma germEquiv_symm_coe (x : ι → K) :
    letI := instCommRing u (fun _ => K)
    (germEquiv u K).symm x = mk x :=
  letI := instCommRing u (fun _ => K)
  (germEquiv u K).symm_apply_eq.mpr (germEquiv_mk u K x).symm
end Germ
section Field
variable {F : ι → Type*} [∀ i, Field (F i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isField (u : Ultrafilter ι) (F : ι → Type*) [∀ i, Field (F i)] :
    letI := instCommRing u F; IsField (Ultrafield u F) := ultraCon_isField u F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev instField : Field (Ultrafield u F) :=
  letI := instCommRing u F
  (isField u F).toField
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mk_inv (x : ∀ i, F i) :
    letI := instField (u := u) (F := F)
    mk (u := u) x⁻¹ = (mk x)⁻¹ := by
  let _ := instField (u := u) (F := F)
  by_cases h : mk (u := u) x = 0
  · rw [h, Erdos322Aux.rootInvZero]
    simpa only [mk_eq_zero, Pi.inv_apply, inv_eq_zero] using h
  · apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← map_one mk]
    exact mk_eq_mk.mpr ((mk_ne_zero.mp h).mono fun _ => inv_mul_cancel₀)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mk_div (x y : ∀ i, F i) :
    letI := instField (u := u) (F := F)
    mk (u := u) (x / y) = mk x / mk y := by
  let _ := instField (u := u) (F := F)
  rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, mk_inv]
end Field
end Ultrafield
end
end OAI.NumberTheory.Vojta.Geometry
end
end Source524
section Source527
noncomputable section
namespace OAI.MeasureTheory.WeakLimit
open MeasureTheory Filter Topology
section
variable {Y : Type*} [TopologicalSpace Y]
    (cone : PointedCone ℝ C(Y, ℝ))
    (cone_pos : ∀ f : C(Y, ℝ), (∀ y, 0 ≤ f y) → f ∈ cone)
    (cone_some : ∀ f ∈ cone, ∃ y, 0 ≤ f y)
include cone_pos cone_some
variable [CompactSpace Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma extend :
    ∃ F : C(Y, ℝ) →ₗ[ℝ] ℝ, (∀ c, F (ContinuousMap.const _ c) = c) ∧
      ∀ f ∈ cone, 0 ≤ F f := by
  obtain ⟨y, _⟩ := cone_some _ cone.zero_mem
  let D : Submodule ℝ C(Y, ℝ) := {
    carrier := {f | ∀ z, f z = f y}
    zero_mem' := fun _ => rfl
    , add_mem' := fun p q z => congrArg₂ (· + ·) (p z) (q z)
    smul_mem' := fun c _ p z => congrArg (fun b => c • b) (p z) }
  let e := (ContinuousMap.evalCLM ℝ y).toLinearMap.toPMap D
  let C (c) : e.domain := ⟨ContinuousMap.const _ c, fun _ => rfl⟩
  refine (riesz_extension cone e ?_ ?_).imp fun F h =>
    ⟨fun c => h.1 (C c), h.2⟩
  · rintro ⟨f, m⟩ h
    obtain ⟨z, h⟩ := cone_some _ h
    rw [m z] at h
    exact h
  · intro f
    refine ⟨C ‖f‖, cone_pos _ fun x => ?_⟩
    have h := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs, abs_le] at h
    exact neg_le_iff_add_nonneg'.mp h.1
variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
open CompactlySupported
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma represent :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧
      ∀ f ∈ cone, 0 ≤ ∫ y, f y ∂μ := by
  obtain ⟨F, c, p⟩ := extend cone cone_pos cone_some
  let Λ : C_c(Y, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => F f.toContinuousMap
      map_add' := fun _ _ => F.map_add _ _
      map_smul' := fun _ _ => F.map_smul _ _
      monotone' := fun _ _ h => sub_nonneg.mp ((map_sub F _ _).symm ▸
        p _ (cone_pos _ fun _ => sub_nonneg.mpr (h _))) }
  let μ := RealRMK.rieszMeasure Λ
  have h (f : C(Y, ℝ)) : ∫ y, f y ∂μ = F f :=
    RealRMK.integral_rieszMeasure Λ ⟨f, .of_compactSpace _⟩
  refine ⟨μ, ⟨?_⟩, fun f m => (h f).symm ▸ p f m⟩
  rw [← ofReal_measureReal]
  have e := (h _).trans (c 1)
  simp only [ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_one] at e
  simp [e]
end
variable {I Y : Type*} {X : I → Type*}
variable [TopologicalSpace Y] [∀ i, TopologicalSpace (X i)]
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Stage (Z : Type*) [TopologicalSpace Z] where
  mean : C(Z, ℝ) →ₗ[ℝ] ℝ
  const (c : ℝ) : mean (ContinuousMap.const _ c) = c
  good : Set Z
  upper (f) : ∃ z ∈ good, mean f ≤ f z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PointwiseLimit (U : Ultrafilter I) (L : (∀ i, X i) → Y)
    (f : C(Y, ℝ)) (g : ∀ i, C(X i, ℝ)) : Prop :=
  ∀ x, Tendsto (fun i => g i (x i)) U (𝓝 (f (L x)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HasWeakLimit (A : ∀ i, Stage (X i)) (U : Ultrafilter I)
    (L : (∀ i, X i) → Y) [MeasurableSpace Y] (μ : Measure Y) : Prop :=
  ∀ (f : C(Y, ℝ)) (g : ∀ i, C(X i, ℝ)), PointwiseLimit U L f g →
    Tendsto (fun i => (A i).mean (g i)) U (𝓝 (∫ y, f y ∂μ))
end
variable (A : ∀ i, Stage (X i)) (U : Ultrafilter I) (L : (∀ i, X i) → Y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def cone : PointedCone ℝ C(Y, ℝ) := {
  carrier := {f | ∃ g : ∀ i, C(X i, ℝ), (∀ᶠ i in U, 0 ≤ (A i).mean (g i)) ∧
    ∀ x, (∀ i, x i ∈ (A i).good) →
      ∃ r ≤ f (L x), Tendsto (fun i => g i (x i)) U (𝓝 r)}
  zero_mem' := ⟨fun _ => 0, by simp, fun _ _ => ⟨0, le_rfl, tendsto_const_nhds⟩⟩
  , add_mem' := by
    rintro a b ⟨g, m, r⟩ ⟨h, n, s⟩
    refine ⟨fun i => g i + h i, ?_, fun x hx => ?_⟩
    · filter_upwards [m, n] with i p q
      rw [map_add]
      exact add_nonneg p q
    · obtain ⟨_, p, t⟩ := r x hx
      obtain ⟨_, q, u⟩ := s x hx
      exact ⟨_, add_le_add p q, t.add u⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ a ⟨g, m, r⟩
    refine ⟨fun i => c • g i, ?_, fun x hx => ?_⟩
    · filter_upwards [m] with i p
      rw [map_smul]
      exact mul_nonneg hc p
    · obtain ⟨_, p, t⟩ := r x hx
      exact ⟨_, mul_le_mul_of_nonneg_left p hc, t.const_mul c⟩ }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma cone_pos {f : C(Y, ℝ)}
    (h : ∀ x, (∀ i, x i ∈ (A i).good) → 0 ≤ f (L x)) :
    f ∈ cone A U L :=
  ⟨fun _ => 0, by simp, fun x hx => ⟨0, h x hx, tendsto_const_nhds⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma cone_some {f : C(Y, ℝ)} (h : f ∈ cone A U L) :
    ∃ y, 0 ≤ f y := by
  obtain ⟨g, m, r⟩ := h
  choose x hx h using fun i => (A i).upper (g i)
  obtain ⟨_, p, t⟩ := r x hx
  exact ⟨_, le_trans (ge_of_tendsto t (m.mono fun i hi => hi.trans (h i))) p⟩
variable [CompactSpace Y]
variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
omit [T2Space Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma int (f : C(Y, ℝ)) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_measure {S : Set Y} (hs : IsClosed S)
    (good : ∀ x, (∀ i, x i ∈ (A i).good) → L x ∈ S) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ HasWeakLimit A U L μ ∧ μ.support ⊆ S := by
  obtain ⟨μ, hμ, p⟩ := represent (cone A U L)
    (fun _ h => cone_pos _ _ _ fun _ _ => h _) (fun _ => cone_some _ _ _)
  have up (f) (g) (r : PointwiseLimit U L f g) (b : ℝ) (hb : ∫ y, f y ∂μ < b) :
      ∀ᶠ i in U, (A i).mean (g i) < b := by
    by_contra hn
    have m : ∀ᶠ i in U, ¬ (A i).mean (g i) < b := Ultrafilter.compl_mem_iff_notMem.mpr hn
    have h : f - ContinuousMap.const Y b ∈ cone A U L := by
      refine ⟨fun i => g i - ContinuousMap.const _ b, ?_,
        fun x _ => ⟨_, le_rfl, (r x).sub_const b⟩⟩
      filter_upwards [m] with i h
      rwa [map_sub, (A i).const, sub_nonneg, ← not_lt]
    have e := p _ h
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply,
      integral_sub (int f μ) (integrable_const b), integral_const,
      probReal_univ, one_smul, sub_nonneg] at e
    exact hb.not_ge e
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro f g r
    refine tendsto_order.2 ⟨fun b hb => ?_, up f g r⟩
    simpa using up (-f) (fun i => -g i) (fun x => (r x).neg) (-b) (by simpa [integral_neg] using hb)
  · intro y hy
    by_contra hn
    obtain ⟨f, z, o, r⟩ := exists_continuous_zero_one_of_isClosed
      hs isClosed_singleton (Set.disjoint_singleton_right.mpr hn)
    have k := p (-f) (cone_pos _ _ _ fun x hx => by simp [z (good x hx)])
    rw [show (⇑(-f)) = fun y => -f y from rfl, integral_neg, neg_nonneg] at k
    have e := (integral_eq_zero_iff_of_nonneg (fun y => (r y).1) (int f μ)).mp
      (k.antisymm (integral_nonneg fun y => (r y).1))
    have h : f y = 0 := Measure.support_subset_of_isClosed
      (isClosed_eq f.continuous continuous_const) e hy
    rw [o (Set.mem_singleton y)] at h
    exact one_ne_zero h
end OAI.MeasureTheory.WeakLimit
end
end Source527
end Port322
namespace Port322
section Source367
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IRes {K S X Y : Type} [CommRing K] (R : Subring K)
    (L : Layout S X) (T : X → K) (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → R, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x, y)
end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end Source367
section Source368
noncomputable section
variable {X Y I S K : Type} [CommRing K] {R : Subring K}
  [Finite X] [Fintype I]
open OAI.NumberTheory.Transcendence.Tensor
variable {s : Finset S} {L : Layout S X} {M : Layout S Y}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma OAI.NumberTheory.Transcendence.Tensor.Layout.IRes.sum_shared
    {T : X → K} {U : I → Y → K} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    (h : ∀ i, L.IRes R T M (U i)) :
    (L.prod (Layout.shared (Subtype.val : s → S) I)).IRes R
      (tmul T (OAI.NumberTheory.Transcendence.Tensor.shared s I K)) M (∑ i, U i) := by
  classical
  let := Fintype.ofFinite X
  have : Nonempty (↥s) := hs.to_subtype
  simp only [Layout.IRes, finsum_eq_sum_of_fintype] at h ⊢
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice h
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice fun i =>
    (hf i).1.factor_nonempty s hs
      ((L.supp_prod M).trans (Set.union_subset hL hM))
  let k (a : s) (p : (X × (s → I)) × Y) :=
    g (p.1.2 a) a (p.1.1, p.2)
  refine ⟨fun p => ∏ a, k a p,
    Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q e
    dsimp only [k]
    rw [e.1.2 a rfl]
    exact (hg _).1 _ _ _ ⟨e.1.1, e.2⟩
  intro y
  simp only [Finset.sum_apply, Fintype.sum_prod_type, tmul_apply,
    fun i => (hf i).2, mul_assoc, ← Finset.mul_sum, Layout.sum_shared_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hg i).2, ← Finset.prod_attach]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock.extract
    {T : I → X → K} {U : Y → K} (ht : OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock s L T) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    {J : Type} (e : J → I) (he : Function.Injective e)
    (h : ∀ j, L.IRes R (T (e j)) M U) :
    L.IRes R (∑ i, T i) (M.prod (Layout.shared (Subtype.val : s → S) J))
      (tmul U (shared s J K)) := by
  classical
  let := Fintype.ofFinite X
  simp only [Layout.IRes, finsum_eq_sum_of_fintype] at h ⊢
  choose F hF hU using h
  choose g hg hprod using fun j => (hF j).factor_nonempty s hs
    ((L.supp_prod M).trans (Set.union_subset hL hM))
  let P (a : s) (x : X) (j : J) := ∃ z, L.rel a x z ∧ T (e j) z ≠ 0
  let k (a : s) (p : X × Y × (s → J)) :=
    if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1, p.2.1) else 0
  refine ⟨fun p => ∏ a, k a p,
    Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q r
    dsimp only [k]
    rw [r.2.2 a rfl]
    exact if_congr (exists_congr (fun z => and_congr_left (fun _ =>
      ⟨L.trans (L.symm r.1), L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1, r.2.1⟩) rfl
  rintro ⟨y, f⟩
  let b : s := ⟨hs.choose, hs.choose_spec⟩
  rw [tmul_apply, hU (f b) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have zero (i) (a : s) (hi : i ≠ e (f a)) :
      T i x * (↑(∏ c, k c (x, y, f)) : K) = 0 := by
    by_cases hx : T i x = 0
    · rw [hx, zero_mul]
    have : k a (x, y, f) = 0 := by
      refine ite_eq_right ?_
      rintro ⟨z, r, hz⟩
      exact hi (ht _ a.property _ _ _ _ r hx hz)
    rw [Finset.prod_eq_zero (Finset.mem_univ a) this, Subring.coe_zero, mul_zero]
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_eq_single (e (f b))
    (fun i _ hi => zero i b hi) (by simp)]
  unfold shared
  split
  · rename_i hf
    rw [mul_one]
    by_cases hx : T (e (f b)) x = 0
    · simp [hx]
    rw [hprod, ← Finset.prod_attach]
    congr 2
    refine Finset.prod_congr rfl fun a _ => ?_
    dsimp only [k]
    have heq : f a = f b := hf a b
    rw [ite_eq_left (show P a x (f a) from heq.symm ▸
      (show P a x (f b) from ⟨x, L.refl _ _, hx⟩)), heq]
  · rename_i hf
    obtain ⟨a, ha⟩ : ∃ a, f b ≠ f a :=
      not_forall.mp (fun h => hf (fun i j => (h i).symm.trans (h j)))
    rw [mul_zero, zero _ a (he.ne ha)]
end
end Source368
section Source369
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure View (S X : Type) where
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  fin : Set.Finite {s | ∃ x y, ¬ rel s x y}
namespace View
variable {S S' X Y : Type} {A : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ext {V W : View S X} (h : ∀ s x y, V.rel s x y ↔ W.rel s x y) : V = W := by
  have e : V.rel = W.rel := by funext s x y; exact propext (h ..)
  cases V; cases W; cases e; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def supp (V : View S X) : Set S := {s | ∃ x y, ¬ V.rel s x y}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_supp (V : View S X) : V.supp.Finite := V.fin
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rel_of_notMem (V : View S X) {s : S} (h : s ∉ V.supp) (x y : X) :
    V.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x, y, hn⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem refl (V : View S X) (s : S) (x : X) : V.rel s x x :=
  (V.equivalence s).refl x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symm (V : View S X) {s : S} {x y : X} (h : V.rel s x y) : V.rel s y x :=
  (V.equivalence s).symm h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trans (V : View S X) {s : S} {x y z : X}
    (h : V.rel s x y) (k : V.rel s y z) : V.rel s x z :=
  (V.equivalence s).trans h k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Has (V : View S X) (s : S) (f : X → A) : Prop :=
  ∀ ⦃x y⦄, V.rel s x y → f x = f y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Separates (V : View S X) : Prop :=
  ∀ ⦃x y⦄, (∀ s, V.rel s x y) → x = y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev orderData : PartialOrder (View S X) where
  le V W := ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y
  le_refl _ _ _ _ := id
  le_trans _ _ _ h k _ _ _ l := h (k l)
  le_antisymm _ _ h k := ext fun _ _ _ => ⟨fun l => k l, fun l => h l⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem le_def {V W : View S X} :
    let _vo := @orderData
    V ≤ W ↔ ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev botData : @OrderBot (View S X) (@orderData S X).toLE :=
  let _vo := @orderData
  { bot :=
      { rel := fun _ _ _ => True
        equivalence := fun _ => ⟨fun _ => ⟨⟩, fun _ => ⟨⟩, fun _ _ => ⟨⟩⟩
        fin := by simp }
    bot_le _ _ _ _ _ := trivial }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rel_bot (s : S) (x y : X) :
    let _vo := @orderData
    let _vb := @botData
    (⊥ : View S X).rel s x y := trivial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev inhabitedData : Inhabited (View S X) :=
  let _vo := @orderData
  let _vb := @botData
  ⟨⊥⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev supData : SemilatticeSup (View S X) where
  toPartialOrder := orderData
  sup V W :=
    { rel := fun s x y => V.rel s x y ∧ W.rel s x y
      equivalence := fun _ =>
        ⟨fun x => ⟨V.refl _ x, W.refl _ x⟩,
         fun h => ⟨V.symm h.1, W.symm h.2⟩,
         fun h k => ⟨V.trans h.1 k.1, W.trans h.2 k.2⟩⟩
      fin := (V.fin.union W.fin).subset (by
        rintro s ⟨x, y, h⟩
        rcases not_and_or.mp h with h | h
        · exact Or.inl ⟨x, y, h⟩
        · exact Or.inr ⟨x, y, h⟩) }
  le_sup_left _ _ _ _ _ := And.left
  le_sup_right _ _ _ _ _ := And.right
  sup_le _ _ _ h k _ _ _ l := ⟨h l, k l⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rel_sup (V W : View S X) (s : S) (x y : X) :
    let _vs := @supData
    (V ⊔ W).rel s x y ↔ V.rel s x y ∧ W.rel s x y := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def join {I : Sort*} [Finite I] (V : I → View S X) : View S X where
  rel s x y := ∀ i, (V i).rel s x y
  equivalence _ :=
    ⟨fun _ i => (V i).refl ..,
     fun h i => (V i).symm (h i),
     fun h k i => (V i).trans (h i) (k i)⟩
  fin := (Set.finite_iUnion fun i => (V i).fin).subset (by
    rintro s ⟨x, y, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Set.mem_iUnion.mpr ⟨i, x, y, hi⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rel_join {I : Sort*} [Finite I] (V : I → View S X) (s : S) (x y : X) :
    (join V).rel s x y ↔ ∀ i, (V i).rel s x y := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def copy (s : S) (f : X → A) : View S X where
  rel t x y := t = s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := (Set.finite_singleton s).subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rel_copy (s : S) (f : X → A) (t : S) (x y : X) :
    (copy s f).rel t x y ↔ (t = s → f x = f y) := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def copies (s : Finset S) (f : X → A) : View S X where
  rel t x y := t ∈ s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := s.finite_toSet.subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rel_copies (s : Finset S) (f : X → A) (t : S) (x y : X) :
    (copies s f).rel t x y ↔ (t ∈ s → f x = f y) := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def atom (s : S) (X : Type) : View S X := copy s id
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def center [Zero S] (V : View S X) : View S X :=
  let _vs := @supData
  V ⊔ atom 0 X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rel_center [Zero S] (V : View S X) (s : S) (x y : X) :
    V.center.rel s x y ↔ V.rel s x y ∧ (s = 0 → x = y) := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def comap (V : View S X) (f : Y → X) : View S Y where
  rel s x y := V.rel s (f x) (f y)
  equivalence _ :=
    ⟨fun _ => V.refl .., fun h => V.symm h, fun h k => V.trans h k⟩
  fin := V.fin.subset (by
    rintro s ⟨x, y, h⟩
    exact ⟨_, _, h⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rel_comap (V : View S X) (f : Y → X) (s : S) (x y : Y) :
    (V.comap f).rel s x y ↔ V.rel s (f x) (f y) := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def map (V : View S X) (f : S → S') : View S' X where
  rel t x y := ∀ s, f s = t → V.rel s x y
  equivalence _ :=
    ⟨fun _ _ _ => V.refl .., fun h s e => V.symm (h s e),
     fun h k s e => V.trans (h s e) (k s e)⟩
  fin := (V.fin.image f).subset (by
    rintro t ⟨x, y, h⟩
    obtain ⟨s, hs⟩ := not_forall.mp h
    obtain ⟨e, n⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x, y, n⟩, e⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rel_map (V : View S X) (f : S → S') (t : S') (x y : X) :
    (V.map f).rel t x y ↔ ∀ s, f s = t → V.rel s x y := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def prod (V : View S X) (W : View S Y) : View S (X × Y) :=
  let _vs := @supData
  V.comap Prod.fst ⊔ W.comap Prod.snd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rel_prod (V : View S X) (W : View S Y) (s : S) (x y : X × Y) :
    (V.prod W).rel s x y ↔ V.rel s x.1 y.1 ∧ W.rel s x.2 y.2 := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pi {I : Type} [Finite I] {B : I → Type} (V : ∀ i, View S (B i)) :
    View S (∀ i, B i) :=
  join fun i => (V i).comap (· i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rel_pi {I : Type} [Finite I] {B : I → Type} (V : ∀ i, View S (B i)) (s : S)
    (x y : ∀ i, B i) :
    (pi V).rel s x y ↔ ∀ i, (V i).rel s (x i) (y i) := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pow (V : View S X) (n : ℕ) : View S (Fin n → X) :=
  pi fun _ => V
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rel_pow (V : View S X) (n : ℕ) (s : S) (x y : Fin n → X) :
    (V.pow n).rel s x y ↔ ∀ i, V.rel s (x i) (y i) := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Pure (V : View S X) {K : Type} [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, V.Has i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x
end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S X : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def view [Finite X] (L : Layout S X) : OAI.NumberTheory.ExtendedRiemannHypothesis.View S X where
  rel := L.rel
  equivalence := L.equivalence
  fin := L.finite_supp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rel_view [Finite X] (L : Layout S X) (s : S) (x y : X) :
    L.view.rel s x y ↔ L.rel s x y := Iff.rfl
end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end Source369

end Port322
