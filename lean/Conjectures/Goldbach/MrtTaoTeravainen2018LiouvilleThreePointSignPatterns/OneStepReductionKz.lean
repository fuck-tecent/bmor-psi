import Mathlib

/-!
# Hermite-KZ Lattice Basis Reduction with Exact Z-Span and Coordinate Bounds

Pure Mathlib module proving `hermite_kz_reduction_basis` (yielding a Z-basis of any
full-rank lattice with product of norms bounded by `2^(n*(n-1)/2) * |det|`) and the
associated Cramer-Hadamard coordinate bound `kz_basis_coord_bound`.
-/

namespace MrtTt2018

open Finset
open scoped RealInnerProductSpace

noncomputable section

private lemma nat_tri_succ_kz (n : ℕ) : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  rcases n with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    have heven : 2 ∣ (k + 1) * k := (Nat.even_mul_pred_self (k + 1)).two_dvd
    have heven2 : 2 ∣ (k + 1 + 1) * (k + 1) := by
      have : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [this]
      exact dvd_add heven (dvd_mul_right 2 _)
    have h1 : 2 * (k + 1 + (k + 1) * k / 2) = (k + 1 + 1) * (k + 1) := by
      have hm := Nat.mul_div_cancel' heven
      linarith
    have h2 : 2 * ((k + 1 + 1) * (k + 1) / 2) = (k + 1 + 1) * (k + 1) := Nat.mul_div_cancel' heven2
    omega

private lemma linearIndependent_of_det_ne_zero_kz {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) (v : Fin n → E) (hdet : b.det v ≠ 0) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmv : (b.toMatrix v).mulVec g = 0 := by
    ext i
    have h1 : b.equivFun (∑ j : Fin n, g j • v j) i = 0 := by
      rw [hg, map_zero, Pi.zero_apply]
    rw [map_sum, Finset.sum_apply] at h1
    simpa [Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, mul_comm] using h1
  have hisUnit : IsUnit (b.toMatrix v).det :=
    isUnit_iff_ne_zero.mpr (by simpa [Module.Basis.det_apply] using hdet)
  have hinv := congrArg ((b.toMatrix v)⁻¹.mulVec) hmv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hisUnit, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv
  intro i
  exact congrFun hinv i

private lemma mem_span_int_range_iff_kz {E : Type*} [AddCommGroup E] {m : ℕ}
    (a : Fin m → E) (u : E) :
    u ∈ Submodule.span ℤ (Set.range a) ↔ ∃ z : Fin m → ℤ, ∑ j : Fin m, z j • a j = u := by
  constructor
  · intro hu
    rcases (Finsupp.mem_span_range_iff_exists_finsupp (R := ℤ)).mp hu with ⟨c, rfl⟩
    exact ⟨fun j => c j, (Finsupp.sum_fintype c (fun i x => x • a i) (fun _ => zero_smul _ _)).symm⟩
  · rintro ⟨z, rfl⟩
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ (z j) (Submodule.subset_span (Set.mem_range_self j))

private lemma exists_shortest_lattice_vec_kz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) (a : Fin (n + 1) → E) (ha : LinearIndependent ℝ a) :
    ∃ v0 ∈ Submodule.span ℤ (Set.range a),
      v0 ≠ 0 ∧ ∀ u ∈ Submodule.span ℤ (Set.range a), u ≠ 0 → ‖v0‖ ≤ ‖u‖ := by
  classical
  let ba : Module.Basis (Fin (n + 1)) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank ha (by simp [hn])
  have hba : ∀ j, ba j = a j := fun j => by simp [ba]
  let Lc : E →L[ℝ] (Fin (n + 1) → ℝ) := ba.equivFun.toLinearMap.toContinuousLinearMap
  let B : ℤ := Int.ceil (‖Lc‖ * ‖a 0‖) + 1
  let box : Finset (Fin (n + 1) → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-B) B)
  let evalZ : (Fin (n + 1) → ℤ) → E := fun z => ∑ j : Fin (n + 1), z j • a j
  have hrepr : ∀ (z : Fin (n + 1) → ℤ) (j : Fin (n + 1)), Lc (evalZ z) j = (z j : ℝ) := by
    intro z j
    have hev : evalZ z = ∑ i : Fin (n + 1), (z i : ℝ) • ba i := by
      simp only [evalZ, hba, Int.cast_smul_eq_zsmul]
    change ba.equivFun (evalZ z) j = (z j : ℝ)
    rw [hev, map_sum, Finset.sum_apply]
    simp [Finsupp.single_apply]
  have hbox_mem : ∀ z : Fin (n + 1) → ℤ, ‖evalZ z‖ ≤ ‖a 0‖ → z ∈ box := by
    intro z hz
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hnorm1 : |(z j : ℝ)| ≤ ‖Lc (evalZ z)‖ := by
      rw [← hrepr z j, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (Lc (evalZ z)) j
    have hnorm2 : ‖Lc (evalZ z)‖ ≤ ‖Lc‖ * ‖evalZ z‖ := Lc.le_opNorm (evalZ z)
    have hnorm3 : ‖Lc‖ * ‖evalZ z‖ ≤ ‖Lc‖ * ‖a 0‖ :=
      mul_le_mul_of_nonneg_left hz (norm_nonneg Lc)
    have hB : ‖Lc‖ * ‖a 0‖ ≤ (B : ℝ) := by
      have hceil : ‖Lc‖ * ‖a 0‖ ≤ (Int.ceil (‖Lc‖ * ‖a 0‖) : ℝ) := Int.le_ceil _
      have hBcast : (B : ℝ) = (Int.ceil (‖Lc‖ * ‖a 0‖) : ℝ) + 1 := by simp [B]
      linarith
    have habs : |(z j : ℝ)| ≤ (B : ℝ) := hnorm1.trans (hnorm2.trans (hnorm3.trans hB))
    rcases abs_le.mp habs with ⟨hlo, hhi⟩
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  let S_short : Finset E := (box.image evalZ).erase 0
  have ha0_mem : a 0 ∈ S_short := by
    refine Finset.mem_erase.mpr ⟨ha.ne_zero 0, Finset.mem_image.mpr ?_⟩
    refine ⟨Pi.single 0 (1 : ℤ), hbox_mem _ ?_, ?_⟩
    · have heq : evalZ (Pi.single 0 (1 : ℤ)) = a 0 := by simp [evalZ]
      rw [heq]
    · simp [evalZ]
  obtain ⟨v0, hv0_mem, hv0_min⟩ :=
    Finset.exists_min_image S_short (fun u => ‖u‖) ⟨a 0, ha0_mem⟩
  have hv0_ne : v0 ≠ 0 := (Finset.mem_erase.mp hv0_mem).1
  have hv0_span : v0 ∈ Submodule.span ℤ (Set.range a) := by
    rcases Finset.mem_image.mp (Finset.mem_erase.mp hv0_mem).2 with ⟨z, _, rfl⟩
    exact (mem_span_int_range_iff_kz a _).mpr ⟨z, rfl⟩
  refine ⟨v0, hv0_span, hv0_ne, ?_⟩
  intro u hu hu0
  by_cases hle : ‖u‖ ≤ ‖a 0‖
  · rcases (mem_span_int_range_iff_kz a u).mp hu with ⟨z, rfl⟩
    have hu_short : evalZ z ∈ S_short :=
      Finset.mem_erase.mpr ⟨hu0, Finset.mem_image.mpr ⟨z, hbox_mem z hle, rfl⟩⟩
    exact hv0_min (evalZ z) hu_short
  · have hle0 : ‖v0‖ ≤ ‖a 0‖ := hv0_min (a 0) ha0_mem
    linarith

lemma abs_det_eq_of_span_int_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) (a v : Fin n → E)
    (ha : LinearIndependent ℝ a) (hv : LinearIndependent ℝ v)
    (hspan : Submodule.span ℤ (Set.range v) = Submodule.span ℤ (Set.range a)) :
    |b.det v| = |b.det a| := by
  have ha_Z : LinearIndependent ℤ a := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgR : ∑ i : Fin n, (g i : ℝ) • a i = 0 := by
      simpa only [Int.cast_smul_eq_zsmul] using hg
    have h0 := Fintype.linearIndependent_iff.mp ha (fun i => (g i : ℝ)) hgR
    intro i; exact_mod_cast h0 i
  have hv_Z : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgR : ∑ i : Fin n, (g i : ℝ) • v i = 0 := by
      simpa only [Int.cast_smul_eq_zsmul] using hg
    have h0 := Fintype.linearIndependent_iff.mp hv (fun i => (g i : ℝ)) hgR
    intro i; exact_mod_cast h0 i
  let Λ : Submodule ℤ E := Submodule.span ℤ (Set.range a)
  let ba : Module.Basis (Fin n) ℤ Λ := Module.Basis.span ha_Z
  let bv0 : Module.Basis (Fin n) ℤ (Submodule.span ℤ (Set.range v)) := Module.Basis.span hv_Z
  let bv : Module.Basis (Fin n) ℤ Λ := bv0.map (LinearEquiv.ofEq _ _ hspan)
  have hba_coe : ∀ j : Fin n, ((ba j : Λ) : E) = a j := fun j => Module.Basis.coe_span_apply ha_Z j
  have hbv_coe : ∀ j : Fin n, ((bv j : Λ) : E) = v j := fun j => Module.Basis.coe_span_apply hv_Z j
  let P : Matrix (Fin n) (Fin n) ℤ := ba.toMatrix bv
  let Q : Matrix (Fin n) (Fin n) ℤ := bv.toMatrix ba
  have hPQ : P * Q = 1 := by simp [P, Q]
  have hPdet_abs : |((P.det : ℤ) : ℝ)| = 1 := by
    have hmul : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  have htoMat_eq : b.toMatrix v = b.toMatrix a * (Int.castRingHom ℝ).mapMatrix P := by
    ext i j
    rw [Matrix.mul_apply, Module.Basis.toMatrix_apply]
    have hvj : v j = ∑ k : Fin n, (P k j : ℝ) • a k := by
      have hsum := (ba.sum_repr (bv j)).symm
      have hcoe := congrArg Subtype.val hsum
      simp only [Submodule.coe_sum, SetLike.val_smul, hba_coe, hbv_coe] at hcoe
      simpa [P, Module.Basis.toMatrix_apply, Int.cast_smul_eq_zsmul] using hcoe
    change b.equivFun (v j) i = _
    rw [hvj, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
      Matrix.map_apply, Int.coe_castRingHom, Module.Basis.toMatrix_apply,
      Module.Basis.equivFun_apply, mul_comm]
  rw [Module.Basis.det_apply, htoMat_eq, Matrix.det_mul,
    ← RingHom.map_det (Int.castRingHom ℝ), abs_mul, ← Module.Basis.det_apply]
  simp only [Int.coe_castRingHom, hPdet_abs, mul_one]

set_option maxHeartbeats 800000 in
/-- Hermite-KZ lattice basis reduction returning an exact Z-basis `v` of
`Submodule.span ℤ (Set.range a)` with `∏ i, ‖v i‖ ≤ 2^(n*(n-1)/2) * |e.toBasis.det a|`. -/
theorem hermite_kz_reduction_basis :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (_hn : Module.finrank ℝ E = n)
      (e : OrthonormalBasis (Fin n) ℝ E)
      (a : Fin n → E) (_ha : LinearIndependent ℝ a),
    ∃ v : Fin n → E,
      LinearIndependent ℝ v ∧
      Submodule.span ℤ (Set.range v) = Submodule.span ℤ (Set.range a) ∧
      (∏ i : Fin n, ‖v i‖) ≤ (2 : ℝ) ^ (n * (n - 1) / 2) * |e.toBasis.det a|
  | 0, E, _, _, _, _, e, a, _ => by
      refine ⟨Fin.elim0, linearIndependent_empty_type, ?_, by simp⟩
      have hr1 : Set.range (Fin.elim0 : Fin 0 → E) = ∅ := Set.range_eq_empty _
      have hr2 : Set.range a = ∅ := Set.range_eq_empty _
      rw [hr1, hr2]
  | n + 1, E, _, _, _, hn, e, a, ha => by
      classical
      let Λ : Submodule ℤ E := Submodule.span ℤ (Set.range a)
      obtain ⟨v0, hv0_mem, hv0_ne, hv0_min⟩ := exists_shortest_lattice_vec_kz hn a ha
      have hv0_pos : 0 < ‖v0‖ := norm_pos_iff.mpr hv0_ne
      have hv0_sq_ne : ‖v0‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv0_pos.ne'
      let V : Submodule ℝ E := (Submodule.span ℝ ({v0} : Set E))ᗮ
      have hV_mem_iff : ∀ x : E, x ∈ V ↔ ⟪x, v0⟫ = 0 := fun x =>
        Submodule.mem_orthogonal_singleton_iff_inner_left
      have hV_dim : Module.finrank ℝ V = n := by
        have hsum : Module.finrank ℝ (Submodule.span ℝ ({v0} : Set E)) + Module.finrank ℝ V =
            Module.finrank ℝ E :=
          Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v0} : Set E))
        have h1 : Module.finrank ℝ (Submodule.span ℝ ({v0} : Set E)) = 1 :=
          finrank_span_singleton hv0_ne
        omega
      let π : E →ₗ[ℝ] V :=
        { toFun := fun x => ⟨x - (⟪x, v0⟫ / ‖v0‖ ^ 2) • v0, by
            rw [hV_mem_iff, inner_sub_left, inner_smul_left]
            simp only [conj_trivial, real_inner_self_eq_norm_sq]
            field_simp [hv0_sq_ne]; ring⟩
          map_add' := fun x y => by
            ext; simp only [Submodule.coe_add, inner_add_left, add_div, add_smul]; abel
          map_smul' := fun c x => by
            ext; simp only [RingHom.id_apply, SetLike.val_smul, inner_smul_left, conj_trivial,
              mul_div_assoc, smul_sub, smul_smul] }
      have hπ_coe : ∀ x : E, (π x : E) = x - (⟪x, v0⟫ / ‖v0‖ ^ 2) • v0 := fun _ => rfl
      have hπ_v0 : π v0 = 0 := by
        ext
        simp only [hπ_coe, Submodule.coe_zero, real_inner_self_eq_norm_sq,
          div_self hv0_sq_ne, one_smul, sub_self]
      have hπ_ortho : ∀ x : E, ⟪(π x : E), v0⟫ = 0 := fun x => (hV_mem_iff _).mp (π x).2
      have hπ_pyth : ∀ x : E,
          ‖x‖ ^ 2 = ‖π x‖ ^ 2 + (⟪x, v0⟫ / ‖v0‖ ^ 2) ^ 2 * ‖v0‖ ^ 2 := by
        intro x; set t : ℝ := ⟪x, v0⟫ / ‖v0‖ ^ 2
        have hx : x = (π x : E) + t • v0 := by simp [hπ_coe, t]
        conv_lhs => rw [hx]
        rw [norm_add_sq_real, inner_smul_right, hπ_ortho x, mul_zero, mul_zero, add_zero,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; rfl
      have hπ_inner : ∀ (w : V) (x : E), ⟪(w : E), x⟫ = ⟪w, π x⟫ := by
        intro w x
        have hwv : ⟪(w : E), v0⟫ = 0 := (hV_mem_iff _).mp w.2
        change ⟪(w : E), x⟫ = ⟪(w : E), (π x : E)⟫
        rw [hπ_coe, inner_sub_right, inner_smul_right, hwv, mul_zero, sub_zero]
      have hlift_short : ∀ u ∈ Λ,
          ∃ k : ℤ,
            π (u - k • v0) = π u ∧
            ‖u - k • v0‖ ^ 2 ≤ ‖π u‖ ^ 2 + (1 / 4 : ℝ) * ‖v0‖ ^ 2 := by
        intro u _hu; set t : ℝ := ⟪u, v0⟫ / ‖v0‖ ^ 2; let k : ℤ := round t
        refine ⟨k, ?_, ?_⟩
        · have hk : π (u - k • v0) = π u - (k : ℝ) • π v0 := by
            rw [map_sub, ← Int.cast_smul_eq_zsmul ℝ k v0, map_smul]
          rw [hk, hπ_v0, smul_zero, sub_zero]
        · have hinner_sub : ⟪u - k • v0, v0⟫ / ‖v0‖ ^ 2 = t - (k : ℝ) := by
            rw [inner_sub_left, ← Int.cast_smul_eq_zsmul ℝ k v0, inner_smul_left]
            simp only [conj_trivial, real_inner_self_eq_norm_sq, t]
            field_simp [hv0_sq_ne]
          have hpyth := hπ_pyth (u - k • v0)
          have hπeq : π (u - k • v0) = π u := by
            rw [map_sub, ← Int.cast_smul_eq_zsmul ℝ k v0, map_smul, hπ_v0, smul_zero, sub_zero]
          rw [hπeq, hinner_sub] at hpyth
          have hsq : (t - (k : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp (abs_sub_round t)]
          nlinarith [sq_nonneg ‖v0‖]
      have hker_π : ∀ u ∈ Λ, π u = 0 → ∃ k : ℤ, u = k • v0 := by
        intro u hu hπ0
        obtain ⟨k, _, hle⟩ := hlift_short u hu
        rw [hπ0, norm_zero] at hle
        have hlt : ‖u - k • v0‖ < ‖v0‖ := by
          have hsq_lt : ‖u - k • v0‖ ^ 2 < ‖v0‖ ^ 2 := by nlinarith [sq_pos_of_pos hv0_pos]
          nlinarith [norm_nonneg (u - k • v0)]
        have hmem_sub : u - k • v0 ∈ Λ := Submodule.sub_mem Λ hu (Submodule.smul_mem Λ k hv0_mem)
        have hzero : u - k • v0 = 0 := by
          by_contra hne; exact not_le_of_gt hlt (hv0_min _ hmem_sub hne)
        exact ⟨k, sub_eq_zero.mp hzero⟩
      have hlift_bound : ∀ u ∈ Λ, π u ≠ 0 →
          ∃ u' ∈ Λ, π u' = π u ∧ ‖u'‖ ≤ 2 * ‖π u‖ := by
        intro u hu hπne
        obtain ⟨k, hπeq, hle⟩ := hlift_short u hu
        let u' : E := u - k • v0
        have hu'_mem : u' ∈ Λ := Submodule.sub_mem Λ hu (Submodule.smul_mem Λ k hv0_mem)
        have hu'_ne : u' ≠ 0 := by
          intro h0; apply hπne; rw [← hπeq]; simp [u', h0]
        have hmin_sq : ‖v0‖ ^ 2 ≤ ‖u'‖ ^ 2 := by
          have h1 := hv0_min u' hu'_mem hu'_ne
          nlinarith [norm_nonneg v0, norm_nonneg u']
        have hπ_lb : (3 / 4 : ℝ) * ‖v0‖ ^ 2 ≤ ‖π u‖ ^ 2 := by linarith
        have hu'_sq : ‖u'‖ ^ 2 ≤ (2 * ‖π u‖) ^ 2 := by nlinarith
        exact ⟨u', hu'_mem, hπeq, by nlinarith [norm_nonneg u', norm_nonneg (π u)]⟩
      have ha_Z : LinearIndependent ℤ a := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hgR : ∑ i : Fin (n + 1), (g i : ℝ) • a i = 0 := by
          simpa only [Int.cast_smul_eq_zsmul] using hg
        have h0 := Fintype.linearIndependent_iff.mp ha (fun i => (g i : ℝ)) hgR
        intro i; exact_mod_cast h0 i
      let bΛ : Module.Basis (Fin (n + 1)) ℤ Λ := Module.Basis.span ha_Z
      have hbΛ_coe : ∀ j : Fin (n + 1), ((bΛ j : Λ) : E) = a j := fun j =>
        Module.Basis.coe_span_apply ha_Z j
      have : Module.Finite ℤ Λ := Module.Finite.of_basis bΛ
      let πZ : Λ →ₗ[ℤ] V := (π.restrictScalars ℤ).comp Λ.subtype
      let Λbar : Submodule ℤ V := LinearMap.range πZ
      have : Module.Finite ℤ Λbar := by change Module.Finite ℤ (LinearMap.range πZ); infer_instance
      have : Module.IsTorsionFree ℤ Λbar := by
        refine Module.IsTorsionFree.of_smul_eq_zero ?_
        intro z w hzw
        by_cases hz : z = 0
        · left; exact hz
        · right; ext
          have hzw' : (z : ℝ) • ((w : V) : E) = 0 := by
            have h1 : ((z • w : Λbar) : V) = 0 := congrArg Subtype.val hzw
            have h2 : (((z • w : Λbar) : V) : E) = 0 := congrArg Subtype.val h1
            simpa [Int.cast_smul_eq_zsmul] using h2
          have h0 : ((w : V) : E) = 0 := (smul_eq_zero.mp hzw').resolve_left (Int.cast_ne_zero.mpr hz)
          exact congrArg Subtype.val (Subtype.ext h0)
      have : Module.Free ℤ Λbar := Module.free_of_finite_type_torsion_free'
      let ι := Module.Free.ChooseBasisIndex ℤ Λbar
      have : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ Λbar
      let m : ℕ := Fintype.card ι
      let bbar0 : Module.Basis (Fin m) ℤ Λbar :=
        (Module.Free.chooseBasis ℤ Λbar).reindex (Fintype.equivFin ι)
      have hsurj : ∀ i : Fin m, ∃ u : Λ, πZ.rangeRestrict u = bbar0 i := fun i => by
        rcases (bbar0 i).2 with ⟨u, hu⟩; exact ⟨u, Subtype.ext hu⟩
      let b_lift0 : Fin m → Λ := fun i => (hsurj i).choose
      have hb_lift0 : ∀ i : Fin m, πZ.rangeRestrict (b_lift0 i) = bbar0 i :=
        fun i => (hsurj i).choose_spec
      let v0Λ : Λ := ⟨v0, hv0_mem⟩
      let b_all0 : Fin (m + 1) → Λ := Fin.cons v0Λ b_lift0
      have hb_all0_ind : LinearIndependent ℤ b_all0 := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hmap := congrArg πZ.rangeRestrict hg
        rw [map_zero, Fin.sum_univ_succ, map_add, map_smul, map_sum] at hmap
        have hv0_ker : πZ.rangeRestrict v0Λ = 0 := by ext; exact congrArg Subtype.val hπ_v0
        simp only [b_all0, Fin.cons_zero, Fin.cons_succ, hv0_ker, smul_zero, zero_add,
          map_smul, hb_lift0] at hmap
        have hsucc0 : ∀ i : Fin m, g i.succ = 0 :=
          Fintype.linearIndependent_iff.mp bbar0.linearIndependent (fun i => g i.succ) hmap
        rw [Fin.sum_univ_succ] at hg
        have hrest0 : ∑ i : Fin m, g i.succ • b_all0 i.succ = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hsucc0 i, zero_smul]
        rw [hrest0, add_zero] at hg
        have hg0_E : (g 0 : ℝ) • v0 = 0 := by
          have h1 : ((g 0 • v0Λ : Λ) : E) = 0 := congrArg Subtype.val hg
          simpa [v0Λ, Int.cast_smul_eq_zsmul] using h1
        have hg0 : g 0 = 0 := by exact_mod_cast (smul_eq_zero.mp hg0_E).resolve_right hv0_ne
        intro i; exact Fin.cases hg0 hsucc0 i
      have hb_all0_span : ⊤ ≤ Submodule.span ℤ (Set.range b_all0) := by
        intro u _
        let c : Fin m → ℤ := fun i => bbar0.repr (πZ.rangeRestrict u) i
        have hrepr_u : πZ.rangeRestrict u = ∑ i : Fin m, c i • bbar0 i :=
          (bbar0.sum_repr (πZ.rangeRestrict u)).symm
        let diff : Λ := u - ∑ i : Fin m, c i • b_lift0 i
        have hπ_diff : π (diff : E) = 0 := by
          have h1 : πZ.rangeRestrict diff = 0 := by
            simp only [diff, map_sub, map_sum, map_smul, hb_lift0, ← hrepr_u, sub_self]
          exact congrArg Subtype.val h1
        obtain ⟨k, hk⟩ := hker_π (diff : E) diff.2 hπ_diff
        have hu_eq : u = k • v0Λ + ∑ i : Fin m, c i • b_lift0 i := by
          ext
          have hdiff_coe : (diff : E) = (u : E) - ∑ i : Fin m, c i • ((b_lift0 i : Λ) : E) := by
            simp [diff]
          rw [hk] at hdiff_coe
          simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, v0Λ]
          exact (eq_sub_iff_add_eq.mp hdiff_coe).symm
        rw [hu_eq]
        refine Submodule.add_mem _
          (Submodule.smul_mem _ k (Submodule.subset_span (Set.mem_range_self 0))) ?_
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ (c i) (Submodule.subset_span (Set.mem_range_self i.succ))
      let b_all_basis0 : Module.Basis (Fin (m + 1)) ℤ Λ :=
        Module.Basis.mk hb_all0_ind hb_all0_span
      have hm_eq : m = n := by
        have h1 : Module.finrank ℤ Λ = n + 1 := by rw [Module.finrank_eq_card_basis bΛ, Fintype.card_fin]
        have h2 : Module.finrank ℤ Λ = m + 1 := by
          rw [Module.finrank_eq_card_basis b_all_basis0, Fintype.card_fin]
        omega
      let bbar : Module.Basis (Fin n) ℤ Λbar := bbar0.reindex (finCongr hm_eq)
      let b_all_basis : Module.Basis (Fin (n + 1)) ℤ Λ :=
        b_all_basis0.reindex (finCongr (congrArg Nat.succ hm_eq))
      let b : Fin (n + 1) → E := fun j => ((b_all_basis j : Λ) : E)
      have hb0 : b 0 = v0 := by
        dsimp only [b, b_all_basis]; rw [Module.Basis.reindex_apply]
        have h0 : (finCongr (congrArg Nat.succ hm_eq)).symm 0 = 0 := by ext; rfl
        rw [h0]; simp [b_all_basis0, b_all0, v0Λ]
      let a' : Fin n → V := fun i => (bbar i : V)
      have hπ_b_succ : ∀ i : Fin n, π (b i.succ) = a' i := by
        intro i; set j : Fin m := (finCongr hm_eq).symm i
        have hidx : (finCongr (congrArg Nat.succ hm_eq)).symm i.succ = j.succ := by ext; rfl
        have hb_eq : b i.succ = ((b_lift0 j : Λ) : E) := by
          dsimp only [b, b_all_basis]; rw [Module.Basis.reindex_apply, hidx]; simp [b_all_basis0, b_all0]
        have ha'_eq : a' i = (bbar0 j : V) := by dsimp only [a', bbar]; rw [Module.Basis.reindex_apply]
        rw [hb_eq, ha'_eq]; exact congrArg Subtype.val (hb_lift0 j)
      have ha'_span : Submodule.span ℤ (Set.range a') = Λbar := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (bbar i).2
        · intro y hy
          have hcoe : ∑ i : Fin n, bbar.repr ⟨y, hy⟩ i • a' i = y := by
            have h1 : ((∑ i : Fin n, bbar.repr ⟨y, hy⟩ i • bbar i : Λbar) : V) = y :=
              congrArg Subtype.val (bbar.sum_repr ⟨y, hy⟩)
            rw [Submodule.coe_sum] at h1; exact h1
          rw [← hcoe]
          exact Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
      let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := bΛ.toMatrix b_all_basis
      let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := b_all_basis.toMatrix bΛ
      have hPdet_abs : |((P.det : ℤ) : ℝ)| = 1 := by
        have hmul : P.det * Q.det = 1 := by
          rw [← Matrix.det_mul, show P * Q = 1 by simp [P, Q], Matrix.det_one]
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
      have htoMat_eq : e.toBasis.toMatrix b =
          e.toBasis.toMatrix a * (Int.castRingHom ℝ).mapMatrix P := by
        ext i j; rw [Matrix.mul_apply, Module.Basis.toMatrix_apply]
        have hbj : b j = ∑ k : Fin (n + 1), (P k j : ℝ) • a k := by
          have hcoe := congrArg Subtype.val (bΛ.sum_repr (b_all_basis j)).symm
          simp only [Submodule.coe_sum, SetLike.val_smul, hbΛ_coe] at hcoe
          simpa [b, P, Module.Basis.toMatrix_apply, Int.cast_smul_eq_zsmul] using hcoe
        change e.toBasis.equivFun (b j) i = _
        rw [hbj, map_sum, Finset.sum_apply]
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
          Matrix.map_apply, Int.coe_castRingHom, Module.Basis.toMatrix_apply,
          Module.Basis.equivFun_apply, mul_comm]
      have hdet_ba : |e.toBasis.det b| = |e.toBasis.det a| := by
        rw [Module.Basis.det_apply, htoMat_eq, Matrix.det_mul,
          ← RingHom.map_det (Int.castRingHom ℝ), abs_mul, ← Module.Basis.det_apply]
        simp only [Int.coe_castRingHom, hPdet_abs, mul_one]
      have hb_ind_R : LinearIndependent ℝ b := by
        refine linearIndependent_of_det_ne_zero_kz e.toBasis b ?_
        intro h0
        have h1 : |e.toBasis.det a| = 0 := by rw [← hdet_ba, h0, abs_zero]
        have ha_det_ne : e.toBasis.det a ≠ 0 := by
          let ba : Module.Basis (Fin (n + 1)) ℝ E :=
            basisOfLinearIndependentOfCardEqFinrank ha (by simp [hn])
          have hba_eq : ⇑ba = a := by ext j; simp [ba]
          have hdet1 : (e.toBasis.toMatrix a).det * (ba.toMatrix e.toBasis).det = 1 := by
            rw [← Matrix.det_mul, ← hba_eq, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
          rw [Module.Basis.det_apply]; intro hdet0; rw [hdet0, zero_mul] at hdet1; exact zero_ne_one hdet1
        exact ha_det_ne (abs_eq_zero.mp h1)
      have ha'_ind_R : LinearIndependent ℝ a' := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hsum_ker : π (∑ i : Fin n, g i • b i.succ) = 0 := by
          rw [map_sum]; simp only [map_smul, hπ_b_succ, hg]
        set c0 : ℝ := ⟪∑ i : Fin n, g i • b i.succ, v0⟫ / ‖v0‖ ^ 2
        have hlin : (-c0) • b 0 + ∑ i : Fin n, g i • b i.succ = 0 := by
          have h1 : (π (∑ i : Fin n, g i • b i.succ) : E) = 0 := congrArg Subtype.val hsum_ker
          rw [hπ_coe] at h1; rw [hb0, neg_smul, neg_add_eq_sub]; exact h1
        let gAll : Fin (n + 1) → ℝ := Fin.cons (-c0) g
        have h0 := Fintype.linearIndependent_iff.mp hb_ind_R gAll (by rw [Fin.sum_univ_succ]; simpa [gAll] using hlin)
        intro i; simpa [gAll] using h0 i.succ
      let eV : OrthonormalBasis (Fin n) ℝ V :=
        (stdOrthonormalBasis ℝ V).reindex (finCongr hV_dim)
      let e'_fun : Fin (n + 1) → E := Fin.cons ((‖v0‖⁻¹) • v0) (fun i => (eV i : E))
      have he'_ortho : Orthonormal ℝ e'_fun := by
        rw [orthonormal_iff_ite]; intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [e'_fun, Fin.cons_zero, inner_smul_left, inner_smul_right, conj_trivial,
            real_inner_self_eq_norm_sq, ite_true]; field_simp [hv0_pos.ne']
        · simp only [e'_fun, Fin.cons_zero, Fin.cons_succ, inner_smul_left, conj_trivial]
          rw [real_inner_comm, (hV_mem_iff _).mp (eV j').2, mul_zero]
          exact (ite_eq_right_iff.mpr fun h => absurd h.symm (Fin.succ_ne_zero j')).symm
        · simp only [e'_fun, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ite_false, inner_smul_right]
          rw [(hV_mem_iff _).mp (eV i').2, mul_zero]
        · simp only [e'_fun, Fin.cons_succ, Fin.succ_inj]
          exact orthonormal_iff_ite.mp eV.orthonormal i' j'
      let be' : Module.Basis (Fin (n + 1)) ℝ E :=
        basisOfLinearIndependentOfCardEqFinrank he'_ortho.linearIndependent (by simp [hn])
      have hbe'_eq : ⇑be' = e'_fun := by ext j; simp [be']
      let e' : OrthonormalBasis (Fin (n + 1)) ℝ E := be'.toOrthonormalBasis (by rwa [hbe'_eq])
      have he'_apply : ∀ j : Fin (n + 1), e' j = e'_fun j := fun j => by simp [e', be']
      have hdet_ee' : |e.toBasis.det b| = |e'.toBasis.det b| := by
        have h1 : e.toBasis.det b = e.toBasis.det e' * e'.toBasis.det b := by
          rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply,
            ← Matrix.det_mul, ← e'.coe_toBasis, Module.Basis.toMatrix_mul_toMatrix]
        rw [h1, abs_mul]
        have hnorm1 : |e.toBasis.det e'| = 1 := by
          simpa only [Real.norm_eq_abs] using OrthonormalBasis.det_to_matrix_orthonormalBasis e e'
        rw [hnorm1, one_mul]
      have hdet_decomp : |e'.toBasis.det b| = ‖v0‖ * |eV.toBasis.det a'| := by
        rw [Module.Basis.det_apply, Matrix.det_succ_column_zero]
        set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := e'.toBasis.toMatrix b
        have hM_entry : ∀ i j : Fin (n + 1), M i j = ⟪e' i, b j⟫ := fun i j => by
          simp only [M, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
            OrthonormalBasis.repr_apply_apply]
        have hM00 : M 0 0 = ‖v0‖ := by
          rw [hM_entry, he'_apply, hb0]
          simp only [e'_fun, Fin.cons_zero, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
          field_simp [hv0_pos.ne']
        have hM_col0 : ∀ i : Fin n, M i.succ 0 = 0 := fun i => by
          rw [hM_entry, he'_apply, hb0]; simp only [e'_fun, Fin.cons_succ]
          exact (hV_mem_iff _).mp (eV i).2
        have hM_sub : M.submatrix (0 : Fin (n + 1)).succAbove Fin.succ = eV.toBasis.toMatrix a' := by
          ext i j
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hM_entry, he'_apply,
            e'_fun, Fin.cons_succ, Module.Basis.toMatrix_apply,
            OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
          rw [hπ_inner (eV i) (b j.succ), hπ_b_succ j]
        rw [Fin.sum_univ_succ]
        have htail : ∑ i : Fin n,
            (-1 : ℝ) ^ (i.succ : ℕ) * M i.succ 0 * (M.submatrix i.succ.succAbove Fin.succ).det = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [hM_col0 i]
        rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, hM00, hM_sub,
          ← Module.Basis.det_apply, abs_mul, abs_of_pos hv0_pos]
      have hdet_all : |e.toBasis.det a| = ‖v0‖ * |eV.toBasis.det a'| := by
        rw [← hdet_ba, hdet_ee', hdet_decomp]
      obtain ⟨w, hw_ind, hw_span_eq, hw_prod⟩ := hermite_kz_reduction_basis n hV_dim eV a' ha'_ind_R
      have hw_lift : ∀ i : Fin n, ∃ u' ∈ Λ, π u' = w i ∧ ‖u'‖ ≤ 2 * ‖w i‖ := by
        intro i
        have hwi_bar : w i ∈ Λbar := by
          rw [← ha'_span, ← hw_span_eq]; exact Submodule.subset_span (Set.mem_range_self i)
        rcases hwi_bar with ⟨⟨u, hu⟩, hπu⟩
        have hπu_eq : π u = w i := hπu
        obtain ⟨u', hu'_mem, hπu', hnorm⟩ := hlift_bound u hu (hπu_eq.symm ▸ hw_ind.ne_zero i)
        exact ⟨u', hu'_mem, hπu'.trans hπu_eq, by rwa [hπu_eq] at hnorm⟩
      let v_lift : Fin n → E := fun i => (hw_lift i).choose
      have hv_lift_mem : ∀ i, v_lift i ∈ Λ := fun i => (hw_lift i).choose_spec.1
      have hv_lift_π : ∀ i, π (v_lift i) = w i := fun i => (hw_lift i).choose_spec.2.1
      have hv_lift_norm : ∀ i, ‖v_lift i‖ ≤ 2 * ‖w i‖ := fun i => (hw_lift i).choose_spec.2.2
      let v : Fin (n + 1) → E := Fin.cons v0 v_lift
      have hv_ind : LinearIndependent ℝ v := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hπg := congrArg π hg
        rw [map_zero, Fin.sum_univ_succ, map_add, map_smul, map_sum] at hπg
        simp only [v, Fin.cons_zero, Fin.cons_succ, hπ_v0, smul_zero, zero_add,
          map_smul, hv_lift_π] at hπg
        have hsucc0 : ∀ i : Fin n, g i.succ = 0 :=
          Fintype.linearIndependent_iff.mp hw_ind (fun i => g i.succ) hπg
        rw [Fin.sum_univ_succ] at hg
        have hrest0 : ∑ i : Fin n, g i.succ • v i.succ = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hsucc0 i, zero_smul]
        rw [hrest0, add_zero] at hg
        have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hv0_ne
        intro i; exact Fin.cases hg0 hsucc0 i
      have hv_mem : ∀ i, v i ∈ Λ := fun i => Fin.cases hv0_mem hv_lift_mem i
      have hv_span_eq : Submodule.span ℤ (Set.range v) = Λ := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hv_mem i
        · intro u hu
          have hπu_mem : π u ∈ Submodule.span ℤ (Set.range w) := by
            rw [hw_span_eq, ha'_span]; exact ⟨⟨u, hu⟩, rfl⟩
          obtain ⟨c, hc⟩ := (mem_span_int_range_iff_kz w (π u)).mp hπu_mem
          let diff : E := u - ∑ i : Fin n, c i • v_lift i
          have hdiff_mem : diff ∈ Λ :=
            Submodule.sub_mem Λ hu (Submodule.sum_mem Λ fun i _ => Submodule.smul_mem Λ (c i) (hv_lift_mem i))
          have hπ_diff : π diff = 0 := by
            dsimp only [diff]
            rw [map_sub, map_sum]
            have hsm : ∑ i : Fin n, π (c i • v_lift i) = ∑ i : Fin n, c i • w i :=
              Finset.sum_congr rfl fun i _ => by
                rw [← Int.cast_smul_eq_zsmul ℝ (c i) (v_lift i), map_smul, hv_lift_π i,
                  Int.cast_smul_eq_zsmul]
            rw [hsm, hc, sub_self]
          obtain ⟨k, hk⟩ := hker_π diff hdiff_mem hπ_diff
          have hu_eq : u = k • v 0 + ∑ i : Fin n, c i • v i.succ := by
            have h1 : u - ∑ i : Fin n, c i • v_lift i = k • v0 := hk
            exact eq_add_of_sub_eq h1
          rw [hu_eq]
          refine Submodule.add_mem _
            (Submodule.smul_mem _ k (Submodule.subset_span (Set.mem_range_self 0))) ?_
          exact Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ (c i) (Submodule.subset_span (Set.mem_range_self i.succ))
      refine ⟨v, hv_ind, hv_span_eq, ?_⟩
      calc ∏ i : Fin (n + 1), ‖v i‖
          = ‖v0‖ * ∏ i : Fin n, ‖v_lift i‖ := by simp [v, Fin.prod_univ_succ]
        _ ≤ ‖v0‖ * ∏ i : Fin n, (2 * ‖w i‖) := by
            apply mul_le_mul_of_nonneg_left _ hv0_pos.le
            gcongr with i _; exact hv_lift_norm i
        _ = (2 : ℝ) ^ n * (‖v0‖ * ∏ i : Fin n, ‖w i‖) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ (2 : ℝ) ^ n * (‖v0‖ * ((2 : ℝ) ^ (n * (n - 1) / 2) * |eV.toBasis.det a'|)) := by gcongr
        _ = (2 : ℝ) ^ (n + n * (n - 1) / 2) * (‖v0‖ * |eV.toBasis.det a'|) := by rw [pow_add]; ring
        _ = (2 : ℝ) ^ ((n + 1) * n / 2) * |e.toBasis.det a| := by rw [nat_tri_succ_kz, hdet_all]

lemma abs_det_le_factorial_mul_prod_norm {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : OrthonormalBasis (Fin n) ℝ E) (u : Fin n → E) :
    |e.toBasis.det u| ≤ (n.factorial : ℝ) * ∏ j : Fin n, ‖u j‖ := by
  rw [Module.Basis.det_apply, Matrix.det_apply]
  simp only [Units.smul_def, zsmul_eq_mul]
  calc |∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ j : Fin n, e.toBasis.toMatrix u (σ j) j|
      ≤ ∑ σ : Equiv.Perm (Fin n),
          |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin n, e.toBasis.toMatrix u (σ j) j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ j : Fin n, ‖u j‖ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_mul, Finset.abs_prod]
        have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul]
        gcongr with j _
        simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply]
        calc |⟪e (σ j), u j⟫| ≤ ‖e (σ j)‖ * ‖u j‖ := abs_real_inner_le_norm _ _
          _ = ‖u j‖ := by rw [e.orthonormal.1 (σ j), one_mul]
    _ = (n.factorial : ℝ) * ∏ j : Fin n, ‖u j‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Cramer-Hadamard coordinate bound for a Hermite-KZ reduced basis:
for every integer combination `w = ∑ j, c j • v j` and every `i`,
`|c i| * ‖v i‖ ≤ n! * 2^(n*(n-1)/2) * ‖w‖`. -/
theorem kz_basis_coord_bound {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = n)
    (e : OrthonormalBasis (Fin n) ℝ E) (v : Fin n → E) (hv_ind : LinearIndependent ℝ v)
    (hv_prod : (∏ i : Fin n, ‖v i‖) ≤ (2 : ℝ) ^ (n * (n - 1) / 2) * |e.toBasis.det v|)
    (c : Fin n → ℤ) :
    ∀ i : Fin n, |(c i : ℝ)| * ‖v i‖ ≤
      (n.factorial : ℝ) * (2 : ℝ) ^ (n * (n - 1) / 2) * ‖∑ j : Fin n, c j • v j‖ := by
  intro i
  set w : E := ∑ j : Fin n, c j • v j
  have hwR : w = ∑ j : Fin n, (c j : ℝ) • v j := by
    dsimp only [w]; simp only [Int.cast_smul_eq_zsmul]
  have : Nonempty (Fin n) := ⟨i⟩
  have hdet_ne : e.toBasis.det v ≠ 0 := by
    let bv : Module.Basis (Fin n) ℝ E := basisOfLinearIndependentOfCardEqFinrank hv_ind (by simp [hn])
    have hbv : ⇑bv = v := by ext j; simp [bv]
    have hdet1 : (e.toBasis.toMatrix v).det * (bv.toMatrix e.toBasis).det = 1 := by
      rw [← Matrix.det_mul, ← hbv, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
    rw [Module.Basis.det_apply]; intro h0; rw [h0, zero_mul] at hdet1; exact zero_ne_one hdet1
  have hdet_pos : 0 < |e.toBasis.det v| := abs_pos.mpr hdet_ne
  have hcramer : e.toBasis.det (Function.update v i w) = (c i : ℝ) * e.toBasis.det v := by
    rw [hwR, AlternatingMap.map_update_sum]
    rw [Finset.sum_eq_single i]
    · rw [AlternatingMap.map_update_smul, Function.update_eq_self, smul_eq_mul]
    · intro j _ hji
      rw [AlternatingMap.map_update_smul]
      have hz : e.toBasis.det (Function.update v i (v j)) = 0 :=
        e.toBasis.det.map_eq_zero_of_eq _ (i := i) (j := j)
          (by rw [Function.update_self, Function.update_of_ne hji]) hji.symm
      rw [hz, smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hprod_upd : ‖v i‖ * ∏ j : Fin n, ‖Function.update v i w j‖ = ‖w‖ * ∏ j : Fin n, ‖v j‖ := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ‖Function.update v i w j‖) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => ‖v j‖) (Finset.mem_univ i),
      Function.update_self]
    have her : ∏ j ∈ Finset.univ.erase i, ‖Function.update v i w j‖ =
        ∏ j ∈ Finset.univ.erase i, ‖v j‖ :=
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [her]; ring
  have h1 : |(c i : ℝ)| * |e.toBasis.det v| ≤ (n.factorial : ℝ) * ∏ j : Fin n, ‖Function.update v i w j‖ := by
    rw [← abs_mul, ← hcramer]
    exact abs_det_le_factorial_mul_prod_norm e (Function.update v i w)
  have h2 : (|(c i : ℝ)| * ‖v i‖) * |e.toBasis.det v| ≤
      ((n.factorial : ℝ) * (2 : ℝ) ^ (n * (n - 1) / 2) * ‖w‖) * |e.toBasis.det v| := by
    calc (|(c i : ℝ)| * ‖v i‖) * |e.toBasis.det v|
        = ‖v i‖ * (|(c i : ℝ)| * |e.toBasis.det v|) := by ring
      _ ≤ ‖v i‖ * ((n.factorial : ℝ) * ∏ j : Fin n, ‖Function.update v i w j‖) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (n.factorial : ℝ) * (‖v i‖ * ∏ j : Fin n, ‖Function.update v i w j‖) := by ring
      _ = (n.factorial : ℝ) * (‖w‖ * ∏ j : Fin n, ‖v j‖) := by rw [hprod_upd]
      _ ≤ (n.factorial : ℝ) * (‖w‖ * ((2 : ℝ) ^ (n * (n - 1) / 2) * |e.toBasis.det v|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_prod (norm_nonneg _)) (Nat.cast_nonneg _)
      _ = ((n.factorial : ℝ) * (2 : ℝ) ^ (n * (n - 1) / 2) * ‖w‖) * |e.toBasis.det v| := by ring
  exact le_of_mul_le_mul_right h2 hdet_pos

end

end MrtTt2018
