import Conjectures.Erdos.P838.GeoSlope

noncomputable section
open Finset
open scoped Classical
namespace Erdos838

def altitude (cap : Bool) (m : ℝ) : Pt →ₗ[ℝ] ℝ :=
  (if cap then -(PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1) else PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1) -
    m • PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0

theorem altitude_apply (cap : Bool) (m : ℝ) (p : Pt) :
    altitude cap m p = height cap p - m * x p := by
  cases cap <;> rfl

theorem altitude_sub {cap : Bool} {m : ℝ} {a b : Pt} (hab : x a ≠ x b) :
    altitude cap m b - altitude cap m a = (time cap a b - m) * (x b - x a) := by
  rw [altitude_apply cap m a, altitude_apply cap m b, sub_mul, time_mul hab]
  ring

theorem altitude_lt_iff {cap : Bool} {m : ℝ} {a b : Pt} (hab : x a < x b) :
    altitude cap m a < altitude cap m b ↔ m < time cap a b := by
  rw [← sub_pos, altitude_sub hab.ne, mul_pos_iff_of_pos_right (sub_pos.mpr hab), sub_pos]

theorem altitude_lt_iff_rev {cap : Bool} {m : ℝ} {a b : Pt} (hab : x a < x b) :
    altitude cap m b < altitude cap m a ↔ time cap a b < m := by
  rw [← sub_neg, altitude_sub hab.ne, ← zero_mul (x b - x a),
    mul_lt_mul_iff_of_pos_right (sub_pos.mpr hab), sub_neg]

theorem altitude_le_iff {cap : Bool} {m : ℝ} {a b : Pt} (hab : x a < x b) :
    altitude cap m a ≤ altitude cap m b ↔ m ≤ time cap a b :=
  by simpa only [not_lt] using not_congr (altitude_lt_iff_rev (cap := cap) (m := m) hab)

theorem altitude_le_iff_rev {cap : Bool} {m : ℝ} {a b : Pt} (hab : x a < x b) :
    altitude cap m b ≤ altitude cap m a ↔ time cap a b ≤ m :=
  by simpa only [not_lt] using not_congr (altitude_lt_iff (cap := cap) (m := m) hab)

def StrictSupport (cap : Bool) (S : Finset Pt) (a : Pt) : Prop :=
  ∃ m : ℝ, ∀ b ∈ S, b ≠ a → altitude cap m a < altitude cap m b

def boundary (cap : Bool) (S : Finset Pt) : Finset Pt :=
  S.filter (StrictSupport cap S)

@[simp] theorem mem_boundary {cap : Bool} {S : Finset Pt} {a : Pt} :
    a ∈ boundary cap S ↔ a ∈ S ∧ StrictSupport cap S a := mem_filter

theorem strictSupport_of_slopes {cap : Bool} {S : Finset Pt} {a : Pt}
    (hinj : Set.InjOn x (S : Set Pt)) (ha : a ∈ S)
    (h : ∀ b ∈ S, ∀ c ∈ S, x b < x a → x a < x c → time cap b a < time cap a c) :
    StrictSupport cap S a := by
  let L := (S.filter (fun b => x b < x a)).image (fun b => time cap b a)
  let R := (S.filter (fun c => x a < x c)).image (time cap a)
  obtain ⟨m, hmL, hmR⟩ := Order.exists_between_finsets L R (by
    intro l hl r hr
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hl
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hr
    exact h b (mem_filter.mp hb).1 c (mem_filter.mp hc).1 (mem_filter.mp hb).2 (mem_filter.mp hc).2)
  refine ⟨m, fun b hb hba => ?_⟩
  rcases lt_or_gt_of_ne (hinj.ne hb ha hba) with hleft | hright
  · exact (altitude_lt_iff_rev hleft).mpr (hmL _ (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hleft⟩, rfl⟩))
  · exact (altitude_lt_iff hright).mpr (hmR _ (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hright⟩, rfl⟩))

theorem Chain.strictSupport {cap : Bool} {S : Finset Pt} (hS : Chain cap S)
    (hinj : Set.InjOn x (S : Set Pt)) {a : Pt} (ha : a ∈ S) : StrictSupport cap S a :=
  strictSupport_of_slopes hinj ha (fun b hb c hc hab hbc => hS b hb a ha c hc hab hbc)

theorem StrictSupport.not_mem_convexHull {cap : Bool} {S : Finset Pt} {a : Pt}
    (h : StrictSupport cap S a) : a ∉ convexHull ℝ ((S : Set Pt) \ {a}) := by
  obtain ⟨m, hm⟩ := h
  intro ha
  have hh : Convex ℝ {b : Pt | altitude cap m a < altitude cap m b} :=
    convex_halfSpace_gt (altitude cap m).isLinear _
  have hsub : ((S : Set Pt) \ {a}) ⊆ {b : Pt | altitude cap m a < altitude cap m b} :=
    fun b hb => hm b hb.1 hb.2
  exact (lt_irrefl (altitude cap m a)) (convexHull_min hsub hh ha)

theorem Chain.convexPos {cap : Bool} {S : Finset Pt} (hS : Chain cap S)
    (hinj : Set.InjOn x (S : Set Pt)) : ConvexPos S :=
  fun _ ha => (hS.strictSupport hinj ha).not_mem_convexHull

theorem boundary_chain (cap : Bool) (S : Finset Pt) : Chain cap (boundary cap S) := by
  intro a ha b hb c hc hab hbc
  obtain ⟨m, hm⟩ := (mem_boundary.mp hb).2
  have hab' : a ≠ b := fun h => hab.ne (congrArg x h)
  have hcb' : c ≠ b := fun h => hbc.ne (congrArg x h.symm)
  exact ((altitude_lt_iff_rev hab).mp (hm a (mem_boundary.mp ha).1 hab')).trans
    ((altitude_lt_iff hbc).mp (hm c (mem_boundary.mp hc).1 hcb'))

def Endpoints (S : Finset Pt) (l r : Pt) : Prop :=
  l ∈ S ∧ r ∈ S ∧ ∀ a ∈ S, x l ≤ x a ∧ x a ≤ x r

theorem exists_endpoints {S : Finset Pt} (hS : S.Nonempty) : ∃ l r, Endpoints S l r := by
  obtain ⟨l, hl, hlmin⟩ := S.exists_min_image x hS
  obtain ⟨r, hr, hrmax⟩ := S.exists_max_image x hS
  exact ⟨l, r, hl, hr, fun a ha => ⟨hlmin a ha, hrmax a ha⟩⟩

theorem strictSupport_left {cap : Bool} {S : Finset Pt} {a : Pt}
    (hinj : Set.InjOn x (S : Set Pt)) (ha : a ∈ S) (hl : ∀ b ∈ S, x a ≤ x b) :
    StrictSupport cap S a :=
  strictSupport_of_slopes hinj ha (fun b hb _ _ hba _ => ((hl b hb).not_gt hba).elim)

theorem strictSupport_right {cap : Bool} {S : Finset Pt} {a : Pt}
    (hinj : Set.InjOn x (S : Set Pt)) (ha : a ∈ S) (hr : ∀ b ∈ S, x b ≤ x a) :
    StrictSupport cap S a :=
  strictSupport_of_slopes hinj ha (fun _ _ c hc _ hac => ((hr c hc).not_gt hac).elim)

theorem Endpoints.boundary {S : Finset Pt} {l r : Pt} (h : Endpoints S l r)
    (hinj : Set.InjOn x (S : Set Pt)) (cap : Bool) : Endpoints (boundary cap S) l r :=
  ⟨mem_boundary.mpr ⟨h.1, strictSupport_left hinj h.1 (fun a ha => (h.2.2 a ha).1)⟩,
   mem_boundary.mpr ⟨h.2.1, strictSupport_right hinj h.2.1 (fun a ha => (h.2.2 a ha).2)⟩,
   fun a ha => h.2.2 a (mem_boundary.mp ha).1⟩

theorem strictSupport_of_linear {S : Finset Pt} {a : Pt} (ha : a ∈ S)
    (hinj : Set.InjOn x (S : Set Pt)) (f : Pt →ₗ[ℝ] ℝ)
    (h : ∀ b ∈ S, b ≠ a → f a < f b) :
    StrictSupport true S a ∨ StrictSupport false S a := by
  let A := f (point 1 0)
  let B := f (point 0 1)
  have hcoord (v : Pt) : f v = A * x v + B * y v := by
    have hv : v = x v • point 1 0 + y v • point 0 1 := by
      apply point_ext
      · simp [PiLp.add_apply, PiLp.smul_apply]
      · simp [PiLp.add_apply, PiLp.smul_apply]
    calc
      f v = f (x v • point 1 0 + y v • point 0 1) := congrArg f hv
      _ = A * x v + B * y v := by simp [A, B, mul_comm]
  rcases lt_trichotomy B 0 with hneg | hzero | hpos
  · left
    refine ⟨A / B, fun b hb hba => ?_⟩
    have hl := h b hb hba
    rw [hcoord, hcoord] at hl
    apply (mul_lt_mul_iff_of_pos_left (neg_pos.mpr hneg)).mp
    have he (v : Pt) : -B * altitude true (A / B) v = A * x v + B * y v := by
      rw [altitude_apply]
      change -B * (-y v - (A / B) * x v) = _
      linear_combination x v * div_mul_cancel₀ A hneg.ne
    rwa [he, he]
  · left
    by_cases hA : 0 < A
    · refine strictSupport_left hinj ha (fun b hb => ?_)
      by_contra! hlt
      have hl := h b hb (fun he => hlt.ne (congrArg x he))
      rw [hcoord, hcoord, hzero, zero_mul, add_zero, zero_mul, add_zero] at hl
      exact hlt.not_gt ((mul_lt_mul_iff_of_pos_left hA).mp hl)
    · refine strictSupport_right hinj ha (fun b hb => ?_)
      by_contra! hlt
      have hl := h b hb (fun he => hlt.ne (congrArg x he.symm))
      rw [hcoord, hcoord, hzero, zero_mul, add_zero, zero_mul, add_zero] at hl
      have hn := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hA) (sub_nonneg.mpr hlt.le)
      nlinarith only [hn, hl]
  · right
    refine ⟨-A / B, fun b hb hba => ?_⟩
    have hl := h b hb hba
    rw [hcoord, hcoord] at hl
    apply (mul_lt_mul_iff_of_pos_left hpos).mp
    have he (v : Pt) : B * altitude false (-A / B) v = A * x v + B * y v := by
      rw [altitude_apply]
      change B * (y v - (-A / B) * x v) = _
      linear_combination -x v * div_mul_cancel₀ (-A) hpos.ne'
    rwa [he, he]

theorem ConvexPos.strictSupport {S : Finset Pt} (hS : ConvexPos S)
    (hinj : Set.InjOn x (S : Set Pt)) {a : Pt} (ha : a ∈ S) :
    StrictSupport true S a ∨ StrictSupport false S a := by
  let T := (S : Set Pt) \ {a}
  have hT : T.Finite := S.finite_toSet.subset Set.sdiff_subset
  obtain ⟨f, u, hau, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ T)
    (hT.isCompact_convexHull ℝ).isClosed (hS a ha)
  exact strictSupport_of_linear ha hinj f.toLinearMap
    (fun b hb hba => hau.trans (hf b (subset_convexHull ℝ T ⟨hb, hba⟩)))

theorem ConvexPos.boundary_union {S : Finset Pt} (hS : ConvexPos S)
    (hinj : Set.InjOn x (S : Set Pt)) : boundary true S ∪ boundary false S = S := by
  ext a
  simp only [mem_union, mem_boundary]
  exact ⟨fun h => h.elim And.left And.left,
    fun ha => (hS.strictSupport hinj ha).elim (fun h => Or.inl ⟨ha, h⟩) (fun h => Or.inr ⟨ha, h⟩)⟩

end Erdos838
