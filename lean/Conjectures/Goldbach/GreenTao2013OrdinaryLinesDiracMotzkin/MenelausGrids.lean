import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.ProjPlane
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Additive.ConvexSumProduct

namespace Conjectures.Goldbach.GreenTao2013

open Classical

/-- Canonical nonzero lift of a point/line in RP2. -/
noncomputable def repV (p : RP2) : Vec3 := (Quotient.out p).1

lemma repV_ne_zero (p : RP2) : repV p ≠ (0, 0, 0) := (Quotient.out p).2

lemma mkRP2_repV (p : RP2) : mkRP2 (repV p) (repV_ne_zero p) = p := Quotient.out_eq p

lemma incident_iff_dot3_repV (p l : RP2) : incident p l ↔ dot3 (repV p) (repV l) = 0 := by
  conv_lhs => rw [← mkRP2_repV p, ← mkRP2_repV l]
  exact incident_mkRP2 (repV_ne_zero p) (repV_ne_zero l)

lemma eq_of_repV_smul {p q : RP2} {c : ℝ} (hc : c ≠ 0) (h : repV p = smul3 c (repV q)) : p = q := by
  rw [← mkRP2_repV p, ← mkRP2_repV q]
  exact (mkRP2_eq_iff (repV_ne_zero q) (repV_ne_zero p)).mpr ⟨c, hc, h⟩ |>.symm

/-- Vector addition on Vec3. -/
def vadd (u v : Vec3) : Vec3 := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

/-- If q1 ≠ q2 lie on l, every vector w orthogonal to repV l is a unique linear combination
    of repV q1 and repV q2. -/
lemma exists_unique_lincomb_on_line {l q1 q2 : RP2} (hne : q1 ≠ q2)
    (h1 : incident q1 l) (h2 : incident q2 l) (w : Vec3) (hw : dot3 w (repV l) = 0) :
    ∃! ab : ℝ × ℝ, w = vadd (smul3 ab.1 (repV q1)) (smul3 ab.2 (repV q2)) := by
  have hcr_ne : cross3 (repV q1) (repV q2) ≠ (0, 0, 0) := by
    intro h0
    apply hne
    rw [← mkRP2_repV q1, ← mkRP2_repV q2, mkRP2_eq_iff]
    exact (cross3_eq_zero_iff (repV_ne_zero q1) (repV_ne_zero q2)).mp h0
  have hl_eq : join q1 q2 = l := (join_unique hne h1 h2).symm
  have hcr_eq : mkRP2 (cross3 (repV q1) (repV q2)) hcr_ne = l := by
    rw [← hl_eq]
    conv_rhs => rw [← mkRP2_repV q1, ← mkRP2_repV q2]
    exact (join_mkRP2 (repV_ne_zero q1) (repV_ne_zero q2) hcr_ne).symm
  rw [← mkRP2_repV l, mkRP2_eq_iff] at hcr_eq
  obtain ⟨lam, hlam_ne, hlam_eq⟩ := hcr_eq
  have hdet0 : det3 (repV q1) (repV q2) w = 0 := by
    have h1 : det3 (repV q1) (repV q2) w = dot3 w (cross3 (repV q1) (repV q2)) := by
      simp only [det3, dot3, cross3]; ring
    rw [h1]
    have h2 : lam * dot3 w (cross3 (repV q1) (repV q2)) = 0 := by
      rw [← dot3_smul_right, ← hlam_eq, hw]
    exact (mul_eq_zero.mp h2).resolve_left hlam_ne
  let u := repV q1; let v := repV q2; let n := cross3 u v
  have hn_sq : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 ≠ 0 := by
    intro h0; apply hcr_ne
    have h1 : n.1 = 0 := by nlinarith only [h0]
    have h2 : n.2.1 = 0 := by nlinarith only [h0]
    have h3 : n.2.2 = 0 := by nlinarith only [h0]
    exact Prod.ext h1 (Prod.ext h2 h3)
  let denom := dot3 n n
  have hdenom : denom ≠ 0 := by
    dsimp only [denom, dot3]; intro h0; apply hn_sq; linarith only [h0]
  let a := dot3 (cross3 w v) n / denom
  let b := dot3 (cross3 u w) n / denom
  refine ⟨(a, b), ?_, ?_⟩
  · have hcheck : smul3 denom w = vadd (smul3 (dot3 (cross3 w v) n) u) (smul3 (dot3 (cross3 u w) n) v) := by
      have hid1 : denom * w.1 - (dot3 (cross3 w v) n * u.1 + dot3 (cross3 u w) n * v.1) =
          det3 u v w * n.1 := by
        dsimp only [denom, n, dot3, cross3, det3]; ring
      have hid2 : denom * w.2.1 - (dot3 (cross3 w v) n * u.2.1 + dot3 (cross3 u w) n * v.2.1) =
          det3 u v w * n.2.1 := by
        dsimp only [denom, n, dot3, cross3, det3]; ring
      have hid3 : denom * w.2.2 - (dot3 (cross3 w v) n * u.2.2 + dot3 (cross3 u w) n * v.2.2) =
          det3 u v w * n.2.2 := by
        dsimp only [denom, n, dot3, cross3, det3]; ring
      rw [hdet0, zero_mul] at hid1 hid2 hid3
      simp only [smul3, vadd, Prod.mk.injEq]
      exact ⟨by linarith only [hid1], by linarith only [hid2], by linarith only [hid3]⟩
    simp only [smul3, vadd, Prod.mk.injEq] at hcheck
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply (mul_left_inj' hdenom).mp; dsimp only [a, b, smul3, vadd]
      rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hdenom, mul_right_comm, div_mul_cancel₀ _ hdenom]
      linarith only [hcheck.1]
    · apply (mul_left_inj' hdenom).mp; dsimp only [a, b, smul3, vadd]
      rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hdenom, mul_right_comm, div_mul_cancel₀ _ hdenom]
      linarith only [hcheck.2.1]
    · apply (mul_left_inj' hdenom).mp; dsimp only [a, b, smul3, vadd]
      rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hdenom, mul_right_comm, div_mul_cancel₀ _ hdenom]
      linarith only [hcheck.2.2]
  · rintro ⟨a', b'⟩ hab
    have ha' : dot3 (cross3 w v) n = a' * denom := by
      rw [hab]; dsimp only [denom, n, u, v, dot3, cross3, vadd, smul3]; ring
    have hb' : dot3 (cross3 u w) n = b' * denom := by
      rw [hab]; dsimp only [denom, n, u, v, dot3, cross3, vadd, smul3]; ring
    exact Prod.ext (by dsimp only [a]; rw [ha', mul_div_cancel_right₀ _ hdenom])
      (by dsimp only [b]; rw [hb', mul_div_cancel_right₀ _ hdenom])

/-- Projective ratio coordinate of a point p on the line through q1, q2 (q1 ≠ q2):
    if repV p = a • repV q1 + b • repV q2, then projRatio q1 q2 p = b / a. -/
noncomputable def projRatio (q1 q2 p : RP2) : ℝ :=
  let u := repV q1; let v := repV q2; let w := repV p; let n := cross3 u v
  dot3 (cross3 u w) n / dot3 (cross3 w v) n

lemma projRatio_spec {l q1 q2 p : RP2} (hne : q1 ≠ q2)
    (h1 : incident q1 l) (h2 : incident q2 l) (hp : incident p l)
    (hp1 : p ≠ q1) (hp2 : p ≠ q2) :
    projRatio q1 q2 p ≠ 0 ∧
    ∃ c : ℝ, c ≠ 0 ∧ repV p = smul3 c (vadd (repV q1) (smul3 (projRatio q1 q2 p) (repV q2))) := by
  have hw : dot3 (repV p) (repV l) = 0 := (incident_iff_dot3_repV p l).mp hp
  obtain ⟨⟨a, b⟩, hab, _⟩ := exists_unique_lincomb_on_line hne h1 h2 (repV p) hw
  have hcr_ne : cross3 (repV q1) (repV q2) ≠ (0, 0, 0) := by
    intro h0; apply hne
    rw [← mkRP2_repV q1, ← mkRP2_repV q2, mkRP2_eq_iff]
    exact (cross3_eq_zero_iff (repV_ne_zero q1) (repV_ne_zero q2)).mp h0
  let n := cross3 (repV q1) (repV q2)
  have hdenom : dot3 n n ≠ 0 := by
    intro h0; apply hcr_ne
    have h1 : n.1 = 0 := by dsimp only [dot3] at h0; nlinarith only [h0]
    have h2 : n.2.1 = 0 := by dsimp only [dot3] at h0; nlinarith only [h0]
    have h3 : n.2.2 = 0 := by dsimp only [dot3] at h0; nlinarith only [h0]
    exact Prod.ext h1 (Prod.ext h2 h3)
  have ha_ne : a ≠ 0 := by
    intro ha0; apply hp2
    have hb0 : b ≠ 0 := by
      intro hb0; apply repV_ne_zero p
      rw [hab, ha0, hb0]; simp [smul3, vadd]
    exact eq_of_repV_smul hb0 (by rw [hab, ha0]; simp [smul3, vadd])
  have hb_ne : b ≠ 0 := by
    intro hb0; apply hp1
    exact eq_of_repV_smul ha_ne (by rw [hab, hb0]; simp [smul3, vadd])
  have hnum : dot3 (cross3 (repV q1) (repV p)) n = b * dot3 n n := by
    rw [hab]; dsimp only [n, dot3, cross3, vadd, smul3]; ring
  have hden : dot3 (cross3 (repV p) (repV q2)) n = a * dot3 n n := by
    rw [hab]; dsimp only [n, dot3, cross3, vadd, smul3]; ring
  have hratio : projRatio q1 q2 p = b / a := by
    dsimp only [projRatio]
    rw [hnum, hden, mul_div_mul_right b a hdenom]
  rw [hratio]
  refine ⟨div_ne_zero hb_ne ha_ne, a, ha_ne, ?_⟩
  rw [hab]
  simp only [smul3, vadd, Prod.mk.injEq]
  have hba : a * (b / a) = b := mul_div_cancel₀ b ha_ne
  refine ⟨by rw [mul_add, ← mul_assoc, hba],
          by rw [mul_add, ← mul_assoc, hba],
          by rw [mul_add, ← mul_assoc, hba]⟩

lemma projRatio_eq_of_lincomb {q1 q2 p : RP2} (hne : q1 ≠ q2) {a b : ℝ}
    (hp : repV p = vadd (smul3 a (repV q1)) (smul3 b (repV q2))) :
    projRatio q1 q2 p = b / a := by
  have hcr_ne : cross3 (repV q1) (repV q2) ≠ (0, 0, 0) := by
    intro h0; apply hne
    rw [← mkRP2_repV q1, ← mkRP2_repV q2, mkRP2_eq_iff]
    exact (cross3_eq_zero_iff (repV_ne_zero q1) (repV_ne_zero q2)).mp h0
  let n := cross3 (repV q1) (repV q2)
  have hdenom : dot3 n n ≠ 0 := by
    intro h0; apply hcr_ne
    have h1 : n.1 = 0 := by dsimp only [dot3] at h0; nlinarith only [h0]
    have h2 : n.2.1 = 0 := by dsimp only [dot3] at h0; nlinarith only [h0]
    have h3 : n.2.2 = 0 := by dsimp only [dot3] at h0; nlinarith only [h0]
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hnum : dot3 (cross3 (repV q1) (repV p)) n = b * dot3 n n := by
    rw [hp]; dsimp only [n, dot3, cross3, vadd, smul3]; ring
  have hden : dot3 (cross3 (repV p) (repV q2)) n = a * dot3 n n := by
    rw [hp]; dsimp only [n, dot3, cross3, vadd, smul3]; ring
  dsimp only [projRatio]
  rw [hnum, hden, mul_div_mul_right b a hdenom]

lemma projRatio_inj {l q1 q2 p1 p2 : RP2} (hne : q1 ≠ q2)
    (h1 : incident q1 l) (h2 : incident q2 l)
    (hp1 : incident p1 l) (hp2 : incident p2 l)
    (hp1_ne1 : p1 ≠ q1) (hp1_ne2 : p1 ≠ q2)
    (hp2_ne1 : p2 ≠ q1) (hp2_ne2 : p2 ≠ q2)
    (heq : projRatio q1 q2 p1 = projRatio q1 q2 p2) : p1 = p2 := by
  obtain ⟨_, c1, hc1, hrep1⟩ := projRatio_spec hne h1 h2 hp1 hp1_ne1 hp1_ne2
  obtain ⟨_, c2, hc2, hrep2⟩ := projRatio_spec hne h1 h2 hp2 hp2_ne1 hp2_ne2
  apply eq_of_repV_smul (div_ne_zero hc1 hc2)
  rw [hrep1, hrep2, heq]
  simp only [smul3, Prod.mk.injEq]
  have hc12 : c1 / c2 * c2 = c1 := div_mul_cancel₀ c1 hc2
  refine ⟨by rw [← mul_assoc, hc12], by rw [← mul_assoc, hc12], by rw [← mul_assoc, hc12]⟩

/-- Projective Menelaus Theorem (Green-Tao Lemma 6.10):
    For 3 non-concurrent lines li, lj, lk with pairwise intersections
    A = meet li lj, B = meet lj lk, C = meet lk li,
    if xi ∈ li \ {A, C}, xj ∈ lj \ {A, B}, xk ∈ lk \ {B, C} are collinear,
    then projRatio B C xk = - (projRatio A C xi) / (projRatio A B xj). -/
theorem menelaus_projRatio {li lj lk : RP2}
    (hij : li ≠ lj) (hjk : lj ≠ lk) (hki : lk ≠ li)
    (hnc : ¬ incident (meet li lj) lk)
    {xi xj xk : RP2}
    (hxi : incident xi li) (hxj : incident xj lj) (hxk : incident xk lk)
    (hxiA : xi ≠ meet li lj) (hxiC : xi ≠ meet lk li)
    (hxjA : xj ≠ meet li lj) (hxjB : xj ≠ meet lj lk)
    (hxkB : xk ≠ meet lj lk) (hxkC : xk ≠ meet lk li)
    (hcoll : incident xk (join xi xj)) :
    projRatio (meet lj lk) (meet lk li) xk =
      -(projRatio (meet li lj) (meet lk li) xi) / (projRatio (meet li lj) (meet lj lk) xj) := by
  set A := meet li lj
  set B := meet lj lk
  set C := meet lk li
  have hAB : A ≠ B := fun h => hnc (by rw [h]; exact incident_meet_right hjk)
  have hAC : A ≠ C := fun h => hnc (by rw [h]; exact incident_meet_left hki)
  have hBC : B ≠ C := by
    intro h
    have hB_li : incident B li := by rw [h]; exact incident_meet_right hki
    have hBA : B = A := meet_unique hij hB_li (incident_meet_left hjk)
    exact hAB hBA.symm
  obtain ⟨_, ci, hci, hrepi⟩ := projRatio_spec hAC (incident_meet_left hij) (incident_meet_right hki) hxi hxiA hxiC
  obtain ⟨hjb_ne, cj, hcj, hrepj⟩ := projRatio_spec hAB (incident_meet_right hij) (incident_meet_left hjk) hxj hxjA hxjB
  obtain ⟨_, ck, hck, hrepk⟩ := projRatio_spec hBC (incident_meet_right hjk) (incident_meet_left hki) hxk hxkB hxkC
  have hdetABC : det3 (repV A) (repV B) (repV C) ≠ 0 := by
    intro h0
    apply hnc
    have hlk_eq : lk = join B C := join_unique hBC (incident_meet_right hjk) (incident_meet_left hki)
    rw [hlk_eq]
    have hcr_ne : cross3 (repV B) (repV C) ≠ (0, 0, 0) := by
      intro hc0; apply hBC
      rw [← mkRP2_repV B, ← mkRP2_repV C, mkRP2_eq_iff]
      exact (cross3_eq_zero_iff (repV_ne_zero B) (repV_ne_zero C)).mp hc0
    conv_lhs => rw [← mkRP2_repV A]
    conv_rhs => rw [← mkRP2_repV B, ← mkRP2_repV C, join_mkRP2 (repV_ne_zero B) (repV_ne_zero C) hcr_ne]
    rw [incident_mkRP2]
    have hswap : dot3 (repV A) (cross3 (repV B) (repV C)) = det3 (repV A) (repV B) (repV C) := by
      simp only [det3, dot3, cross3]; ring
    rw [hswap]; exact h0
  have hxij_ne : xi ≠ xj := by
    intro heq; subst heq
    exact hxiA (meet_unique hij hxi hxj)
  have hdet_ijk : det3 (repV xi) (repV xj) (repV xk) = 0 := by
    have hcr_ne : cross3 (repV xi) (repV xj) ≠ (0, 0, 0) := by
      intro hc0; apply hxij_ne
      rw [← mkRP2_repV xi, ← mkRP2_repV xj, mkRP2_eq_iff]
      exact (cross3_eq_zero_iff (repV_ne_zero xi) (repV_ne_zero xj)).mp hc0
    have hinc := hcoll
    conv_lhs at hinc => rw [← mkRP2_repV xk]
    conv_rhs at hinc => rw [← mkRP2_repV xi, ← mkRP2_repV xj, join_mkRP2 (repV_ne_zero xi) (repV_ne_zero xj) hcr_ne]
    rw [incident_mkRP2] at hinc
    have hswap : det3 (repV xi) (repV xj) (repV xk) = dot3 (repV xk) (cross3 (repV xi) (repV xj)) := by
      simp only [det3, dot3, cross3]; ring
    rw [hswap]; exact hinc
  let a := projRatio A C xi; let b := projRatio A B xj; let c := projRatio B C xk
  have hexp : det3 (repV xi) (repV xj) (repV xk) =
      ci * cj * ck * (a + b * c) * det3 (repV A) (repV B) (repV C) := by
    rw [hrepi, hrepj, hrepk]
    dsimp only [det3, dot3, cross3, smul3, vadd, a, b, c]
    ring
  rw [hdet_ijk] at hexp
  have hfac0 : a + b * c = 0 := by
    have hprod0 : ci * cj * ck * (a + b * c) = 0 := by
      rcases mul_eq_zero.mp hexp.symm with h1 | h2
      · exact h1
      · exact absurd h2 hdetABC
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · exfalso; exact mul_ne_zero (mul_ne_zero hci hcj) hck h1
    · exact h2
  have hb_ne : b ≠ 0 := hjb_ne
  apply (mul_left_inj' hb_ne).mp
  rw [div_mul_cancel₀ _ hb_ne]
  linarith only [hfac0]

/-! ### Ratio Grids and Lemma 6.9 (Inequivalent Grids Intersect Small) -/

/-- A ratio grid on a line l relative to distinct points q1, q2 ∈ l:
    constant sign of projRatio q1 q2 on X, and log-difference set has size <= n^(11/10). -/
def IsRatioGrid (n : ℕ) (l q1 q2 : RP2) (X : Finset RP2) : Prop :=
  q1 ≠ q2 ∧ incident q1 l ∧ incident q2 l ∧
  (∀ x ∈ X, incident x l ∧ x ≠ q1 ∧ x ≠ q2) ∧
  (∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∀ x ∈ X, 0 < sgn * projRatio q1 q2 x) ∧
  ((Finset.image₂ (· - ·)
      (X.image (fun x => Real.log |projRatio q1 q2 x|))
      (X.image (fun x => Real.log |projRatio q1 q2 x|))).card : ℕ) ^ 10 ≤ n ^ 11

/-- Strict convexity or concavity of f(x) = log | (d * exp(x) + b) / (c * exp(x) + a) |
    on any convex set where numerator, denominator, and (a*b - c*d*exp(2*x)) do not vanish. -/
private lemma mobius_log_strictConvex_or_concave {a b c d : ℝ}
    {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hu : ∀ x ∈ I, d * Real.exp x + b ≠ 0)
    (hv : ∀ x ∈ I, c * Real.exp x + a ≠ 0)
    (hsign : (∀ x ∈ I, 0 < (a * d - b * c) * (a * b - c * d * Real.exp (2 * x))) ∨
             (∀ x ∈ I, (a * d - b * c) * (a * b - c * d * Real.exp (2 * x)) < 0)) :
    let f := fun x : ℝ => Real.log |(d * Real.exp x + b) / (c * Real.exp x + a)|
    StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f := by
  intro f
  let f1 := fun x : ℝ => d * Real.exp x / (d * Real.exp x + b) - c * Real.exp x / (c * Real.exp x + a)
  have hf_deriv : ∀ x ∈ I, HasDerivAt f (f1 x) x := by
    intro x hx
    have hu0 := hu x hx
    have hv0 := hv x hx
    have hdiv_ne : (d * Real.exp x + b) / (c * Real.exp x + a) ≠ 0 := div_ne_zero hu0 hv0
    have h1 : HasDerivAt (fun t => d * Real.exp t + b) (d * Real.exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul d).add_const b
    have h2 : HasDerivAt (fun t => c * Real.exp t + a) (c * Real.exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul c).add_const a
    have hq := h1.div h2 hv0
    have hlog := HasDerivAt.log hq hdiv_ne
    have hfeq : f = fun t => Real.log ((d * Real.exp t + b) / (c * Real.exp t + a)) := by
      ext t; exact Real.log_abs _
    rw [hfeq]
    convert hlog using 1
    have hdenom : Real.exp x * c + a ≠ 0 := by rwa [mul_comm]
    dsimp only [f1, Pi.div_apply]
    field_simp [hu0, hv0, hdenom]
  let f2 := fun x : ℝ =>
    (a * d - b * c) * (a * b - c * d * Real.exp (2 * x)) * Real.exp x /
      ((d * Real.exp x + b) ^ 2 * (c * Real.exp x + a) ^ 2)
  have hf1_deriv : ∀ x ∈ I, HasDerivAt f1 (f2 x) x := by
    intro x hx
    have hu0 := hu x hx
    have hv0 := hv x hx
    have h1n : HasDerivAt (fun t => d * Real.exp t) (d * Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).const_mul d
    have h1d : HasDerivAt (fun t => d * Real.exp t + b) (d * Real.exp x) x := by
      simpa using h1n.add_const b
    have h2n : HasDerivAt (fun t => c * Real.exp t) (c * Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).const_mul c
    have h2d : HasDerivAt (fun t => c * Real.exp t + a) (c * Real.exp x) x := by
      simpa using h2n.add_const a
    have hsub := (h1n.div h1d hu0).sub (h2n.div h2d hv0)
    convert hsub using 1
    dsimp only [f2]
    have hexp2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
      rw [two_mul, Real.exp_add]
    rw [hexp2]
    field_simp [hu0, hv0]
    ring
  have hf_cont : ContinuousOn f I := fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
  rcases hsign with hpos | hneg
  · left
    have hf1_mono : StrictMonoOn f1 I := by
      refine strictMonoOn_of_deriv_pos hI_conv (fun x hx => (hf1_deriv x hx).continuousAt.continuousWithinAt) ?_
      intro x hx
      have hxI : x ∈ I := interior_subset hx
      rw [(hf1_deriv x hxI).deriv]
      dsimp only [f2]
      apply div_pos
      · exact mul_pos (hpos x hxI) (Real.exp_pos x)
      · exact mul_pos (sq_pos_of_ne_zero (hu x hxI)) (sq_pos_of_ne_zero (hv x hxI))
    have hderiv_mono : StrictMonoOn (deriv f) (interior I) := by
      intro x hx y hy hxy
      rw [(hf_deriv x (interior_subset hx)).deriv, (hf_deriv y (interior_subset hy)).deriv]
      exact hf1_mono (interior_subset hx) (interior_subset hy) hxy
    exact hderiv_mono.strictConvexOn_of_deriv hI_conv hf_cont
  · right
    have hf1_anti : StrictAntiOn f1 I := by
      refine strictAntiOn_of_deriv_neg hI_conv (fun x hx => (hf1_deriv x hx).continuousAt.continuousWithinAt) ?_
      intro x hx
      have hxI : x ∈ I := interior_subset hx
      rw [(hf1_deriv x hxI).deriv]
      dsimp only [f2]
      apply div_neg_of_neg_of_pos
      · exact mul_neg_of_neg_of_pos (hneg x hxI) (Real.exp_pos x)
      · exact mul_pos (sq_pos_of_ne_zero (hu x hxI)) (sq_pos_of_ne_zero (hv x hxI))
    have hderiv_anti : StrictAntiOn (deriv f) (interior I) := by
      intro x hx y hy hxy
      rw [(hf_deriv x (interior_subset hx)).deriv, (hf_deriv y (interior_subset hy)).deriv]
      exact hf1_anti (interior_subset hx) (interior_subset hy) hxy
    exact hderiv_anti.strictConcaveOn_of_deriv hI_conv hf_cont

/-- Pigeonhole on ℝ: removing 3 points from a Finset Y ⊆ ℝ leaves 4 open intervals,
    so one convex set avoiding all 3 points contains >= (|Y| - 3) / 4 points. -/
lemma exists_interval_avoiding_three (Y : Finset ℝ) (r1 r2 r3 : ℝ) :
    ∃ I : Set ℝ, Convex ℝ I ∧ r1 ∉ I ∧ r2 ∉ I ∧ r3 ∉ I ∧
      Y.card ≤ 4 * (Y.filter (fun x => x ∈ I)).card + 3 := by
  suffices h : ∀ a b c : ℝ, a ≤ b → b ≤ c →
      ∃ I : Set ℝ, Convex ℝ I ∧ a ∉ I ∧ b ∉ I ∧ c ∉ I ∧
        Y.card ≤ 4 * (Y.filter (fun x => x ∈ I)).card + 3 by
    rcases le_total r1 r2 with h12 | h21
    · rcases le_total r2 r3 with h23 | h32
      · exact h r1 r2 r3 h12 h23
      · rcases le_total r1 r3 with h13 | h31
        · obtain ⟨I, hIc, h1, h3, h2, hcard⟩ := h r1 r3 r2 h13 h32; exact ⟨I, hIc, h1, h2, h3, hcard⟩
        · obtain ⟨I, hIc, h3, h1, h2, hcard⟩ := h r3 r1 r2 h31 h12; exact ⟨I, hIc, h1, h2, h3, hcard⟩
    · rcases le_total r1 r3 with h13 | h31
      · obtain ⟨I, hIc, h2, h1, h3, hcard⟩ := h r2 r1 r3 h21 h13; exact ⟨I, hIc, h1, h2, h3, hcard⟩
      · rcases le_total r2 r3 with h23 | h32
        · obtain ⟨I, hIc, h2, h3, h1, hcard⟩ := h r2 r3 r1 h23 h31; exact ⟨I, hIc, h1, h2, h3, hcard⟩
        · obtain ⟨I, hIc, h3, h2, h1, hcard⟩ := h r3 r2 r1 h32 h21; exact ⟨I, hIc, h1, h2, h3, hcard⟩
  intro a b c hab hbc
  let I1 : Set ℝ := Set.Iio a
  let I2 : Set ℝ := Set.Ioo a b
  let I3 : Set ℝ := Set.Ioo b c
  let I4 : Set ℝ := Set.Ioi c
  have hcov : Y ⊆ ({a, b, c} : Finset ℝ) ∪ Y.filter (· ∈ I1) ∪ Y.filter (· ∈ I2) ∪
      Y.filter (· ∈ I3) ∪ Y.filter (· ∈ I4) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      I1, I2, I3, I4, Set.mem_Iio, Set.mem_Ioo, Set.mem_Ioi]
    rcases lt_trichotomy x a with h1 | h1 | h1
    · left; left; left; right; exact ⟨hx, h1⟩
    · left; left; left; left; left; exact h1
    · rcases lt_trichotomy x b with h2 | h2 | h2
      · left; left; right; exact ⟨hx, h1, h2⟩
      · left; left; left; left; right; left; exact h2
      · rcases lt_trichotomy x c with h3 | h3 | h3
        · left; right; exact ⟨hx, h2, h3⟩
        · left; left; left; left; right; right; exact h3
        · right; exact ⟨hx, h3⟩
  have hcard : Y.card ≤ 3 + (Y.filter (· ∈ I1)).card + (Y.filter (· ∈ I2)).card +
      (Y.filter (· ∈ I3)).card + (Y.filter (· ∈ I4)).card := by
    calc Y.card
        ≤ (({a, b, c} : Finset ℝ) ∪ Y.filter (· ∈ I1) ∪ Y.filter (· ∈ I2) ∪
            Y.filter (· ∈ I3) ∪ Y.filter (· ∈ I4)).card := Finset.card_le_card hcov
      _ ≤ ({a, b, c} : Finset ℝ).card + (Y.filter (· ∈ I1)).card + (Y.filter (· ∈ I2)).card +
            (Y.filter (· ∈ I3)).card + (Y.filter (· ∈ I4)).card := by
          have h1 := Finset.card_union_le (({a, b, c} : Finset ℝ) ∪ Y.filter (· ∈ I1) ∪ Y.filter (· ∈ I2) ∪ Y.filter (· ∈ I3)) (Y.filter (· ∈ I4))
          have h2 := Finset.card_union_le (({a, b, c} : Finset ℝ) ∪ Y.filter (· ∈ I1) ∪ Y.filter (· ∈ I2)) (Y.filter (· ∈ I3))
          have h3 := Finset.card_union_le (({a, b, c} : Finset ℝ) ∪ Y.filter (· ∈ I1)) (Y.filter (· ∈ I2))
          have h4 := Finset.card_union_le ({a, b, c} : Finset ℝ) (Y.filter (· ∈ I1))
          omega
      _ ≤ 3 + (Y.filter (· ∈ I1)).card + (Y.filter (· ∈ I2)).card +
            (Y.filter (· ∈ I3)).card + (Y.filter (· ∈ I4)).card := by
          have h3 : ({a, b, c} : Finset ℝ).card ≤ 3 := by
            calc ({a, b, c} : Finset ℝ).card ≤ ({b, c} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({c} : Finset ℝ).card + 1 + 1 := by linarith [Finset.card_insert_le b ({c} : Finset ℝ)]
              _ = 3 := by simp
          omega
  by_cases h1 : Y.card ≤ 4 * (Y.filter (· ∈ I1)).card + 3
  · refine ⟨I1, convex_Iio a, by simp [I1], by simp [I1]; linarith, by simp [I1]; linarith, ?_⟩
    convert h1
  by_cases h2 : Y.card ≤ 4 * (Y.filter (· ∈ I2)).card + 3
  · refine ⟨I2, convex_Ioo a b, by simp [I2], by simp [I2], by simp [I2]; intro _; linarith, ?_⟩
    convert h2
  by_cases h3 : Y.card ≤ 4 * (Y.filter (· ∈ I3)).card + 3
  · refine ⟨I3, convex_Ioo b c, by simp [I3]; intro _; linarith, by simp [I3], by simp [I3], ?_⟩
    convert h3
  · refine ⟨I4, convex_Ioi c, by simp [I4]; linarith, by simp [I4]; linarith, by simp [I4], ?_⟩
    have h4 : Y.card ≤ 4 * (Y.filter (· ∈ I4)).card + 3 := by omega
    convert h4

lemma convex_avoids_one_side {I : Set ℝ} (hI : Convex ℝ I) {r : ℝ} (hr : r ∉ I) :
    (∀ x ∈ I, x < r) ∨ (∀ x ∈ I, r < x) := by
  by_contra h
  push Not at h
  obtain ⟨⟨x1, hx1, hx1ge⟩, ⟨x2, hx2, hx2le⟩⟩ := h
  have hmem : r ∈ Set.Icc x2 x1 := ⟨hx2le, hx1ge⟩
  exact hr (hI.ordConnected.out hx2 hx1 hmem)

/-- Green-Tao Lemma 6.9 (Inequivalent ratio grids intersect in <= O(n^(66/70)) points):
    If X is a (q1, q2)-grid and X' is a (q1', q2')-grid on the same line l with {q1, q2} ≠ {q1', q2'},
    then (X ∩ X').card ^ 70 ≤ 70 ^ 70 * n ^ 66 (for n ≥ 1). -/
theorem inequivalent_grids_inter_le {n : ℕ} (hn : 1 ≤ n)
    {l q1 q2 q1' q2' : RP2} {X X' : Finset RP2}
    (hX : IsRatioGrid n l q1 q2 X) (hX' : IsRatioGrid n l q1' q2' X')
    (hineq : ¬ ((q1 = q1' ∧ q2 = q2') ∨ (q1 = q2' ∧ q2 = q1'))) :
    (X ∩ X').card ^ 70 ≤ 70 ^ 70 * n ^ 66 := by
  rcases hX with ⟨hq12, hq1l, hq2l, hXmem, ⟨sgn, hsgn, hXsgn⟩, hXdiff⟩
  rcases hX' with ⟨hq12', hq1l', hq2l', hXmem', _, hXdiff'⟩
  obtain ⟨⟨a0, b0⟩, hq1_lin, _⟩ :=
    exists_unique_lincomb_on_line hq12' hq1l' hq2l' (repV q1) ((incident_iff_dot3_repV q1 l).mp hq1l)
  obtain ⟨⟨c0, d0⟩, hq2_lin, _⟩ :=
    exists_unique_lincomb_on_line hq12' hq1l' hq2l' (repV q2) ((incident_iff_dot3_repV q2 l).mp hq2l)
  have hdet0 : a0 * d0 - b0 * c0 ≠ 0 := by
    intro h0
    have hq1_ne : a0 ≠ 0 ∨ b0 ≠ 0 := by
      by_contra h
      push Not at h
      apply repV_ne_zero q1
      rw [hq1_lin, h.1, h.2]; simp [smul3, vadd]
    have hq2_ne : c0 ≠ 0 ∨ d0 ≠ 0 := by
      by_contra h
      push Not at h
      apply repV_ne_zero q2
      rw [hq2_lin, h.1, h.2]; simp [smul3, vadd]
    apply hq12
    rcases hq1_ne with ha0 | hb0
    · have hc0 : c0 ≠ 0 := by
        intro hc; rcases hq2_ne with h1 | hd0
        · exact h1 hc
        · rw [hc, mul_zero, sub_zero] at h0; exact mul_ne_zero ha0 hd0 h0
      apply eq_of_repV_smul (div_ne_zero ha0 hc0)
      rw [hq1_lin, hq2_lin]; simp only [smul3, vadd, Prod.mk.injEq]
      have h1 : a0 / c0 * c0 = a0 := div_mul_cancel₀ a0 hc0
      have h2 : a0 / c0 * d0 = b0 := by
        apply (mul_left_inj' hc0).mp
        rw [mul_right_comm, div_mul_cancel₀ a0 hc0]; linarith only [h0]
      refine ⟨by rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2],
              by rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2],
              by rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]⟩
    · have hd0 : d0 ≠ 0 := by
        intro hd; rcases hq2_ne with hc0 | h2
        · rw [hd, mul_zero, zero_sub] at h0; exact mul_ne_zero hb0 hc0 (by linarith only [h0])
        · exact h2 hd
      apply eq_of_repV_smul (div_ne_zero hb0 hd0)
      rw [hq1_lin, hq2_lin]; simp only [smul3, vadd, Prod.mk.injEq]
      have h2 : b0 / d0 * d0 = b0 := div_mul_cancel₀ b0 hd0
      have h1 : b0 / d0 * c0 = a0 := by
        apply (mul_left_inj' hd0).mp
        rw [mul_right_comm, div_mul_cancel₀ b0 hd0]; linarith only [h0]
      refine ⟨by rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2],
              by rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2],
              by rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]⟩
  have hprod_ne : a0 * b0 ≠ 0 ∨ c0 * d0 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨hab0, hcd0⟩
    rcases mul_eq_zero.mp hab0 with ha0 | hb0
    · have hb0_ne : b0 ≠ 0 := by
        intro hb; apply repV_ne_zero q1; rw [hq1_lin, ha0, hb]; simp [smul3, vadd]
      have hq1_eq : q1 = q2' := eq_of_repV_smul hb0_ne (by rw [hq1_lin, ha0]; simp [smul3, vadd])
      rcases mul_eq_zero.mp hcd0 with hc0 | hd0
      · rw [ha0, hc0] at hdet0; exact hdet0 (by ring)
      · have hc0_ne : c0 ≠ 0 := by
          intro hc; apply repV_ne_zero q2; rw [hq2_lin, hc, hd0]; simp [smul3, vadd]
        have hq2_eq : q2 = q1' := eq_of_repV_smul hc0_ne (by rw [hq2_lin, hd0]; simp [smul3, vadd])
        exact hineq (Or.inr ⟨hq1_eq, hq2_eq⟩)
    · have ha0_ne : a0 ≠ 0 := by
        intro ha; apply repV_ne_zero q1; rw [hq1_lin, ha, hb0]; simp [smul3, vadd]
      have hq1_eq : q1 = q1' := eq_of_repV_smul ha0_ne (by rw [hq1_lin, hb0]; simp [smul3, vadd])
      rcases mul_eq_zero.mp hcd0 with hc0 | hd0
      · have hd0_ne : d0 ≠ 0 := by
          intro hd; apply repV_ne_zero q2; rw [hq2_lin, hc0, hd]; simp [smul3, vadd]
        have hq2_eq : q2 = q2' := eq_of_repV_smul hd0_ne (by rw [hq2_lin, hc0]; simp [smul3, vadd])
        exact hineq (Or.inl ⟨hq1_eq, hq2_eq⟩)
      · rw [hb0, hd0] at hdet0; exact hdet0 (by ring)
  let a := a0; let b := b0; let c := c0 * sgn; let d := d0 * sgn
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hdet : a * d - b * c ≠ 0 := by
    have heq : a * d - b * c = sgn * (a0 * d0 - b0 * c0) := by dsimp only [a, b, c, d]; ring
    rw [heq]; exact mul_ne_zero hsgn_ne hdet0
  have hab_cd : a * b ≠ 0 ∨ c * d ≠ 0 := by
    have hcd_eq : c * d = c0 * d0 := by
      calc c * d = (sgn * sgn) * (c0 * d0) := by dsimp only [c, d]; ring
        _ = c0 * d0 := by rw [hsgn_sq, one_mul]
    rw [hcd_eq]; exact hprod_ne
  let t : RP2 → ℝ := fun x => Real.log |projRatio q1 q2 x|
  let t' : RP2 → ℝ := fun x => Real.log |projRatio q1' q2' x|
  let f : ℝ → ℝ := fun y => Real.log |(d * Real.exp y + b) / (c * Real.exp y + a)|
  let Z := X ∩ X'
  have hf_eq : ∀ x ∈ Z, f (t x) = t' x := by
    intro x hx
    have hxX : x ∈ X := (Finset.mem_inter.mp hx).1
    have hxX' : x ∈ X' := (Finset.mem_inter.mp hx).2
    obtain ⟨hxl, hx1, hx2⟩ := hXmem x hxX
    obtain ⟨_, _, hx2'⟩ := hXmem' x hxX'
    obtain ⟨_, lam, hlam_ne, hrepx⟩ := projRatio_spec hq12 hq1l hq2l hxl hx1 hx2
    have hr_pos : 0 < sgn * projRatio q1 q2 x := hXsgn x hxX
    have hr_eq : projRatio q1 q2 x = sgn * Real.exp (t x) := by
      have habs : |projRatio q1 q2 x| = sgn * projRatio q1 q2 x := by
        rcases hsgn with rfl | rfl
        · rw [one_mul] at hr_pos ⊢; exact abs_of_pos hr_pos
        · rw [abs_of_neg (by linarith only [hr_pos])]; ring
      dsimp only [t]
      rw [Real.exp_log (by rw [habs]; exact hr_pos), habs, ← mul_assoc, hsgn_sq, one_mul]
    have hlin' : repV x = vadd (smul3 (lam * (c * Real.exp (t x) + a)) (repV q1'))
                               (smul3 (lam * (d * Real.exp (t x) + b)) (repV q2')) := by
      rw [hrepx, hq1_lin, hq2_lin, hr_eq]
      dsimp only [a, b, c, d, smul3, vadd]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    have hpr' : projRatio q1' q2' x = (d * Real.exp (t x) + b) / (c * Real.exp (t x) + a) := by
      rw [projRatio_eq_of_lincomb hq12' hlin', mul_div_mul_left _ _ hlam_ne]
    dsimp only [f, t']; rw [hpr']
  have ht_inj : Set.InjOn t (Z : Set RP2) := by
    intro x1 hx1 x2 hx2 heq
    have hx1X : x1 ∈ X := (Finset.mem_inter.mp hx1).1
    have hx2X : x2 ∈ X := (Finset.mem_inter.mp hx2).1
    obtain ⟨hx1l, hx1a, hx1b⟩ := hXmem x1 hx1X
    obtain ⟨hx2l, hx2a, hx2b⟩ := hXmem x2 hx2X
    have h1pos : 0 < sgn * projRatio q1 q2 x1 := hXsgn x1 hx1X
    have h2pos : 0 < sgn * projRatio q1 q2 x2 := hXsgn x2 hx2X
    have h1abs : |projRatio q1 q2 x1| = sgn * projRatio q1 q2 x1 := by
      rcases hsgn with rfl | rfl
      · rw [one_mul] at h1pos ⊢; exact abs_of_pos h1pos
      · rw [abs_of_neg (by linarith only [h1pos])]; ring
    have h2abs : |projRatio q1 q2 x2| = sgn * projRatio q1 q2 x2 := by
      rcases hsgn with rfl | rfl
      · rw [one_mul] at h2pos ⊢; exact abs_of_pos h2pos
      · rw [abs_of_neg (by linarith only [h2pos])]; ring
    have heq_abs : |projRatio q1 q2 x1| = |projRatio q1 q2 x2| := by
      have hexp := congrArg Real.exp heq
      dsimp only [t] at hexp
      rwa [Real.exp_log (by rw [h1abs]; exact h1pos), Real.exp_log (by rw [h2abs]; exact h2pos)] at hexp
    rw [h1abs, h2abs] at heq_abs
    have hpr_eq : projRatio q1 q2 x1 = projRatio q1 q2 x2 := mul_left_cancel₀ hsgn_ne heq_abs
    exact projRatio_inj hq12 hq1l hq2l hx1l hx2l hx1a hx1b hx2a hx2b hpr_eq
  let Y := Z.image t
  have hYcard : Y.card = Z.card := Finset.card_image_of_injOn ht_inj
  let r1 : ℝ := Real.log (-b / d)
  let r2 : ℝ := Real.log (-a / c)
  let r3 : ℝ := Real.log (a * b / (c * d)) / 2
  obtain ⟨I, hI_conv, hr1, hr2, hr3, hYI_card⟩ := exists_interval_avoiding_three Y r1 r2 r3
  have hu : ∀ y ∈ I, d * Real.exp y + b ≠ 0 := by
    intro y hy h0
    have hd_ne : d ≠ 0 := by
      intro hd0; rw [hd0, zero_mul, zero_add] at h0
      rw [hd0, h0] at hdet; exact hdet (by ring)
    have hexp_eq : Real.exp y = -b / d := by
      apply (mul_left_inj' hd_ne).mp
      rw [div_mul_cancel₀ _ hd_ne]; linarith only [h0]
    have hy_eq : y = r1 := by
      dsimp only [r1]; rw [← hexp_eq, Real.log_exp]
    exact hr1 (hy_eq ▸ hy)
  have hv : ∀ y ∈ I, c * Real.exp y + a ≠ 0 := by
    intro y hy h0
    have hc_ne : c ≠ 0 := by
      intro hc0; rw [hc0, zero_mul, zero_add] at h0
      rw [hc0, h0] at hdet; exact hdet (by ring)
    have hexp_eq : Real.exp y = -a / c := by
      apply (mul_left_inj' hc_ne).mp
      rw [div_mul_cancel₀ _ hc_ne]; linarith only [h0]
    have hy_eq : y = r2 := by
      dsimp only [r2]; rw [← hexp_eq, Real.log_exp]
    exact hr2 (hy_eq ▸ hy)
  have hg_sign : (∀ y ∈ I, 0 < a * b - c * d * Real.exp (2 * y)) ∨
                 (∀ y ∈ I, a * b - c * d * Real.exp (2 * y) < 0) := by
    by_cases hcd0 : c * d = 0
    · have hab_ne : a * b ≠ 0 := hab_cd.resolve_right (not_not.mpr hcd0)
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · right; intro y _; rw [hcd0, zero_mul, sub_zero]; exact hlt
      · left; intro y _; rw [hcd0, zero_mul, sub_zero]; exact hgt
    · by_cases hpos_rat : 0 < a * b / (c * d)
      · have hexp_r3 : Real.exp (2 * r3) = a * b / (c * d) := by
          dsimp only [r3]
          rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log hpos_rat]
        have hab_eq : a * b = c * d * Real.exp (2 * r3) := by
          rw [hexp_r3, mul_div_cancel₀ _ hcd0]
        rcases convex_avoids_one_side hI_conv hr3 with hlt_r3 | hgt_r3
        · rcases lt_or_gt_of_ne hcd0 with hcd_neg | hcd_pos
          · right; intro y hy
            have hexp_lt : Real.exp (2 * y) < Real.exp (2 * r3) := Real.exp_lt_exp.mpr (by linarith [hlt_r3 y hy])
            rw [hab_eq]; nlinarith only [hcd_neg, hexp_lt]
          · left; intro y hy
            have hexp_lt : Real.exp (2 * y) < Real.exp (2 * r3) := Real.exp_lt_exp.mpr (by linarith [hlt_r3 y hy])
            rw [hab_eq]; nlinarith only [hcd_pos, hexp_lt]
        · rcases lt_or_gt_of_ne hcd0 with hcd_neg | hcd_pos
          · left; intro y hy
            have hexp_gt : Real.exp (2 * r3) < Real.exp (2 * y) := Real.exp_lt_exp.mpr (by linarith [hgt_r3 y hy])
            rw [hab_eq]; nlinarith only [hcd_neg, hexp_gt]
          · right; intro y hy
            have hexp_gt : Real.exp (2 * r3) < Real.exp (2 * y) := Real.exp_lt_exp.mpr (by linarith [hgt_r3 y hy])
            rw [hab_eq]; nlinarith only [hcd_pos, hexp_gt]
      · push Not at hpos_rat
        rcases lt_or_gt_of_ne hcd0 with hcd_neg | hcd_pos
        · have hab_ge : 0 ≤ a * b := by
            by_contra hlt; push Not at hlt
            have : 0 < a * b / (c * d) := div_pos_of_neg_of_neg hlt hcd_neg
            linarith only [hpos_rat, this]
          left; intro y _
          have he : 0 < Real.exp (2 * y) := Real.exp_pos _
          nlinarith only [hab_ge, hcd_neg, he]
        · have hab_le : a * b ≤ 0 := by
            by_contra hgt; push Not at hgt
            have : 0 < a * b / (c * d) := div_pos hgt hcd_pos
            linarith only [hpos_rat, this]
          right; intro y _
          have he : 0 < Real.exp (2 * y) := Real.exp_pos _
          nlinarith only [hab_le, hcd_pos, he]
  have hsign : (∀ y ∈ I, 0 < (a * d - b * c) * (a * b - c * d * Real.exp (2 * y))) ∨
               (∀ y ∈ I, (a * d - b * c) * (a * b - c * d * Real.exp (2 * y)) < 0) := by
    rcases lt_or_gt_of_ne hdet with hd_neg | hd_pos
    · rcases hg_sign with hg_pos | hg_neg
      · right; intro y hy; exact mul_neg_of_neg_of_pos hd_neg (hg_pos y hy)
      · left; intro y hy; exact mul_pos_of_neg_of_neg hd_neg (hg_neg y hy)
    · rcases hg_sign with hg_pos | hg_neg
      · left; intro y hy; exact mul_pos hd_pos (hg_pos y hy)
      · right; intro y hy; exact mul_neg_of_pos_of_neg hd_pos (hg_neg y hy)
  have hconv_or_conc := mobius_log_strictConvex_or_concave hI_conv hu hv hsign
  set YI := Y.filter (fun y => y ∈ I)
  have hYI_sub : (YI : Set ℝ) ⊆ I := fun y hy => (Finset.mem_filter.mp hy).2
  have hYI_bound : ((1 / 10 : ℝ) ^ 6) * (YI.card : ℝ) ^ 7 ≤
      (max ((Finset.image₂ (· - ·) YI YI).card : ℝ)
           ((Finset.image₂ (· - ·) (YI.image f) (YI.image f)).card : ℝ)) ^ 6 := by
    rcases hconv_or_conc with hconv | hconc
    · exact Additive.convex_diff_sixth_power hconv hYI_sub
    · have hconv_neg : StrictConvexOn ℝ I (-f) := hconc.neg
      have hb := Additive.convex_diff_sixth_power hconv_neg hYI_sub
      have heq_neg : Finset.image₂ (· - ·) (YI.image (-f)) (YI.image (-f)) =
          Finset.image₂ (· - ·) (YI.image f) (YI.image f) := by
        ext w
        simp only [Finset.mem_image₂, Finset.mem_image, Pi.neg_apply]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨f v, ⟨v, hv, rfl⟩, f u, ⟨u, hu, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨-f v, ⟨v, hv, rfl⟩, -f u, ⟨u, hu, rfl⟩, by ring⟩
      rwa [heq_neg] at hb
  have hYI_sub_X : YI ⊆ X.image t := by
    intro y hy
    obtain ⟨x, hxZ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
    exact Finset.mem_image_of_mem t (Finset.mem_inter.mp hxZ).1
  have hfYI_sub_X' : YI.image f ⊆ X'.image t' := by
    intro w hw
    obtain ⟨y, hyI, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨x, hxZ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hyI).1
    rw [hf_eq x hxZ]
    exact Finset.mem_image_of_mem t' (Finset.mem_inter.mp hxZ).2
  have hd1 : (Finset.image₂ (· - ·) YI YI).card ^ 10 ≤ n ^ 11 := by
    have hle : (Finset.image₂ (· - ·) YI YI).card ≤
        (Finset.image₂ (· - ·) (X.image t) (X.image t)).card :=
      Finset.card_le_card (Finset.image₂_subset hYI_sub_X hYI_sub_X)
    exact (Nat.pow_le_pow_left hle 10).trans hXdiff
  have hd2 : (Finset.image₂ (· - ·) (YI.image f) (YI.image f)).card ^ 10 ≤ n ^ 11 := by
    have hle : (Finset.image₂ (· - ·) (YI.image f) (YI.image f)).card ≤
        (Finset.image₂ (· - ·) (X'.image t') (X'.image t')).card :=
      Finset.card_le_card (Finset.image₂_subset hfYI_sub_X' hfYI_sub_X')
    exact (Nat.pow_le_pow_left hle 10).trans hXdiff'
  let M := max (Finset.image₂ (· - ·) YI YI).card (Finset.image₂ (· - ·) (YI.image f) (YI.image f)).card
  have hM10 : M ^ 10 ≤ n ^ 11 := by
    dsimp only [M]; rcases max_cases (Finset.image₂ (· - ·) YI YI).card
      (Finset.image₂ (· - ·) (YI.image f) (YI.image f)).card with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact hd1
    · exact hd2
  have hYI7 : YI.card ^ 7 ≤ 10 ^ 6 * M ^ 6 := by
    have hMcast : (M : ℝ) = max ((Finset.image₂ (· - ·) YI YI).card : ℝ)
        ((Finset.image₂ (· - ·) (YI.image f) (YI.image f)).card : ℝ) := by
      dsimp only [M]; push_cast; rfl
    rw [← hMcast] at hYI_bound
    have hreal : (YI.card : ℝ) ^ 7 ≤ (10 : ℝ) ^ 6 * (M : ℝ) ^ 6 := by
      have h10 : (0 : ℝ) < (10 : ℝ) ^ 6 := by positivity
      have hm := mul_le_mul_of_nonneg_left hYI_bound (le_of_lt h10)
      have hcancel : (10 : ℝ) ^ 6 * (1 / 10 : ℝ) ^ 6 = 1 := by norm_num
      linarith [show (10 : ℝ) ^ 6 * ((1 / 10 : ℝ) ^ 6 * (YI.card : ℝ) ^ 7) = (YI.card : ℝ) ^ 7 by
        rw [← mul_assoc, hcancel, one_mul]]
    exact_mod_cast hreal
  have hYI70 : YI.card ^ 70 ≤ 10 ^ 60 * n ^ 66 := by
    calc YI.card ^ 70 = (YI.card ^ 7) ^ 10 := by rw [← pow_mul]
      _ ≤ (10 ^ 6 * M ^ 6) ^ 10 := Nat.pow_le_pow_left hYI7 10
      _ = 10 ^ 60 * (M ^ 10) ^ 6 := by ring
      _ ≤ 10 ^ 60 * (n ^ 11) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM10 6)
      _ = 10 ^ 60 * n ^ 66 := by ring
  have hYI_card' : Z.card ≤ 4 * YI.card + 3 := by
    rw [← hYcard]; convert hYI_card
  by_cases hYI0 : YI.card = 0
  · have hZ3 : Z.card ≤ 3 := by omega
    calc Z.card ^ 70 ≤ 3 ^ 70 := Nat.pow_le_pow_left hZ3 70
      _ ≤ 70 ^ 70 := Nat.pow_le_pow_left (by omega) 70
      _ = 70 ^ 70 * 1 := (mul_one _).symm
      _ ≤ 70 ^ 70 * n ^ 66 := Nat.mul_le_mul_left _ (Nat.one_le_pow 66 n hn)
  · have hZ7 : Z.card ≤ 7 * YI.card := by omega
    calc Z.card ^ 70 ≤ (7 * YI.card) ^ 70 := Nat.pow_le_pow_left hZ7 70
      _ = 7 ^ 70 * YI.card ^ 70 := mul_pow 7 YI.card 70
      _ ≤ 7 ^ 70 * (10 ^ 60 * n ^ 66) := Nat.mul_le_mul_left _ hYI70
      _ = (7 ^ 70 * 10 ^ 60) * n ^ 66 := by ring
      _ ≤ (7 ^ 70 * 10 ^ 70) * n ^ 66 := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ = 70 ^ 70 * n ^ 66 := by rw [← mul_pow]; norm_num

end Conjectures.Goldbach.GreenTao2013
