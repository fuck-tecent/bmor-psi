import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Bezout

namespace Conjectures.Goldbach.GreenTao2013

-- Flip the sign of a single element h in a sign vector σ : ↥P → Bool
noncomputable def flipSign {P : Finset RP2} (σ : ↥P → Bool) (h : ↥P) : ↥P → Bool :=
  Function.update σ h (!(σ h))

lemma flipSign_self {P : Finset RP2} (σ : ↥P → Bool) (h : ↥P) :
    flipSign (flipSign σ h) h = σ := by
  funext x
  simp only [flipSign, Function.update]
  split_ifs with hx
  · subst hx; simp
  · rfl

lemma flipSign_comm {P : Finset RP2} (σ : ↥P → Bool) (h1 h2 : ↥P) :
    flipSign (flipSign σ h1) h2 = flipSign (flipSign σ h2) h1 := by
  funext x
  simp only [flipSign, Function.update]
  by_cases hx1 : x = h1 <;> by_cases hx2 : x = h2
  · subst hx1; subst hx2; rfl
  · subst hx1; simp [hx2]
  · subst hx2; simp [hx1]
  · simp [hx1, hx2]

lemma flipSign_apply_self {P : Finset RP2} (σ : ↥P → Bool) (h : ↥P) :
    flipSign σ h h = !(σ h) := by
  simp [flipSign]

lemma flipSign_apply_ne {P : Finset RP2} (σ : ↥P → Bool) {h x : ↥P} (hne : x ≠ h) :
    flipSign σ h x = σ x := by
  simp [flipSign, hne]

lemma realizable_flipSign_of_isWall {P : Finset RP2} {σ : ↥P → Bool} {h : ↥P}
    (hw : IsWall P σ h) : Realizable P (flipSign σ h) := hw

lemma isWall_flipSign_self {P : Finset RP2} {σ : ↥P → Bool} {h : ↥P}
    (hR : Realizable P σ) : IsWall P (flipSign σ h) h := by
  change Realizable P (flipSign (flipSign σ h) h)
  rw [flipSign_self]
  exact hR

noncomputable def realizableSet (P : Finset RP2) : Finset (↥P → Bool) :=
  @Finset.filter _ (Realizable P) (Classical.decPred _) Finset.univ

noncomputable def wallSet (P : Finset RP2) (σ : ↥P → Bool) : Finset ↥P :=
  @Finset.filter _ (IsWall P σ) (Classical.decPred _) Finset.univ

noncomputable def wallCount (P : Finset RP2) (σ : ↥P → Bool) : ℕ :=
  (wallSet P σ).card

def IsTriangle (P : Finset RP2) (σ : ↥P → Bool) : Prop :=
  Realizable P σ ∧ wallCount P σ = 3

def IsGoodChamber (P : Finset RP2) (σ : ↥P → Bool) : Prop :=
  IsTriangle P σ ∧
    ∀ a b : ↥P, a ≠ b → IsWall P σ a → IsWall P σ b → (linePoints P (join a.1 b.1)).card = 3

-- Exact Melchior excess identity on S^2:
-- 6 + ∑_{σ realizable} (wallCount σ - 3) + 2 * ∑_{k ≥ 4} (k - 3) = 2 * t_2
theorem melchior_excess_identity (P : Finset RP2) (hnc : ∀ l : RP2, linePoints P l ≠ P) :
    6 + (∑ σ ∈ realizableSet P, (wallCount P σ - 3)) +
      2 * (∑ l ∈ (linesOf P).filter (fun l => 4 ≤ (linePoints P l).card),
        ((linePoints P l).card - 3)) = 2 * (ordinaryLines P).card := by
  classical
  have hcard3 : 3 ≤ P.card := three_le_card_of_noncollinear hnc
  have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hnc' : ∀ p : RP2, ∃ l ∈ P, ¬ incident p l := by
    intro p
    have hneq := hnc p
    by_contra hall; push Not at hall; apply hneq; ext x
    simp only [linePoints, Finset.mem_filter, and_iff_left_iff_imp]
    intro hx; exact (incident_comm _ _).mp (hall x hx)
  have h3le : ∀ σ ∈ realizableSet P, 3 ≤ wallCount P σ := fun σ hσ =>
    three_le_wallCount hnc' (Finset.mem_filter.mp hσ).2
  have hwall_split : (∑ σ ∈ realizableSet P, (wallCount P σ - 3)) + 3 * chamberCount P =
      ∑ σ ∈ realizableSet P, wallCount P σ := by
    have h3c : 3 * chamberCount P = ∑ _σ ∈ realizableSet P, 3 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    rw [h3c, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have := h3le σ hσ; omega
  have hdouble : ∑ σ ∈ realizableSet P, wallCount P σ =
      4 * ∑ l ∈ linesOf P, (linePoints P l).card := by
    have hswap : ∑ σ ∈ realizableSet P, wallCount P σ =
        ∑ h : ↥P, (@Finset.filter _ (fun σ => IsWall P σ h) (Classical.decPred _) (realizableSet P)).card := by
      simp only [wallCount, wallSet, Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hterm : ∀ h : ↥P,
        (@Finset.filter _ (fun σ => IsWall P σ h) (Classical.decPred _) (realizableSet P)).card =
        4 * ((P.erase h.1).image (fun l => meet l h.1)).card := by
      intro h
      rw [realizableSet, wallCount_for_line h]
      have her_ne : (P.erase h.1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem h.2]; omega
      rw [onPlaneChamberCount_eq (P.erase h.1) h.1 her_ne (Finset.notMem_erase h.1 P)]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_coe_sort P (fun h => ((P.erase h).image (fun l => meet l h)).card)]
    exact sum_meet_card_eq P
  have heuler := chamberCount_eq_euler P hP_ne
  have hsum_sub : (∑ l ∈ linesOf P, ((linePoints P l).card - 1)) + (linesOf P).card =
      ∑ l ∈ linesOf P, (linePoints P l).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have := two_le_card_linePoints hl; omega
  have hsplit : ∑ l ∈ linesOf P, (linePoints P l).card + (ordinaryLines P).card =
      3 * (linesOf P).card +
        ∑ l ∈ (linesOf P).filter (fun l => 4 ≤ (linePoints P l).card),
          ((linePoints P l).card - 3) := by
    have hord : (ordinaryLines P).card =
        ((linesOf P).filter (fun l => (linePoints P l).card = 2)).card := rfl
    rw [hord, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
    have h3v : 3 * (linesOf P).card = ∑ _l ∈ linesOf P, 3 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h3v, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have h2 := two_le_card_linePoints hl
    split_ifs <;> omega
  omega

private lemma signVal_sq (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> simp [signVal]

private lemma dot3_comm' (u v : Vec3) : dot3 u v = dot3 v u := by
  simp only [dot3]; ring

-- Three pairwise distinct walls of a realizable chamber are linearly independent in ℝ^3.
lemma triangle_walls_linIndep {P : Finset RP2} {σ : ↥P → Bool}
    (hR : Realizable P σ) {a b c : ↥P} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hwa : IsWall P σ a) (hwb : IsWall P σ b) (hwc : IsWall P σ c) :
    dot3 (cross3 (repVec a.1) (repVec b.1)) (repVec c.1) ≠ 0 := by
  intro hdet0
  have hcr_ne : cross3 (repVec a.1) (repVec b.1) ≠ (0, 0, 0) := by
    intro h0; apply hab; apply Subtype.ext
    rw [← mkRP2_repVec a.1, ← mkRP2_repVec b.1]
    exact (mkRP2_eq_iff _ _).mpr ((cross3_eq_zero_iff (repVec_ne_zero a.1) (repVec_ne_zero b.1)).mp h0)
  let va := repVec a.1; let vb := repVec b.1; let vc := repVec c.1
  let w := cross3 va vb
  have hlin : ∃ α β : ℝ,
      vc.1 = α * va.1 + β * vb.1 ∧
      vc.2.1 = α * va.2.1 + β * vb.2.1 ∧
      vc.2.2 = α * va.2.2 + β * vb.2.2 := by
    let M : Mat3 := Matrix.of fun r col =>
      match col with | 0 => toFin3 va r | 1 => toFin3 vb r | 2 => toFin3 w r
    have hMdet : M.det = dot3 w w := by
      simp only [M, w, Matrix.det_fin_three, Matrix.of_apply, toFin3, dot3, cross3]; ring
    have hMne : M.det ≠ 0 := by rw [hMdet]; exact ne_of_gt (dot3_self_pos hcr_ne)
    let coeffs := M⁻¹.mulVec (toFin3 vc)
    have hMc : M.mulVec coeffs = toFin3 vc := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMne), Matrix.one_mulVec]
    have hc2 : coeffs 2 = 0 := by
      have hdot : dot3 (ofFin3 (M.mulVec coeffs)) w = dot3 vc w := by rw [hMc, ofFin3_toFin3]
      have h0 : dot3 vc w = 0 := by rw [dot3_comm']; exact hdet0
      rw [h0] at hdot
      have hexp : dot3 (ofFin3 (M.mulVec coeffs)) w = coeffs 2 * dot3 w w := by
        simp only [M, w, ofFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.of_apply, toFin3, dot3, cross3]; ring
      rw [hexp] at hdot
      exact (mul_eq_zero.mp hdot).resolve_right (ne_of_gt (dot3_self_pos hcr_ne))
    refine ⟨coeffs 0, coeffs 1, ?_, ?_, ?_⟩
    · have := congrFun hMc 0
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, toFin3, hc2,
        mul_zero, add_zero] at this; linarith
    · have := congrFun hMc 1
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, toFin3, hc2,
        mul_zero, add_zero] at this; linarith
    · have := congrFun hMc 2
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, toFin3, hc2,
        mul_zero, add_zero] at this; linarith
  obtain ⟨α, β, h1, h2, h3⟩ := hlin
  let sa := signVal (σ a); let sb := signVal (σ b); let sc := signVal (σ c)
  have hsa2 : sa * sa = 1 := signVal_sq (σ a)
  have hsb2 : sb * sb = 1 := signVal_sq (σ b)
  let A := sc * α * sa
  let B := sc * β * sb
  have hcomb : ∀ x : Vec3, sc * dot3 vc x = A * (sa * dot3 va x) + B * (sb * dot3 vb x) := by
    intro x
    have hdot : dot3 vc x = α * dot3 va x + β * dot3 vb x := by
      simp only [dot3, h1, h2, h3]; ring
    rw [hdot]
    calc sc * (α * dot3 va x + β * dot3 vb x)
        = sc * α * (sa * sa) * dot3 va x + sc * β * (sb * sb) * dot3 vb x := by rw [hsa2, hsb2]; ring
      _ = A * (sa * dot3 va x) + B * (sb * dot3 vb x) := by dsimp only [A, B]; ring
  obtain ⟨x0, hx0⟩ := hR
  obtain ⟨xa, hxa⟩ := hwa
  obtain ⟨xb, hxb⟩ := hwb
  obtain ⟨xc, hxc⟩ := hwc
  have hx0a : 0 < sa * dot3 va x0 := hx0 a
  have hx0b : 0 < sb * dot3 vb x0 := hx0 b
  have hx0c : 0 < sc * dot3 vc x0 := hx0 c
  have hxaa : sa * dot3 va xa < 0 := by
    have h := hxa a; simp only [Function.update_self, signVal_not] at h; dsimp only [sa]; linarith
  have hxab : 0 < sb * dot3 vb xa := by
    have h := hxa b; simp only [Function.update_of_ne hab.symm] at h; exact h
  have hxac : 0 < sc * dot3 vc xa := by
    have h := hxa c; simp only [Function.update_of_ne hca] at h; exact h
  have hxba : 0 < sa * dot3 va xb := by
    have h := hxb a; simp only [Function.update_of_ne hab] at h; exact h
  have hxbb : sb * dot3 vb xb < 0 := by
    have h := hxb b; simp only [Function.update_self, signVal_not] at h; dsimp only [sb]; linarith
  have hxbc : 0 < sc * dot3 vc xb := by
    have h := hxb c; simp only [Function.update_of_ne hbc.symm] at h; exact h
  have hxca : 0 < sa * dot3 va xc := by
    have h := hxc a; simp only [Function.update_of_ne hca.symm] at h; exact h
  have hxcb : 0 < sb * dot3 vb xc := by
    have h := hxc b; simp only [Function.update_of_ne hbc] at h; exact h
  have hxcc : sc * dot3 vc xc < 0 := by
    have h := hxc c; simp only [Function.update_self, signVal_not] at h; dsimp only [sc]; linarith
  have h0eq := hcomb x0; have haeq := hcomb xa; have hbeq := hcomb xb; have hceq := hcomb xc
  by_cases hA : 0 ≤ A <;> by_cases hB : 0 ≤ B <;> nlinarith

-- Key vertex lemma for a triangle σ with walls {a, b, c}:
-- The unique vertex ray v_ab = ± cross3 a b with signVal (σ c) * dot3 (repVec c) v_ab > 0
-- satisfies 0 ≤ signVal (σ h) * dot3 (repVec h) v_ab for ALL h ∈ P!
lemma triangle_vertex_nonneg {P : Finset RP2} {σ : ↥P → Bool}
    (htri : IsTriangle P σ) {a b c : ↥P} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hwa : IsWall P σ a) (hwb : IsWall P σ b) (hwc : IsWall P σ c) :
    ∃ (v : Vec3) (hv : v ≠ (0, 0, 0)),
      mkRP2 v hv = join a.1 b.1 ∧
      dot3 (repVec a.1) v = 0 ∧ dot3 (repVec b.1) v = 0 ∧
      0 < signVal (σ c) * dot3 (repVec c.1) v ∧
      ∀ h : ↥P, 0 ≤ signVal (σ h) * dot3 (repVec h.1) v := by
  classical
  have hdet := triangle_walls_linIndep htri.1 hab hbc hca hwa hwb hwc
  let cr := cross3 (repVec a.1) (repVec b.1)
  have hcr_ne : cr ≠ (0, 0, 0) := by
    intro h0; apply hdet; simp [cr, h0, dot3]
  let s : ℝ := if 0 < signVal (σ c) * dot3 (repVec c.1) cr then 1 else -1
  have hs_ne : s ≠ 0 := by dsimp [s]; split_ifs <;> norm_num
  let v : Vec3 := smul3 s cr
  have hv_ne : v ≠ (0, 0, 0) := by
    intro h0; apply hcr_ne
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg (fun u => u.2.1) h0
    have h3 := congrArg (fun u => u.2.2) h0
    simp only [v, smul3] at h1 h2 h3
    exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hs_ne)
      (Prod.ext ((mul_eq_zero.mp h2).resolve_left hs_ne) ((mul_eq_zero.mp h3).resolve_left hs_ne))
  have hva : dot3 (repVec a.1) v = 0 := by simp [v, cr, smul3, dot3, cross3]; ring
  have hvb : dot3 (repVec b.1) v = 0 := by simp [v, cr, smul3, dot3, cross3]; ring
  have hvc : 0 < signVal (σ c) * dot3 (repVec c.1) v := by
    have hmul : signVal (σ c) * dot3 (repVec c.1) v = s * (signVal (σ c) * dot3 (repVec c.1) cr) := by
      simp [v, smul3, dot3]; ring
    rw [hmul]
    have hdet' : dot3 (repVec c.1) cr ≠ 0 := by rw [dot3_comm']; exact hdet
    have hnz : signVal (σ c) * dot3 (repVec c.1) cr ≠ 0 := mul_ne_zero (signVal_ne_zero _) hdet'
    dsimp [s]; split_ifs with hpos
    · linarith
    · push Not at hpos
      have hlt : signVal (σ c) * dot3 (repVec c.1) cr < 0 := lt_of_le_of_ne hpos hnz
      linarith
  have hv_join : mkRP2 v hv_ne = join a.1 b.1 := by
    have hab1 : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    refine join_unique hab1 ?_ ?_
    · rw [← mkRP2_repVec a.1, incident_mkRP2]; exact hva
    · rw [← mkRP2_repVec b.1, incident_mkRP2]; exact hvb
  have hall_nonneg : ∀ h : ↥P, 0 ≤ signVal (σ h) * dot3 (repVec h.1) v := by
    by_contra hneg; push Not at hneg
    obtain ⟨h0, hh0⟩ := hneg
    obtain ⟨x0, hx0⟩ := htri.1
    let val : ↥P → Vec3 → ℝ := fun h u => signVal (σ h) * dot3 (repVec h.1) u
    have hval_lin : ∀ h (t : ℝ) (u1 u2 : Vec3),
        val h (add3 (smul3 (1 - t) u1) (smul3 t u2)) = (1 - t) * val h u1 + t * val h u2 := by
      intro h t u1 u2; simp only [val, dot3, add3, smul3]; ring
    let negSet : Finset ↥P := Finset.univ.filter (fun h : ↥P => val h v < 0)
    have hneg_ne : negSet.Nonempty := ⟨h0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh0⟩⟩
    let tOf : ↥P → ℝ := fun h => val h x0 / (val h x0 - val h v)
    obtain ⟨hmin, hhmin_mem, hhmin_le⟩ := Finset.exists_min_image negSet tOf hneg_ne
    have hhmin_neg : val hmin v < 0 := (Finset.mem_filter.mp hhmin_mem).2
    let t0 := tOf hmin
    have ht0_pos : 0 < t0 := div_pos (hx0 hmin) (by have := hx0 hmin; linarith)
    have ht0_lt1 : t0 < 1 := by
      dsimp only [t0, tOf]; rw [div_lt_one (by have := hx0 hmin; linarith)]; linarith
    let y : Vec3 := add3 (smul3 (1 - t0) x0) (smul3 t0 v)
    have hy_hmin : dot3 (repVec hmin.1) y = 0 := by
      have hmul : val hmin y = 0 := by
        rw [hval_lin]; dsimp only [t0, tOf]
        have hden : val hmin x0 - val hmin v ≠ 0 := by have := hx0 hmin; linarith
        field_simp [hden]; ring
      exact (mul_eq_zero.mp hmul).resolve_left (signVal_ne_zero _)
    have hy_nonneg : ∀ h : ↥P, 0 ≤ val h y := by
      intro h; rw [hval_lin]
      by_cases hbn : val h v < 0
      · have hle := hhmin_le h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbn⟩)
        have hden : 0 < val h x0 - val h v := by have := hx0 h; linarith
        have := (le_div_iff₀ hden).mp hle; linarith
      · push Not at hbn; have := hx0 h; nlinarith
    have hy_abc_pos : ∀ h ∈ ({a, b, c} : Finset ↥P), 0 < val h y := by
      intro h hh; rw [hval_lin]; have hpos0 := hx0 h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl
      · have : val h v = 0 := by simp [val, hva]
        rw [this]; nlinarith
      · have : val h v = 0 := by simp [val, hvb]
        rw [this]; nlinarith
      · nlinarith
    have hy_ne : y ≠ (0, 0, 0) := by
      intro hy0; have hpa := hy_abc_pos a (by simp)
      rw [hy0] at hpa; simp [val, dot3] at hpa
    let Z : Finset ↥P := Finset.univ.filter (fun k : ↥P => dot3 (repVec k.1) y = 0)
    have hZ_ne : Z.Nonempty := ⟨hmin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_hmin⟩⟩
    -- Pick u ∉ span(x0, y) with val hmin u < 0
    have hex_u : ∃ u : Vec3, val hmin u < 0 ∧
        ∀ k1 ∈ Z, ∀ k2 ∈ Z, k1 ≠ k2 →
          ∀ s : ℝ, 0 < s → s < 1 →
            dot3 (repVec k1.1) (add3 (smul3 (1 - s) x0) (smul3 s u)) = 0 →
            dot3 (repVec k2.1) (add3 (smul3 (1 - s) x0) (smul3 s u)) = 0 → False := by
      let u0 := smul3 (-signVal (σ hmin)) (repVec hmin.1)
      have hu0 : val hmin u0 < 0 := by
        simp only [val, u0, dot3, smul3]
        have hself := dot3_self_pos (repVec_ne_zero hmin.1)
        simp only [dot3] at hself
        have hsq := signVal_sq (σ hmin)
        nlinarith
      have hcr_xy : cross3 x0 y ≠ (0, 0, 0) := by
        intro h0
        have hx0_ne : x0 ≠ (0, 0, 0) := by
          intro hx; have := hx0 hmin; rw [hx] at this; simp [dot3] at this
        obtain ⟨c0, _, hxy⟩ := (cross3_eq_zero_iff hx0_ne hy_ne).mp h0
        have hdot0 : dot3 (repVec hmin.1) y = c0 * dot3 (repVec hmin.1) x0 := by
          rw [hxy]; simp [dot3, smul3]; ring
        rw [hy_hmin] at hdot0
        have hx0h : dot3 (repVec hmin.1) x0 ≠ 0 := by
          intro hz; have := hx0 hmin; rw [hz, mul_zero] at this; linarith
        have hc0z : c0 = 0 := (mul_eq_zero.mp hdot0.symm).resolve_right hx0h
        rw [hc0z] at hxy; apply hy_ne; rw [hxy]; simp [smul3]
      let n := cross3 x0 y
      have hn_pos : 0 < dot3 n n := dot3_self_pos hcr_xy
      have hex_δ : ∃ δ : ℝ, dot3 (add3 u0 (smul3 δ n)) n ≠ 0 ∧ val hmin (add3 u0 (smul3 δ n)) < 0 := by
        by_cases hu0n : dot3 u0 n ≠ 0
        · exact ⟨0, by simpa [add3, smul3] using hu0n, by simpa [add3, smul3] using hu0⟩
        · push Not at hu0n
          let B := |val hmin n| + 1
          let δ := (- val hmin u0) / (2 * B)
          have hB_pos : 0 < B := by positivity
          have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
          refine ⟨δ, ?_, ?_⟩
          · have : dot3 (add3 u0 (smul3 δ n)) n = dot3 u0 n + δ * dot3 n n := by
              simp [dot3, add3, smul3]; ring
            rw [this, hu0n, zero_add]; exact ne_of_gt (mul_pos hδ_pos hn_pos)
          · have : val hmin (add3 u0 (smul3 δ n)) = val hmin u0 + δ * val hmin n := by
              simp [val, dot3, add3, smul3]; ring
            rw [this]
            have hle : val hmin n ≤ B := by have := le_abs_self (val hmin n); linarith
            have hmul : δ * val hmin n ≤ δ * B := mul_le_mul_of_nonneg_left hle hδ_pos.le
            have hδB : δ * B = (- val hmin u0) / 2 := by dsimp only [δ]; field_simp [ne_of_gt hB_pos]
            linarith
      obtain ⟨δ, hu_n, hu_neg⟩ := hex_δ
      let u := add3 u0 (smul3 δ n)
      refine ⟨u, hu_neg, fun k1 hk1 k2 hk2 hne s hs0 _ hz1 hz2 => ?_⟩
      let z := add3 (smul3 (1 - s) x0) (smul3 s u)
      have hk1y : dot3 (repVec k1.1) y = 0 := (Finset.mem_filter.mp hk1).2
      have hk2y : dot3 (repVec k2.1) y = 0 := (Finset.mem_filter.mp hk2).2
      have hk12_ne : cross3 (repVec k1.1) (repVec k2.1) ≠ (0, 0, 0) := by
        intro h0; apply hne; apply Subtype.ext
        rw [← mkRP2_repVec k1.1, ← mkRP2_repVec k2.1]
        exact (mkRP2_eq_iff _ _).mpr ((cross3_eq_zero_iff (repVec_ne_zero k1.1) (repVec_ne_zero k2.1)).mp h0)
      have hcr_yk : cross3 y (cross3 (repVec k1.1) (repVec k2.1)) = (0, 0, 0) := by
        simp only [cross3, dot3] at hk1y hk2y ⊢
        exact Prod.ext (by linear_combination (repVec k1.1).1 * hk2y - (repVec k2.1).1 * hk1y)
          (Prod.ext (by linear_combination (repVec k1.1).2.1 * hk2y - (repVec k2.1).2.1 * hk1y)
            (by linear_combination (repVec k1.1).2.2 * hk2y - (repVec k2.1).2.2 * hk1y))
      have hcr_zk : cross3 z (cross3 (repVec k1.1) (repVec k2.1)) = (0, 0, 0) := by
        simp only [cross3, dot3] at hz1 hz2 ⊢
        exact Prod.ext (by linear_combination (repVec k1.1).1 * hz2 - (repVec k2.1).1 * hz1)
          (Prod.ext (by linear_combination (repVec k1.1).2.1 * hz2 - (repVec k2.1).2.1 * hz1)
            (by linear_combination (repVec k1.1).2.2 * hz2 - (repVec k2.1).2.2 * hz1))
      obtain ⟨cy, hcy_ne, hy_eq⟩ := (cross3_eq_zero_iff hy_ne hk12_ne).mp hcr_yk
      have hzn : dot3 z n = 0 := by
        have hzy : cross3 z y = (0, 0, 0) := by
          have h1 : smul3 cy (cross3 z y) = cross3 z (smul3 cy y) := by
            simp only [smul3, cross3]; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
          rw [← hy_eq, hcr_zk] at h1
          have hf1 := congrArg Prod.fst h1
          have hf2 := congrArg (fun v => v.2.1) h1
          have hf3 := congrArg (fun v => v.2.2) h1
          simp only [smul3] at hf1 hf2 hf3
          exact Prod.ext ((mul_eq_zero.mp hf1).resolve_left hcy_ne)
            (Prod.ext ((mul_eq_zero.mp hf2).resolve_left hcy_ne) ((mul_eq_zero.mp hf3).resolve_left hcy_ne))
        have : dot3 z n = - dot3 x0 (cross3 z y) := by simp [n, dot3, cross3]; ring
        rw [this, hzy]; simp [dot3]
      have hzn' : dot3 z n = s * dot3 u n := by simp only [z, n, dot3, add3, smul3, cross3]; ring
      rw [hzn'] at hzn
      exact hu_n ((mul_eq_zero.mp hzn).resolve_left (ne_of_gt hs0))
    obtain ⟨u, hu_neg, hu_unique⟩ := hex_u
    let Zneg : Finset ↥P := Z.filter (fun k => val k u < 0)
    have hZneg_ne : Zneg.Nonempty :=
      ⟨hmin, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_hmin⟩, hu_neg⟩⟩
    let sOf : ↥P → ℝ := fun k => val k x0 / (val k x0 - val k u)
    obtain ⟨k1, hk1_mem, hk1_le⟩ := Finset.exists_min_image Zneg sOf hZneg_ne
    have hk1_Z : k1 ∈ Z := (Finset.mem_filter.mp hk1_mem).1
    have hk1_neg : val k1 u < 0 := (Finset.mem_filter.mp hk1_mem).2
    let s0 := sOf k1
    have hs0_pos : 0 < s0 := div_pos (hx0 k1) (by have := hx0 k1; linarith)
    have hs0_lt1 : s0 < 1 := by
      dsimp only [s0, sOf]; rw [div_lt_one (by have := hx0 k1; linarith)]; linarith
    -- For every k ∈ Z with k ≠ k1, val k z0 > 0 where z0 = (1-s0) x0 + s0 u;
    -- Perturb s0 slightly to s1 > s0 (or perturb z0 along -signVal (σ k1) • repVec k1) so val k1 < 0 and val k > 0 for k ∈ Z \ {k1}!
    let z0 : Vec3 := add3 (smul3 (1 - s0) x0) (smul3 s0 u)
    have hz0_k1 : dot3 (repVec k1.1) z0 = 0 := by
      have hmul : val k1 z0 = 0 := by
        rw [hval_lin]; dsimp only [s0, sOf]
        have hden : val k1 x0 - val k1 u ≠ 0 := by have := hx0 k1; linarith
        field_simp [hden]; ring
      exact (mul_eq_zero.mp hmul).resolve_left (signVal_ne_zero _)
    have hz0_Z_pos : ∀ k ∈ Z.erase k1, 0 < val k z0 := by
      intro k hk
      have hne : k ≠ k1 := Finset.ne_of_mem_erase hk
      have hkZ : k ∈ Z := Finset.mem_of_mem_erase hk
      have hge : 0 ≤ val k z0 := by
        rw [hval_lin]
        by_cases hkn : val k u < 0
        · have hle := hk1_le k (Finset.mem_filter.mpr ⟨hkZ, hkn⟩)
          have hden : 0 < val k x0 - val k u := by have := hx0 k; linarith
          have := (le_div_iff₀ hden).mp hle; linarith
        · push Not at hkn; have := hx0 k; nlinarith
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact hlt
      · exfalso
        have hz0k : dot3 (repVec k.1) z0 = 0 :=
          (mul_eq_zero.mp heq.symm).resolve_left (signVal_ne_zero _)
        exact hu_unique k1 hk1_Z k hkZ hne.symm s0 hs0_pos hs0_lt1 hz0_k1 hz0k
    -- Perturb z0 by tiny δ1 > 0 in direction (-signVal (σ k1) • repVec k1) to get z1 with
    -- val k1 z1 < 0 and val k z1 > 0 for all k ∈ Z \ {k1}!
    let w1 := smul3 (-signVal (σ k1)) (repVec k1.1)
    obtain ⟨δ1, hδ1, hpert1⟩ := exists_pos_perturb_subset (Z.erase k1)
      (fun k : ↥P => smul3 (signVal (σ k)) (repVec k.1))
      (fun k hk => by
        have hp := hz0_Z_pos k hk; simp only [val, dot3, smul3] at hp ⊢; linarith)
      (v := w1)
    let z1 := add3 z0 (smul3 δ1 w1)
    have hz1_k1 : val k1 z1 < 0 := by
      have hself := dot3_self_pos (repVec_ne_zero k1.1)
      have hsq := signVal_sq (σ k1)
      have hexp : val k1 z1 =
          signVal (σ k1) * dot3 (repVec k1.1) z0 -
          δ1 * (signVal (σ k1) * signVal (σ k1)) * dot3 (repVec k1.1) (repVec k1.1) := by
        simp only [val, z1, w1, dot3, add3, smul3]; ring
      rw [hexp, hz0_k1, hsq]; nlinarith
    have hz1_Z_pos : ∀ k ∈ Z.erase k1, 0 < val k z1 := by
      intro k hk
      have hp := hpert1 k hk
      have hexp : val k z1 = dot3 (smul3 (signVal (σ k)) (repVec k.1)) (add3 z0 (smul3 δ1 w1)) := by
        simp only [val, z1, dot3, smul3, add3]; ring
      linarith
    -- Now y + ε z1 (for tiny ε > 0) witnesses IsWall P σ k1!
    obtain ⟨ε, hε, hpert2⟩ := exists_pos_perturb_subset (Finset.univ.filter (fun k : ↥P => k ∉ Z))
      (fun k : ↥P => smul3 (signVal (σ k)) (repVec k.1))
      (fun k hk => by
        have hk_notZ : k ∉ Z := (Finset.mem_filter.mp hk).2
        have hne0 : dot3 (repVec k.1) y ≠ 0 := by
          intro h0; exact hk_notZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
        have hge := hy_nonneg k
        have hpos : 0 < val k y :=
          lt_of_le_of_ne hge (Ne.symm (mul_ne_zero (signVal_ne_zero _) hne0))
        simp only [val, dot3, smul3] at hpos ⊢; linarith)
      (v := z1)
    have hk1_wall : IsWall P σ k1 := by
      refine ⟨add3 y (smul3 ε z1), fun k => ?_⟩
      by_cases hk1_eq : k = k1
      · subst hk1_eq
        simp only [Function.update_self, signVal_not]
        have hy0 : dot3 (repVec k.1) y = 0 := (Finset.mem_filter.mp hk1_Z).2
        have hexp : -signVal (σ k) * dot3 (repVec k.1) (add3 y (smul3 ε z1)) =
            -signVal (σ k) * dot3 (repVec k.1) y - ε * val k z1 := by
          simp only [val, dot3, add3, smul3]; ring
        rw [hexp, hy0]; nlinarith
      · simp only [Function.update_of_ne hk1_eq]
        by_cases hkZ : k ∈ Z
        · have hy0 : dot3 (repVec k.1) y = 0 := (Finset.mem_filter.mp hkZ).2
          have hp := hz1_Z_pos k (Finset.mem_erase.mpr ⟨hk1_eq, hkZ⟩)
          have hexp : signVal (σ k) * dot3 (repVec k.1) (add3 y (smul3 ε z1)) =
              signVal (σ k) * dot3 (repVec k.1) y + ε * val k z1 := by
            simp only [val, dot3, add3, smul3]; ring
          rw [hexp, hy0]; nlinarith
        · have hk := hpert2 k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkZ⟩)
          have hexp : signVal (σ k) * dot3 (repVec k.1) (add3 y (smul3 ε z1)) =
              dot3 (smul3 (signVal (σ k)) (repVec k.1)) (add3 y (smul3 ε z1)) := by
            simp only [dot3, smul3, add3]; ring
          linarith
    have hk1_not_abc : k1 ∉ ({a, b, c} : Finset ↥P) := by
      intro hmem
      have hpos := hy_abc_pos k1 hmem
      have hy0 : dot3 (repVec k1.1) y = 0 := (Finset.mem_filter.mp hk1_Z).2
      simp only [val, hy0, mul_zero] at hpos; linarith
    have hsub : insert k1 ({a, b, c} : Finset ↥P) ⊆ wallSet P σ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [wallSet, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : (insert k1 ({a, b, c} : Finset ↥P)).card = 4 := by
      rw [Finset.card_insert_of_notMem hk1_not_abc]
      have hcard3 : ({a, b, c} : Finset ↥P).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
            Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
      omega
    have hle3 : (insert k1 ({a, b, c} : Finset ↥P)).card ≤ wallCount P σ := Finset.card_le_card hsub
    have hwc3 : wallCount P σ = 3 := htri.2
    omega
  exact ⟨v, hv_ne, hv_join, hva, hvb, hvc, hall_nonneg⟩

end Conjectures.Goldbach.GreenTao2013
