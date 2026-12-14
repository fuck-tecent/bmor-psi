import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part105Scales

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Mobile.Good
section

/-! # The good execution -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} [Big e] {w : e.WorldData} {G : Strategy e.setup}

section Demo

lemma demo_obstruction {A : e.FullMat ℂ}
    {X : e.Points} (hx : Lattice e.ℓ X) {pick : e.Idle × e.SubSamples ↪ e.Sector}
    (ha : ∀ i j, Reads (rectified A)ᵀ Mon.val Mon.val Mon.val Mon.val
      (pick (i,j)) (X (e.front j)))
    (hd : CloseDown G 0 0 (e.setup.threshold e.quota) A) : False := by
  have small : e.ℓ ≤ e.quota / e.k := by
    unfold quota
    rw [le_div_iff₀ e.k_pos_real]
    have h1 : (e.k : ℝ) ≤ (e.k : ℝ) ^ 10 := le_self_pow₀ e.one_le_k (by decide)
    have h2 := mul_le_mul_of_nonneg_right h1 e.ell_pos.le
    linarith
  have width : (e.k:ℝ) * e.deg ≤ e.quota := by
    unfold deg Config.D quota
    push_cast
    have hb : (Fintype.card e.B : ℝ) ≤ e.s := Nat.cast_le.mpr e.valid.b_le
    have hsk : (e.s : ℝ) ≤ e.k := (le_self_pow₀ e.one_le_s' (by decide)).trans e.k_ge_s100
    have hk := e.k_ge_mil
    have h1 : (e.k : ℝ) * (200 * (Fintype.card e.B : ℝ) * (e.k : ℝ)) ≤ 200 * (e.k : ℝ) ^ 3 := by
      have hbk : (Fintype.card e.B : ℝ) ≤ (e.k : ℝ) := hb.trans hsk
      have hm := mul_le_mul_of_nonneg_right hbk (show (0 : ℝ) ≤ 200 * (e.k : ℝ) ^ 2 by positivity)
      linarith [show (e.k : ℝ) * (200 * (Fintype.card e.B : ℝ) * (e.k : ℝ)) = (Fintype.card e.B : ℝ) * (200 * (e.k : ℝ) ^ 2) by ring,
                show (e.k : ℝ) * (200 * (e.k : ℝ) ^ 2) = 200 * (e.k : ℝ) ^ 3 by ring]
    have h2 : 200 * (e.k : ℝ) ^ 3 ≤ (e.k : ℝ) ^ 10 := by
      have h4 : (e.k : ℝ) ^ 4 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by decide)
      have h34 : 200 * (e.k : ℝ) ^ 3 ≤ (e.k : ℝ) ^ 4 := by
        rw [pow_succ]; nlinarith [pow_nonneg e.k_pos_real.le 3]
      exact h34.trans h4
    exact (h1.trans h2).trans (le_mul_of_one_le_right (by positivity) e.ellScale.2.2)
  exact hd.obstruction {
    y' := Mon.val
    y := Mon.val
    m' := Mon.val
    m := Mon.val
    states m hm := ⟨⟨m,hm.trans e.degree_lt_edge.le⟩,rfl⟩
    memory m hm := ⟨⟨m,hm.trans e.degree_lt_edge.le⟩,rfl⟩
    J := e.SubSamples
    pick := pick
    inj := pick.injective
    sample _ := X ∘ e.front
    action := ha
    solves _ := (hx.solves e.degree_lt_edge).mono (by
      unfold quota
      have hb : (Fintype.card e.B : ℝ) ≤ e.s := Nat.cast_le.mpr e.valid.b_le
      have hsk : (e.s : ℝ) ≤ e.k := (le_self_pow₀ e.one_le_s' (by decide)).trans e.k_ge_s100
      have hk := e.k_ge_mil
      have hdeg : (e.setup.degree : ℝ) ≤ (20 * Fintype.card e.B * e.k : ℕ) := by
        exact_mod_cast e.degree_lt_edge.le
      have h1 : ((20 * Fintype.card e.B * e.k : ℕ) : ℝ) ≤ 20 * (e.k : ℝ) ^ 2 := by
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right (hb.trans hsk) e.k_pos_real.le]
      have hdeg1 : (e.setup.degree : ℝ) + 1 ≤ 21 * (e.k : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (e.k : ℝ) ^ 2 := one_le_pow₀ e.one_le_k
        linarith
      have h2l : 2 * e.ℓ + 3 ≤ 5 * e.ℓ := by linarith [e.ellScale.2.2]
      have hell_pos := e.ell_pos
      have hmul1 : ((e.setup.degree : ℝ) + 1) * (2 * e.ℓ + 3) ≤ (21 * (e.k : ℝ) ^ 2) * (5 * e.ℓ) :=
        mul_le_mul hdeg1 h2l (by positivity) (by positivity)
      have hmul2 : (Fintype.card e.B : ℝ) * (((e.setup.degree : ℝ) + 1) * (2 * e.ℓ + 3)) ≤
          (e.k : ℝ) * ((21 * (e.k : ℝ) ^ 2) * (5 * e.ℓ)) :=
        mul_le_mul (hb.trans hsk) hmul1 (by positivity) e.k_pos_real.le
      have h3 : 105 * (e.k : ℝ) ^ 3 ≤ (e.k : ℝ) ^ 10 := by
        have h4 : (e.k : ℝ) ^ 4 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by decide)
        have h34 : 105 * (e.k : ℝ) ^ 3 ≤ (e.k : ℝ) ^ 4 := by
          rw [pow_succ]; nlinarith [pow_nonneg e.k_pos_real.le 3]
        exact h34.trans h4
      have hfinal := mul_le_mul_of_nonneg_right h3 e.ell_pos.le
      linarith [show (e.k : ℝ) * ((21 * (e.k : ℝ) ^ 2) * (5 * e.ℓ)) = 105 * (e.k : ℝ) ^ 3 * e.ℓ by ring])
    size _ j l := ((hx.bound (e.front j)).mono small) l
    sufficient := e.quota_pos.le
    widths := ⟨e.deg,width,Mon.le,Mon.le⟩
    sectors := e.sectors_quota
    stateIn := e.Y_quota e.edge_le_deg
    stateOut := e.Y_quota le_rfl
    memIn := e.M_quota e.edge_le_deg
    memOut := e.M_quota le_rfl
  }

variable {f : Paths w} {M : Matrix e.B e.B ℂ} {v : e.Tray} {T : Finset e.SampleIdx}
  {X : e.Points}

lemma ideal_obstruction
    (hx : Lattice e.ℓ X) (hr : v.Realizes (w.P false) M X e.s)
    (ht : e.keep ⊆ T)
    (hd : CloseDown G 0 0 (e.goodPrec/4) ((v.ideal f M).full * mask T)) : False := by
  obtain ⟨pick,hp⟩ := hr.sends (f := f) ht
  refine demo_obstruction hx hp (hd.wear (Paths.output_tame f.valid)
    (Paths.encoder_tame f.valid).inv (by positivity) ?_)
  have hc : 5 * (e.s:ℝ) ≤ e.cap := by linarith [e.ell_le_cap, e.s_le_ell]
  have hthr := e.threshold_le
  have hdye := e.dye_le hc
  unfold Config.goodPrec quota at *
  have hk := e.k_ge_mil
  have h1 : 10 * (e.k : ℝ) ^ 20 ≤ (e.k : ℝ) ^ 1000 := by
    have h21 : (e.k : ℝ) ^ 21 ≤ (e.k : ℝ) ^ 1000 := pow_le_pow_right₀ e.one_le_k (by decide)
    have h20 : 10 * (e.k : ℝ) ^ 20 ≤ (e.k : ℝ) ^ 21 := by
      rw [pow_succ]; nlinarith [pow_nonneg e.k_pos_real.le 20]
    exact h20.trans h21
  have h2 : (e.k : ℝ) ^ 10 ≤ (e.k : ℝ) ^ 20 := pow_le_pow_right₀ e.one_le_k (by decide)
  have hnn : 0 ≤ (e.k : ℝ) ^ 20 * e.ℓ := mul_nonneg (pow_nonneg e.k_pos_real.le 20) e.ell_pos.le
  have hm1 := mul_le_mul_of_nonneg_right h1 e.ell_pos.le
  have hm2 := mul_le_mul_of_nonneg_right h2 e.ell_pos.le
  have h10 : (10 : ℝ) * ((e.k : ℝ) ^ 20 * e.ℓ) = 10 * (e.k : ℝ) ^ 20 * e.ℓ := by ring
  linarith

lemma Paths.dial_cap (f : Paths w) (hm : MatSmall e.ℓ M) : (f.dial M).Small e.cap :=
  (f.dial_small hm e.ell_pos.le).mono (by
    unfold cap
    have hse := e.s_le_ell
    have hk := e.k_ge_mil
    have h1 : 10 * (1 : ℝ) ≤ (e.k : ℝ) ^ 3 := by
      have : (e.k : ℝ) ≤ (e.k : ℝ) ^ 3 := le_self_pow₀ e.one_le_k (by decide)
      linarith
    have := mul_le_mul_of_nonneg_right h1 e.ell_pos.le
    linarith)

lemma ideal_bound (f : Paths w) (hm : MatSmall e.ℓ M)
    (hv : ∀ i, VecSmall e.cap (v.η i)) : (v.ideal f M).OpBound e.quota :=
  have hc : 5 * (e.s:ℝ) ≤ e.cap := by linarith [e.ell_le_cap, e.s_le_ell]
  Machine.Small.opBound ⟨hv, f.dial_cap hm,
    fun i a => (f.move_small i a).mono (e.toll_to_quota hc)⟩ le_rfl

lemma executed_obstruction {u} (hf : f.Simulated u)
    (hx : Lattice e.ℓ X) (hr : v.Realizes (w.P false) M X e.s)
    (ht : e.keep ⊆ T)
    (hm : MatSmall e.ℓ M) (hv : ∀ i, VecSmall e.cap (v.η i))
    {m : e.Machine ℂ}
    (hn : Machine.Approx e.dust e.goodPrec (v.actual w (f.dial M) u) m)
    (hd : CloseDown G 0 (2*e.chip) e.goodPrec (m.full * mask T)) : False := by
  have hp : 100 ≤ e.goodPrec := by
    unfold Config.goodPrec
    have hk := e.k_ge_mil
    have h1 : (e.k : ℝ) ≤ (e.k : ℝ) ^ 1000 := le_self_pow₀ e.one_le_k (by decide)
    have h2 : (e.k : ℝ) ^ 1000 ≤ (e.k : ℝ) ^ 1000 * e.ℓ :=
      le_mul_of_one_le_right (by positivity) e.ellScale.2.2
    linarith
  have hc : e.gas e.quota ≤ e.goodPrec/4 := (e.gas_le le_rfl).trans (by
    unfold Config.goodPrec quota
    have hs : (e.s : ℝ) ^ 2 ≤ e.k := (pow_le_pow_right₀ e.one_le_s' (by decide)).trans e.k_ge_s100
    have hk := e.k_ge_mil
    have h1 : 4 * (e.s : ℝ) ^ 2 * (e.k : ℝ) ^ 10 ≤ (e.k : ℝ) ^ 1000 := by
      have h12 : (e.k : ℝ) ^ 12 ≤ (e.k : ℝ) ^ 1000 := pow_le_pow_right₀ e.one_le_k (by decide)
      have h11 : 4 * (e.k : ℝ) ^ 11 ≤ (e.k : ℝ) ^ 12 := by
        rw [pow_succ]; nlinarith [pow_nonneg e.k_pos_real.le 11]
      have h10 : 4 * (e.s : ℝ) ^ 2 * (e.k : ℝ) ^ 10 ≤ 4 * (e.k : ℝ) ^ 11 := by
        have := mul_le_mul_of_nonneg_right hs (show (0 : ℝ) ≤ 4 * (e.k : ℝ) ^ 10 by positivity)
        linarith [show 4 * (e.s : ℝ) ^ 2 * (e.k : ℝ) ^ 10 = (e.s : ℝ) ^ 2 * (4 * (e.k : ℝ) ^ 10) by ring,
                  show (e.k : ℝ) * (4 * (e.k : ℝ) ^ 10) = 4 * (e.k : ℝ) ^ 11 by ring]
      exact h10.trans (h11.trans h12)
    have := mul_le_mul_of_nonneg_right h1 e.ell_pos.le
    linarith [show (e.s : ℝ) ^ 2 * ((e.k : ℝ) ^ 10 * e.ℓ) = ((e.s : ℝ) ^ 2 * (e.k : ℝ) ^ 10) * e.ℓ by ring])
  have ap : Machine.Approx (2*e.dust) (e.goodPrec-1) (v.ideal f M) m :=
    (v.approx_ideal hf M).symm.trans hn (two_mul _).ge (by linarith) (by linarith)
  have h : Near (2*e.chip) (-(e.goodPrec/2)) (v.ideal f M).full m.full :=
    ap.full (ideal_bound f hm hv) e.quota_pos.le
      (by rw [chip, mul_left_comm]) (by linarith) (by linarith)
  exact ideal_obstruction hx hr ht
    (hd.near (near_mask h.symm T) (zero_add _).le (by linarith) (by linarith))

end Demo

variable {z : e.SampleData}

/-- One complex specialization defeating the down predicate. -/
def Victory (G : Strategy e.setup) (w : e.WorldData) (z : e.SampleData) : Prop :=
  ∃ u y ctl, ¬ Down G 0 (4*e.chip) (load w z refHom u y ctl).full

lemma victory (G : Strategy e.setup) (hw : w.Valid) (h : w.Good) (hz : z.Good (w.P false)) :
    Victory G w z := by
  obtain ⟨T,p,u,h⟩ := h
  obtain ⟨f,hf⟩ := Paths.exists_simulated hw (show w.GoodAt u from ⟨T,p,h⟩)
  obtain ⟨y,x,M,grid,hy,hx,hb,hm,he,hg,hsep⟩ := hz
  refine ⟨u,y,f.dial M, fun hd => ?_⟩
  let v : e.Tray := ⟨z.label,z.atPlace refHom y⟩
  let X : e.Points := fun i b => grid b (i b)
  have hl : Lattice e.ℓ X :=
    ⟨grid, fun b => ⟨e.ell_pos.le, hg b, hsep b⟩, rfl⟩
  have hr : v.Realizes (w.P false) M X e.s :=
    ⟨x,hx,hb, fun i => funext (he i)⟩
  have hv (i) : VecSmall e.cap (v.η i) := VecSmall.mono (hy i) e.ell_le_cap
  refine executed_obstruction hf hl hr (Finset.subset_univ _) hm hv
    (fun _ => (Near.refl _ _).mono e.dust_nonneg le_rfl) (G := G) ?_
  rw [mask_univ, Matrix.mul_one]
  exact (hd.mono le_rfl (by linarith [e.chip_nonneg])).close _

/-! ## Amplification -/

variable {F U : ℝ}

lemma Tray.clean_bound {M} (hw : w.Valid) (hm : GLBound (B := e.B) (K := ℂ) e.ℓ M)
    {Y} (hy : Lattice e.ℓ Y) (i) :
    VecSmall e.cap ((Tray.clean (w.P false) M Y).η i) :=
  ((hy.bound i).gsmul ((hw.P_bound false).mul hm.inv)).mono (by
    unfold cap
    have hlog := e.log_cardB
    have hse := e.s_le_ell
    have hk := e.k_ge_mil
    have h1 : (10 : ℝ) ≤ (e.k : ℝ) ^ 3 := by
      have : (e.k : ℝ) ≤ (e.k : ℝ) ^ 3 := le_self_pow₀ e.one_le_k (by decide)
      linarith
    have := mul_le_mul_of_nonneg_right h1 e.ell_pos.le
    linarith)

lemma amplify_obstruction (h : e.ValidAmp F U)
    {v : e.Tray} {u} {f : Paths w} (hf : f.Simulated u)
    (hloc : w.LocalAt u F ((e.k:ℝ)^100*U))
    {M : GL e.B ℂ} (hm : GLBound e.ℓ M)
    {X} (hx : Lattice U X)
    (hr : v.Realizes (w.P false) M.val X (-100 * F))
    (hb : (v.actual w (f.dial M.val) u).OpBound U)
    (hd : Down G 0 (4*e.chip) (v.actual w (f.dial M.val) u).full) : False := by
  have hq : e.quota ≤ U := e.quota_le_goodPrec.trans h.ample
  have hell : e.ℓ ≤ U := (e.ell_le_cap.trans (by
    unfold cap quota
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.one_le_k (by decide)) e.ell_pos.le)).trans hq
  have hU : 1 ≤ U := e.ellScale.2.2.trans hell
  have hF : (e.s : ℝ) ≤ F := (le_self_pow₀ e.one_le_s' (by decide)).trans h.frame
  have hF50 : (e.s : ℝ) ^ 50 ≤ F := (pow_le_pow_right₀ e.one_le_s' (by decide)).trans h.frame
  let ctl := f.dial M.val
  obtain ⟨g,hg⟩ := Tray.find_net f.valid hF hloc
  -- Localize at high precision.
  have h1 : CloseDown G 0 (3*e.chip) ((e.k:ℝ)^80*U) (v.localized g ctl).full := by
    refine hd.near ((hg v ctl).full hb (by linarith only [hU]) le_rfl ?_ ?_) ?_
    · exact mul_nonneg (pow_nonneg e.k_pos_real.le 80) (by linarith)
    · have hgas := e.gas_le hq
      have hs2 : (e.s : ℝ) ^ 2 ≤ e.k := (pow_le_pow_right₀ e.one_le_s' (by decide)).trans e.k_ge_s100
      have hk := e.k_ge_mil
      have h80 : (e.k : ℝ) ^ 80 + (e.s : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 100 := by
        have h81 : (e.k : ℝ) ^ 81 ≤ (e.k : ℝ) ^ 100 := pow_le_pow_right₀ e.one_le_k (by decide)
        have h1_80 : (e.k : ℝ) ≤ (e.k : ℝ) ^ 80 := le_self_pow₀ e.one_le_k (by decide)
        have h80_81 : 2 * (e.k : ℝ) ^ 80 ≤ (e.k : ℝ) ^ 81 := by
          rw [pow_succ]; nlinarith [pow_nonneg e.k_pos_real.le 80]
        linarith
      have hm := mul_le_mul_of_nonneg_right h80 (show 0 ≤ U by linarith)
      linarith
    · unfold chip; exact le_of_eq (by ring)
  -- Nudge to zero labels.
  let v' := Tray.clean (w.P false) M
  have h2 : CloseDown G 0 (2*e.chip) ((e.k:ℝ)^60*U) ((v' X).localized g ctl).full := by
    obtain ⟨d,hd',he⟩ := hr.clean
    obtain ⟨_,ht,hchange⟩ := v.localized_nudge g ctl hd' hF50
    rw [he] at hchange
    refine h1.push ht le_rfl hchange ?_ ?_
    · unfold chip; exact le_of_eq (by ring)
    · have hdye := (e.dye_le e.cap_pos.le).trans hq
      have hk := e.k_ge_mil
      have h60 : (e.k : ℝ) ^ 60 + 4 ≤ (e.k : ℝ) ^ 80 := by
        have h61 : (e.k : ℝ) ^ 61 ≤ (e.k : ℝ) ^ 80 := pow_le_pow_right₀ e.one_le_k (by decide)
        have h60_1 : (1 : ℝ) ≤ (e.k : ℝ) ^ 60 := one_le_pow₀ e.one_le_k
        have h60_61 : 5 * (e.k : ℝ) ^ 60 ≤ (e.k : ℝ) ^ 61 := by
          rw [pow_succ]; nlinarith [pow_nonneg e.k_pos_real.le 60]
        linarith
      have hm := mul_le_mul_of_nonneg_right h60 (show 0 ≤ U by linarith)
      linarith
  -- Resample.
  obtain ⟨Y,hy⟩ : ∃ Y : e.Points, Lattice e.ℓ Y := by
    obtain ⟨Y,hy⟩ := Lattice.exists_standard e
    exact ⟨Y,hy.mono (by
      unfold deg Config.D
      have hb : (Fintype.card e.B : ℝ) ≤ e.s := Nat.cast_le.mpr e.valid.b_le
      have hsk : (e.s : ℝ) ≤ e.k := (le_self_pow₀ e.one_le_s' (by decide)).trans e.k_ge_s100
      have hk := e.k_ge_mil
      have h1 : ((200 * Fintype.card e.B * e.k : ℕ) : ℝ) ≤ 200 * (e.k : ℝ) ^ 2 := by
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right (hb.trans hsk) e.k_pos_real.le]
      have h2 : 200 * (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 10 := by
        have h3 : (e.k : ℝ) ^ 3 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by decide)
        have h23 : 200 * (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 3 := by rw [pow_succ]; nlinarith [sq_nonneg (e.k : ℝ)]
        exact h23.trans h3
      exact h1.trans (h2.trans e.ell_ge_k10))⟩
  have h3 : CloseDown G 0 (2*e.chip) e.goodPrec (((v' Y).localized g ctl).full * mask e.keep) := by
    obtain ⟨_,_,hl,hr,hrows⟩ := (Tray.clean_slices (w.P false) M g ctl).mix hU hx (hy.mono hell)
    refine h2.mix hl hr hrows ?_
    unfold deg Config.D
    have hbits := e.bits_le_quota.trans hq
    have hamp := h.ample
    have hb : (Fintype.card e.B : ℝ) ≤ e.s := Nat.cast_le.mpr e.valid.b_le
    have hsk : (e.s : ℝ) ≤ e.k := (le_self_pow₀ e.one_le_s' (by decide)).trans e.k_ge_s100
    have hk := e.k_ge_mil
    have hdeg : ((200 * Fintype.card e.B * e.k : ℕ) : ℝ) ≤ (e.k : ℝ) ^ 3 := by
      push_cast
      have h1 : 200 * (Fintype.card e.B : ℝ) * (e.k : ℝ) ≤ 200 * (e.k : ℝ) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right (hb.trans hsk) e.k_pos_real.le]
      have h2 : 200 * (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 3 := by rw [pow_succ]; nlinarith [sq_nonneg (e.k : ℝ)]
      linarith
    have hdeg6 : ((200 * Fintype.card e.B * e.k : ℕ) : ℝ) ^ 6 ≤ (e.k : ℝ) ^ 18 := by
      calc ((200 * Fintype.card e.B * e.k : ℕ) : ℝ) ^ 6
          ≤ ((e.k : ℝ) ^ 3) ^ 6 := pow_le_pow_left₀ (by positivity) hdeg 6
        _ = (e.k : ℝ) ^ 18 := by rw [← pow_mul]
    have h60 : 3 + 2 * (e.k : ℝ) ^ 18 ≤ (e.k : ℝ) ^ 60 := by
      have h19 : (e.k : ℝ) ^ 19 ≤ (e.k : ℝ) ^ 60 := pow_le_pow_right₀ e.one_le_k (by decide)
      have h18 : 3 + 2 * (e.k : ℝ) ^ 18 ≤ (e.k : ℝ) ^ 19 := by
        have h1 : (1 : ℝ) ≤ (e.k : ℝ) ^ 18 := one_le_pow₀ e.one_le_k
        rw [pow_succ]; nlinarith [pow_nonneg e.k_pos_real.le 18]
      exact h18.trans h19
    have hm60 := mul_le_mul_of_nonneg_right h60 (show 0 ≤ U by linarith)
    have hdegU := mul_le_mul_of_nonneg_right hdeg6 (show 0 ≤ U by linarith)
    linarith
  -- Return to ordinary precision.
  have hback := (hg (v' Y) ctl).mono le_rfl (show e.goodPrec ≤ (e.k : ℝ) ^ 100 * U by
    have h1 : (1 : ℝ) ≤ (e.k : ℝ) ^ 100 := one_le_pow₀ e.one_le_k
    exact h.ample.trans (le_mul_of_one_le_left (by linarith) h1))
  exact executed_obstruction hf hy (Tray.clean_realizes ..) (Finset.Subset.refl _) hm.mat
    (Tray.clean_bound f.valid hm hy) hback h3

lemma victory_amp (G : Strategy e.setup) (ha : e.ValidAmp F U) (hw : w.Valid)
    (h : w.GoodAmp F U) (hz : z.GoodAmp (w.P false) F U) : Victory G w z := by
  obtain ⟨u,h,hu,hloc⟩ := h
  obtain ⟨f,hf⟩ := Paths.exists_simulated hw h
  obtain ⟨y,x,M,grid,hy,hx,hb,hm,he,hg,hsep⟩ := hz
  refine ⟨u,y,f.dial M.val, fun hd => ?_⟩
  let v : e.Tray := ⟨z.label,z.atPlace refHom y⟩
  let X : e.Points := fun i b => grid b (i b)
  have hq : e.quota ≤ U := e.quota_le_goodPrec.trans ha.ample
  have hell : e.ℓ ≤ U := (e.ell_le_cap.trans (by
    unfold cap quota
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.one_le_k (by decide)) e.ell_pos.le)).trans hq
  have hl : Lattice U X :=
    ⟨grid, fun b => ⟨e.ell_pos.le.trans hell,
      fun j => (hg b j).trans (Real.exp_le_exp.mpr hell), hsep b⟩, rfl⟩
  have hr : v.Realizes (w.P false) M.val X (-100 * F) :=
    ⟨x,hx,hb, fun i => funext (he i)⟩
  have hv (i) : VecSmall e.cap (v.η i) := VecSmall.mono (hy i) e.ell_le_cap
  exact amplify_obstruction ha hf hloc hm hl hr
    (Machine.Small.opBound ⟨hv,f.dial_cap hm.mat,hu⟩ hq) hd

end OAI.NumberTheory.Transcendence.Mobile.Layout

end
end
end
