import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositivePivot

/-! The last relation after elimination of the two quadratic constraints.
Only the mixed corner at rank eight changes the leading coefficient. The change
is from 1 to 1−λ, a unit by the nonsingular parameter hypothesis. -/

noncomputable section
namespace Dwork.FKM
namespace Pivot

variable {p : ℕ} [Fact p.Prime] {large : Bool} {v w : Idx} {P : EndW p}

/-- A lower term with room to multiply by a scalar of weight d. -/
private def Margin (large : Bool) (v : Idx) (d : ℕ) (f : W p) : Prop :=
  ∀ c : ℂ_[p], ‖c‖ ≤ rad p ^ d → Lower (S5 large) 5 v (c • f)

variable {d : ℕ} {f g : W p}

private lemma Margin.proj (hP : Proj (S5 large) P) (hw : S5 large w)
    (hd : deg w + d ≤ deg v) (hk : w 5 < v 5) :
    Margin large v d (P (mk w)) := by
  rw [hP.on w hw]
  exact fun _ hc => term d hc hw hd (Or.inr hk)

private lemma Margin.sub (hf : Margin large v d f) (hg : Margin large v d g) :
    Margin large v d (f-g) := by
  intro c hc
  rw [smul_sub]
  exact .sub (hf c hc) (hg c hc)

private lemma Margin.smul (m : ℕ) {b : ℂ_[p]} (hb : ‖b‖ ≤ rad p ^ m)
    (hf : Margin large v (d+m) f) : Margin large v d (b • f) := by
  intro c hc
  rw [smul_smul]
  apply hf
  rw [norm_mul, pow_add]
  exact mul_le_mul hc hb (norm_nonneg _) (pow_nonneg (rad_pos _).le _)

private lemma Margin.lead (hf : Margin large v 0 f) : Lower (S5 large) 5 v f := by
  simpa only [one_smul] using hf 1 (by rw [norm_one, pow_zero])

private lemma plus5 (hw : S5 large w) : S5 large (w + oneAt 5) := by
  simpa [S5,S4,S3,S2,S1,S0,oneAt] using hw

private lemma plus3 (hw : S5 large w) (h3 : w 3 = 0) : S5 large (w + oneAt 3) := by
  simp [S5,S4,S3,S2,S1,S0,oneAt,h3] at hw ⊢
  exact hw

private lemma plus4 (hw : S5 true w) (h4 : w 4 = 0) : S5 true (w + oneAt 4) := by
  simp [S5,S4,S3,S2,S1,S0,oneAt,h4] at hw ⊢
  exact hw

private lemma margin_R1 (hp : 101 < p) {a : ℂ_[p]} (ha : ‖a‖ ≤ rad p ^ 2)
    (hP : Proj (S5 large) P) (hx : ∀ f, P (dxe false f) = 0) (h₁ : ∀ f, P (R1 a f) = 0)
    (hw : S5 large w) (h3 : w 3 = 0) (hd : deg w + 2 + d ≤ deg v) (hk : w 5 + 1 < v 5) :
    Margin large v d (P (mk (w + oneAt 3 + oneAt 3))) := by
  rw [proj_R1 hx h₁]
  have h3' := plus3 hw h3
  refine Margin.sub (Margin.sub (Margin.smul 2 ha (.proj hP hw ?_ ?_))
    (.proj hP (plus5 h3') ?_ ?_))
    (Margin.smul 1 (by simpa only [pow_one] using norm_cx hp false (w + oneAt 3))
      (.proj hP h3' ?_ ?_))
  · omega
  · omega
  · simp only [deg_add]; omega
  · simpa [oneAt] using hk
  · simp only [deg_add]; omega
  · simp [oneAt]; omega

private lemma margin_R2 (hp : 101 < p) {b : ℂ_[p]} (hb : ‖b‖ ≤ rad p ^ 2)
    (hP : Proj (S5 true) P) (hy : ∀ f, P (dye true false f) = 0)
    (h₂ : ∀ f, P (R2 true b f) = 0)
    (hw : S5 true w) (h4 : w 4 = 0) (hd : deg w + 2 + d ≤ deg v) (hk : w 5 + 1 < v 5) :
    Margin true v d (P (mk (w + oneAt 4 + oneAt 4))) := by
  rw [proj_R2 hy h₂]
  have h4' := plus4 hw h4
  refine Margin.sub (Margin.sub (Margin.smul 2 hb (.proj hP hw ?_ ?_))
    (.proj hP (plus5 h4') ?_ ?_))
    (Margin.smul 1 (by simpa only [pow_one] using norm_cy hp true false (w + oneAt 4))
      (.proj hP h4' ?_ ?_))
  · omega
  · omega
  · simp only [deg_add]; omega
  · simpa [oneAt] using hk
  · simp only [deg_add]; omega
  · simp [oneAt]; omega

private lemma peel (hw : S5 large w) (j : Fin 6) (hj : w j = 1) :
    ∃ u : Idx, S5 large u ∧ u j = 0 ∧ w = u + oneAt j := by
  let u := w - oneAt j
  have h : w = u + oneAt j := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [u, oneAt, hj]
    · simp [u, oneAt, hi]
  refine ⟨u, ?_, by simp [u,oneAt,hj], h⟩
  unfold S5 S4 S3 S2 S1 S0 at hw ⊢
  rw [h] at hw
  simp only [Pi.add_apply] at hw
  simp only [true_and] at hw ⊢
  omega

private lemma margin_uv_corner (hp : 101 < p) {a b : ℂ_[p]}
    (ha : ‖a‖ ≤ rad p ^ 2) (hb : ‖b‖ ≤ rad p ^ 2) (hP : Proj (S5 true) P)
    (hx : ∀ f, P (dxe false f) = 0) (hy : ∀ f, P (dye true false f) = 0)
    (h₁ : ∀ f, P (R1 a f) = 0) (h₂ : ∀ f, P (R2 true b f) = 0)
    (hw : S5 true w) (h3 : w 3 = 0) (h4 : w 4 = 0) :
    let u := w + oneAt 3 + oneAt 4
    let top := u + oneAt 5 + oneAt 5
    Lower (S5 true) 5 top (P (mk (u + oneAt 4 + oneAt 3)) - mk top) := by
  dsimp only
  let u := w + oneAt 3 + oneAt 4
  let top := u + oneAt 5 + oneAt 5
  have hw3 := plus3 hw h3
  have hw4 : (w + oneAt 3) 4 = 0 := by simp [oneAt,h4]
  have hnorm : S5 true top := plus5 (plus5 (plus4 hw3 hw4))
  have hj : w + oneAt 3 + oneAt 4 + oneAt 4 + oneAt 3 =
      w + oneAt 4 + oneAt 4 + oneAt 3 + oneAt 3 := by abel
  have hmid : w + oneAt 4 + oneAt 4 + oneAt 3 + oneAt 5 =
      w + oneAt 3 + oneAt 5 + oneAt 4 + oneAt 4 := by abel
  have hlo : w + oneAt 4 + oneAt 4 + oneAt 3 = w + oneAt 3 + oneAt 4 + oneAt 4 := by abel
  have htop : w + oneAt 3 + oneAt 5 + oneAt 4 + oneAt 5 = top := by unfold top u; abel
  rw [hj, proj_R1 hx h₁, hmid, hlo, proj_R2 hy h₂ (w + oneAt 3 + oneAt 5),
    htop, hP.on top hnorm]
  rw [show ∀ A B C D E : W p, A - (B - C - D) - E - C = A - B + D - E from
    fun _ _ _ _ _ => by abel]
  refine Lower.sub (Lower.add (Lower.sub ?_ ?_) ?_) ?_
  · exact margin_R2 hp hb hP hy h₂ hw h4 (by simp [deg_add])
      (by simp [oneAt]) a ha
  · refine Margin.proj (d := 2) hP (plus5 hw3) ?_ ?_ b hb
    · simp [deg_add]
    · simp [oneAt]
  · refine Margin.proj (d := 1) hP (plus4 (plus5 hw3) ?_) ?_ ?_ _ ?_
    · simp [oneAt,h4]
    · simp [deg_add]
    · simp [oneAt]
    · simpa only [pow_one] using norm_cy hp true false (w + oneAt 3 + oneAt 5 + oneAt 4)
  · refine margin_R2 (d := 1) hp hb hP hy h₂ hw3 hw4 ?_ ?_ _ ?_
    · simp [deg_add]
    · simp [oneAt]
    · simpa only [pow_one] using norm_cx hp false (w + oneAt 3 + oneAt 4 + oneAt 4)

private lemma margin_uv (hp : 101 < p) {a b : ℂ_[p]}
    (ha : ‖a‖ ≤ rad p ^ 2) (hb : ‖b‖ ≤ rad p ^ 2) (hP : Proj (S5 true) P)
    (hx : ∀ f, P (dxe false f) = 0) (hy : ∀ f, P (dye true false f) = 0)
    (h₁ : ∀ f, P (R1 a f) = 0) (h₂ : ∀ f, P (R2 true b f) = 0)
    (hv : S5 true v) :
    Lower (S5 true) 5 (v + oneAt 5 + oneAt 5) (P (mk (v + oneAt 4 + oneAt 3)) -
      (if v 3 = 1 ∧ v 4 = 1 then (1:ℂ_[p]) else 0) • mk (v + oneAt 5 + oneAt 5)) := by
  have h₃ := hv.1.2
  have h₄ : v 4 < 2 := hv.2
  by_cases h3 : v 3 = 1
  · obtain ⟨u,hu,hu3,rfl⟩ := peel hv 3 h3
    by_cases h4 : u 4 = 1
    · have h4' : (u + oneAt 3) 4 = 1 := by simp [oneAt,h4]
      rw [ite_eq_left ⟨h3,h4'⟩, one_smul]
      obtain ⟨w,hw,hw4,rfl⟩ := peel hu 4 h4
      have hw3 : w 3 = 0 := by simpa [oneAt] using hu3
      rw [add_right_comm w (oneAt 4) (oneAt 3)]
      exact margin_uv_corner hp ha hb hP hx hy h₁ h₂ hw hw3 hw4
    · have h4' : (u + oneAt 3) 4 ≠ 1 := by simpa [oneAt] using h4
      have hu4 : u 4 < 2 := hu.2
      rw [ite_eq_right (fun h => h4' h.2), zero_smul, sub_zero]
      rw [add_right_comm u (oneAt 3) (oneAt 4)]
      refine Margin.lead (margin_R1 hp ha hP hx h₁ (plus4 hu (by omega))
        (by simp [oneAt,hu3]) ?_ ?_)
      · simp [deg_add]
      · simp [oneAt]
  · rw [ite_eq_right (fun h => h3 h.1), zero_smul, sub_zero]
    have h3' : v 3 = 0 := by omega
    by_cases h4 : v 4 = 1
    · obtain ⟨u,hu,hu4,rfl⟩ := peel hv 4 h4
      have hu3 : u 3 = 0 := by simpa [oneAt] using h3'
      rw [show u + oneAt 4 + oneAt 4 + oneAt 3 = u + oneAt 3 + oneAt 4 + oneAt 4 by abel]
      refine Margin.lead (margin_R2 hp hb hP hy h₂ (plus3 hu hu3)
        (by simp [oneAt,hu4]) ?_ ?_)
      · simp [deg_add]
      · simp [oneAt]
    · refine Margin.lead (Margin.proj hP (plus3 (plus4 hv (by omega)) (by simp [oneAt,h3']))
        ?_ ?_)
      · simp [deg_add]
      · simp [oneAt]

private lemma margin_u (hp : 101 < p) {a : ℂ_[p]} (ha : ‖a‖ ≤ rad p ^ 2)
    (hP : Proj (S5 false) P) (hx : ∀ f, P (dxe false f) = 0)
    (h₁ : ∀ f, P (R1 a f) = 0) (hv : S5 false v) :
    Margin false (v + oneAt 5 + oneAt 5 + oneAt 5) 2 (P (mk (v + oneAt 3))) := by
  by_cases h3 : v 3 = 1
  · obtain ⟨u,hu,hu3,rfl⟩ := peel hv 3 h3
    exact margin_R1 hp ha hP hx h₁ hu hu3 (by simp [deg_add]) (by simp [oneAt])
  · have h₃ := hv.1.2
    exact Margin.proj hP (plus3 hv (by omega)) (by simp [deg_add]) (by simp [oneAt]; omega)

private lemma final_big (hp : 101 < p) {a b l : ℂ_[p]}
    (ha : ‖a‖ ≤ rad p ^ 2) (hb : ‖b‖ ≤ rad p ^ 2) (hl : ‖l‖ = 1)
    (hP : Proj (S5 true) P)
    (hx : ∀ f, P (dxe false f) = 0) (hy : ∀ f, P (dye true false f) = 0)
    (hz : ∀ f, P (dz f) = 0) (h₁ : ∀ f, P (R1 a f) = 0) (h₂ : ∀ f, P (R2 true b f) = 0)
    (hv : S5 true v) :
    Lower (S5 true) 5 (v + Pi.single 5 2)
      (P (R3 true l (mk v)) -
        (1 - l * (if v 3 = 1 ∧ v 4 = 1 then 1 else 0)) • mk (v + Pi.single 5 2)) := by
  have he := margin_uv hp ha hb hP hx hy h₁ h₂ hv
  have h5 := plus5 hv
  have h55 := plus5 h5
  rw [twoAt, R3_mk_big, map_sub, map_smul, proj_z hz, hP.on _ h55, hP.on _ h5]
  rw [show ∀ (d : ℂ_[p]) (A B C : W p), A + B - l • C - (1-l*d) • A =
       B - l • (C - d • A) from fun _ _ _ _ => by module]
  exact .sub (linear (norm_cz hp _) h5 (by simp [deg_add])) (scale hl.le he)

private lemma final_small (hp : 101 < p) {a l : ℂ_[p]} (ha : ‖a‖ ≤ rad p ^ 2)
    (hl : ‖l‖ ≤ rad p ^ 2) (hP : Proj (S5 false) P)
    (hx : ∀ f, P (dxe false f) = 0) (hy : ∀ f, P (dye false false f) = 0)
    (hz : ∀ f, P (dz f) = 0) (h₁ : ∀ f, P (R1 a f) = 0) (hv : S5 false v) :
    Lower (S5 false) 5 (v + Pi.single 5 3)
      (P (R3 false l (mk v)) - mk (v + Pi.single 5 3)) := by
  have h5 := plus5 hv
  have h55 := plus5 h5
  have h555 := plus5 h55
  rw [threeAt, R3_mk_small, map_sub, proj_y_small hy, map_smul]
  rw [add_right_comm (v + oneAt 5) (oneAt 2) (oneAt 5), proj_z hz, proj_z hz,
    hP.on _ h555, hP.on _ h55, hP.on _ h5, smul_add, smul_smul]
  rw [show ∀ A B C D E : W p, A + B + (C+D) - E - A = B+C+D-E from
    fun _ _ _ _ _ => by abel]
  refine Lower.sub (.add (.add (linear (norm_cz hp _) h55 ?_) (linear (norm_cy hp _ _ _) h55 ?_))
    (short 2 (by decide) ?_ h5 ?_)) (margin_u hp ha hP hx h₁ hv l hl)
  · simp [deg_add]
  · simp [deg_add]
  · rw [norm_mul, sq]
    exact mul_le_mul (norm_cy hp _ _ _) (norm_cz hp _) (norm_nonneg _) (rad_pos _).le
  · simp [deg_add]

end Pivot
open Pivot

variable {p : ℕ} [Fact p.Prime] {τ : Type} {T : τ → ℂ_[p]} {large : Bool} {P : τ → EndW p}

theorem pivot_R3 (hp : 101 < p) (A : Params large T) (hP : ∀ t, Proj (S5 large) (P t))
    (hx : ∀ t f, P t (dxe false f) = 0)
    (hy : ∀ t f, P t (dye large false f) = 0)
    (hz : ∀ t f, P t (dz f) = 0)
    (h1 : ∀ t f, P t (R1 (A.a t) f) = 0)
    (h2 : ∀ t f, P t (R2 large (A.b t) f) = 0) :
    UniformPivot (S5 large) 5 (if large then 2 else 3) (fun t => (P t).comp (R3 large (A.l t))) := by
  intro v hv
  cases large
  · refine ⟨1, norm_one, fun t => ?_⟩
    rw [one_smul]
    exact final_small hp (A.ha t) (A.hl t) (hP t) (hx t) (hy t) (hz t) (h1 t) hv
  · obtain ⟨c,hc,hc',hcA⟩ := A.big rfl
    refine ⟨1 - c * (if v 3 = 1 ∧ v 4 = 1 then 1 else 0), ?_, fun t => ?_⟩
    · split <;> simp [hc']
    · rw [← hcA t]
      exact final_big hp (A.ha t) (A.hb t) (by rw [hcA]; exact hc)
        (hP t) (hx t) (hy t) (hz t) (h1 t) (h2 t) hv

end Dwork.FKM
