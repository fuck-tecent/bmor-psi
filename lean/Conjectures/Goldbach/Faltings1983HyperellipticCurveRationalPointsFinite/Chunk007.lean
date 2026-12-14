import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk006

-- FaltQuadraticHeight
section
open Filter
open scoped Topology
namespace DotFaltDuplication
variable {X : Type*}
noncomputable def normalized (T : X → X) (h : X → ℝ) (x : X) (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ n * h ((T^[n]) x)
theorem step_dist (T : X → X) (h : X → ℝ) {D : ℝ}
    (hD : ∀ z, |h (T z) - 4 * h z| ≤ D) (x : X) (n : ℕ) :
    dist (normalized T h x n) (normalized T h x (n + 1)) ≤
      (D / 4) * (1 / 4 : ℝ) ^ n := by
  rw [dist_comm, Real.dist_eq, normalized, normalized, pow_succ,
    Function.iterate_succ_apply']
  have e : (1 / 4 : ℝ) ^ n * (1 / 4) * h (T ((T^[n]) x)) -
      (1 / 4 : ℝ) ^ n * h ((T^[n]) x) =
      ((1 / 4 : ℝ) ^ n * (1 / 4)) * (h (T ((T^[n]) x)) - 4 * h ((T^[n]) x)) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) ^ n * (1 / 4))]
  calc
    _ ≤ ((1 / 4 : ℝ) ^ n * (1 / 4)) * D :=
      mul_le_mul_of_nonneg_left (hD _) (by positivity)
    _ = _ := by ring
theorem exists_unique_scaling_height (T : X → X) (h : X → ℝ) {D : ℝ}
    (hD : ∀ z, |h (T z) - 4 * h z| ≤ D) :
    ∃ H : X → ℝ,
      (∀ x, H (T x) = 4 * H x) ∧
      (∀ x n, |normalized T h x n - H x| ≤ D / 3 * (1 / 4 : ℝ) ^ n) ∧
      (∀ K : X → ℝ, (∀ x, K (T x) = 4 * K x) →
        (∃ B : ℝ, ∀ x, |h x - K x| ≤ B) → K = H) := by
  have hex (x : X) : ∃ L : ℝ, Tendsto (normalized T h x) atTop (𝓝 L) :=
    cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1 / 4 : ℝ) (D / 4) (by norm_num) (step_dist T h hD x))
  choose H hH using hex
  have hnorm (x : X) (n : ℕ) :
      normalized T h (T x) n = 4 * normalized T h x (n + 1) := by
    simp only [normalized, Function.iterate_succ_apply, pow_succ]
    ring
  have Hscale (x : X) : H (T x) = 4 * H x := by
    have hs : Tendsto (fun n : ℕ => normalized T h x (n + 1)) atTop (𝓝 (H x)) :=
      (Filter.tendsto_add_atTop_iff_nat 1).2 (hH x)
    have ht := hs.const_mul (4 : ℝ)
    exact tendsto_nhds_unique (hH (T x)) (by simpa only [← hnorm] using ht)
  refine ⟨H, Hscale, ?_, ?_⟩
  · intro x n
    have hb := dist_le_of_le_geometric_of_tendsto (1 / 4 : ℝ) (D / 4) (by norm_num)
      (step_dist T h hD x) (hH x) n
    rw [Real.dist_eq] at hb
    calc
      _ ≤ (D / 4) * (1 / 4 : ℝ)^n / (1 - 1 / 4) := hb
      _ = _ := by ring
  · intro K hK hbound
    obtain ⟨B, hB⟩ := hbound
    funext x
    have hkiter (n : ℕ) : K ((T^[n]) x) = (4 : ℝ)^n * K x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', hK, ih, pow_succ]
        ring
    have hknorm (n : ℕ) : normalized T K x n = K x := by
      rw [normalized, hkiter, ← mul_assoc, ← mul_pow, show (1 / 4 : ℝ) * 4 = 1 by norm_num]
      simp
    have hdist (n : ℕ) : |normalized T h x n - K x| ≤ (1 / 4 : ℝ)^n * B := by
      rw [← hknorm n, normalized, normalized, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ)^n)]
      exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
    have lim_zero :
        Tendsto (fun n : ℕ => (1 / 4 : ℝ)^n * B) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1)).mul_const B
    have hdlim : Tendsto (fun n => |normalized T h x n - K x|) atTop
        (𝓝 |H x - K x|) := ( (hH x).sub_const (K x)).abs
    exact (sub_eq_zero.mp (abs_eq_zero.mp
      (le_antisymm (le_of_tendsto_of_tendsto' hdlim lim_zero hdist) (abs_nonneg _)))).symm
theorem transfer_upper_bound {Y : Type*} (T : X → X) (h : X → ℝ) {D : ℝ}
    (hD : ∀ z, |h (T z) - 4 * h z| ≤ D) (j : Y → X) (hx : Y → ℝ)
    {m B : ℝ} (hm : 0 ≤ m) (hcmp : ∀ p, hx p ≤ m * h (j p) + B) :
    ∃ H : X → ℝ, (∀ x, H (T x) = 4 * H x) ∧
      (∀ p, hx p ≤ m * H (j p) + (B + m * (D / 3))) := by
  obtain ⟨H, hs, hb, _⟩ := exists_unique_scaling_height T h hD
  refine ⟨H, hs, fun p => (hcmp p).trans ?_⟩
  have e := (abs_le.mp (hb (j p) 0)).2
  simp [normalized] at e
  have e' : h (j p) ≤ H (j p) + D / 3 := e.trans_eq (add_comm _ _)
  calc
    _ ≤ m * (H (j p) + D / 3) + B :=
      by linarith [mul_le_mul_of_nonneg_left e' hm]
    _ = _ := by ring
section Polarization
variable [AddCommGroup X]
noncomputable def defect (h : X → ℝ) (x y : X) : ℝ :=
  h (x + y) + h (x - y) - 2 * h x - 2 * h y
theorem exists_quadratic_correction (h : X → ℝ) {D E : ℝ}
    (hd : ∀ z, |h (z + z) - 4 * h z| ≤ D)
    (hp : ∀ x y, |defect h x y| ≤ E) :
    ∃ H : X → ℝ, (∀ x, H (x + x) = 4 * H x) ∧
      (∀ x, |h x - H x| ≤ D / 3) ∧ (∀ x y, defect H x y = 0) := by
  obtain ⟨H, hs, ht, _⟩ := exists_unique_scaling_height (fun z => z + z) h hd
  have hb (x : X) : |h x - H x| ≤ D / 3 := by simpa [normalized] using ht x 0
  let T : X × X → X × X := fun p => (p.1 + p.1, p.2 + p.2)
  let K : X × X → ℝ := fun p => defect H p.1 p.2
  have hK (p : X × X) : K (T p) = 4 * K p := by
    change defect H (p.1 + p.1) (p.2 + p.2) = 4 * defect H p.1 p.2
    unfold defect
    rw [show (p.1 + p.1) + (p.2 + p.2) = (p.1 + p.2) + (p.1 + p.2) by abel,
      show (p.1 + p.1) - (p.2 + p.2) = (p.1 - p.2) + (p.1 - p.2) by abel,
      hs, hs, hs, hs]
    ring
  have hbound (p : X × X) : |(0 : ℝ) - K p| ≤ E + 6 * (D / 3) := by
    have a := abs_le.mp (hb (p.1 + p.2))
    have b := abs_le.mp (hb (p.1 - p.2))
    have c := abs_le.mp (hb p.1)
    have d := abs_le.mp (hb p.2)
    have e := abs_le.mp (hp p.1 p.2)
    change |(0 : ℝ) - defect H p.1 p.2| ≤ _
    unfold defect at e ⊢
    exact abs_le.mpr ⟨by linarith [a.1,b.1,c.2,d.2,e.2],
      by linarith [a.2,b.2,c.1,d.1,e.1]⟩
  obtain ⟨L, _, _, hu⟩ := exists_unique_scaling_height T (fun _ => (0 : ℝ))
    (D := 0) (by intro z; simp)
  have hKL := hu K hK ⟨_, hbound⟩
  have hzL := hu (fun _ => 0) (by intro z; simp) ⟨0, by intro z; simp⟩
  refine ⟨H, hs, hb, fun x y => ?_⟩
  exact congrFun (hKL.trans hzL.symm) (x, y)
noncomputable def polar (H : X → ℝ) (x y : X) : ℝ :=
  (H (x + y) - H (x - y)) / 4
private theorem even_of_defect {H : X → ℝ} (h0 : H 0 = 0)
    (hp : ∀ x y, defect H x y = 0) (x : X) : H (-x) = H x := by
  have he := hp 0 x
  simp only [defect, zero_add, zero_sub, h0] at he
  linarith
private theorem polar_jensen {H : X → ℝ} (hp : ∀ x y, defect H x y = 0)
    (x z y : X) : polar H (x + z) y + polar H (x - z) y = 2 * polar H x y := by
  have a := hp (x + y) z
  have b := hp (x - y) z
  unfold defect at a b
  rw [show (x + y) + z = (x + z) + y by abel,
    show (x + y) - z = (x - z) + y by abel] at a
  rw [show (x - y) + z = (x + z) - y by abel,
    show (x - y) - z = (x - z) - y by abel] at b
  unfold polar
  linarith
private theorem polar_neg {H : X → ℝ} (he : ∀ x, H (-x) = H x) (x y : X) :
    polar H (-x) y = -polar H x y := by
  unfold polar
  rw [show -x + y = -(x - y) by abel, show -x - y = -(x + y) by abel, he, he]
  ring
private theorem polar_add {H : X → ℝ} (he : ∀ x, H (-x) = H x)
    (hp : ∀ x y, defect H x y = 0) (x z y : X) :
    polar H (x + z) y = polar H x y + polar H z y := by
  have a := polar_jensen hp x z y
  have b := polar_jensen hp z x y
  rw [add_comm z x, show z - x = -(x - z) by abel, polar_neg he] at b
  linarith
private theorem polar_comm {H : X → ℝ} (he : ∀ x, H (-x) = H x) (x y : X) :
    polar H x y = polar H y x := by
  unfold polar
  rw [add_comm x y, show y - x = -(x - y) by abel, he]
theorem exists_polarization {H : X → ℝ}
    (hs : ∀ x, H (x + x) = 4 * H x) (hp : ∀ x y, defect H x y = 0) :
    ∃ b : X →+ X →+ ℝ, (∀ x y, b x y = b y x) ∧ (∀ x, b x x = H x) := by
  have h0 : H 0 = 0 := by
    have hh := hs 0
    simp at hh
    linarith
  have he := even_of_defect h0 hp
  let b : X →+ X →+ ℝ :=
    { toFun := fun x =>
        { toFun := polar H x
          map_zero' := by simp [polar]
          map_add' := by
            intro y z
            rw [polar_comm he x (y + z), polar_add he hp, polar_comm he y x, polar_comm he z x] }
      map_zero' := by
        ext y
        change polar H 0 y = 0
        simp [polar, he]
      map_add' := by
        intro x z
        ext y
        exact polar_add he hp x z y }
  refine ⟨b, polar_comm he, fun x => ?_⟩
  change polar H x x = H x
  simp only [polar, hs, sub_self, h0, sub_zero]
  ring
theorem exists_canonical_pairing (h : X → ℝ) {E : ℝ}
    (hp : ∀ x y, |defect h x y| ≤ E) :
    ∃ b : X →+ X →+ ℝ, (∀ x y, b x y = b y x) ∧
      (∀ x, |h x - b x x| ≤ (E + |h 0|) / 3) := by
  have hd (x : X) : |h (x + x) - 4 * h x| ≤ E + |h 0| := by
    have hpx := abs_le.mp (hp x x)
    simp only [defect, sub_self] at hpx
    exact abs_le.mpr ⟨by linarith [hpx.1, le_abs_self (h 0)],
      by linarith [hpx.2, neg_le_abs (h 0)]⟩
  obtain ⟨H, hs, hb, hq⟩ := exists_quadratic_correction h hd hp
  obtain ⟨b, hcomm, hdiag⟩ := exists_polarization hs hq
  exact ⟨b, hcomm, fun x => by rw [hdiag]; exact hb x⟩
theorem pairing_of_mixed_defect (h : X → ℝ) {C J : ℝ}
    (hC : ∀ x y, |h (x + y) + h (x - y) - 2 * h x - h y - h (-y)| ≤ C)
    (hJ : ∀ y, |h (-y) - h y| ≤ J) :
    ∃ b : X →+ X →+ ℝ, (∀ x y, b x y = b y x) ∧
      (∀ x, |h x - b x x| ≤ (C + J + |h 0|) / 3) := by
  apply exists_canonical_pairing h
  intro x y
  obtain ⟨ha, hb⟩ := abs_le.mp (hC x y)
  obtain ⟨hc, hd⟩ := abs_le.mp (hJ y)
  unfold defect
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end Polarization
end DotFaltDuplication
end

-- FaltGraphHeightHomogenizationDraft
section
namespace DotFaltGraphHomogenize
open DotFaltDuplication
variable {G : Type*} [AddCommGroup G]
private theorem scaled_bounded_zero {X : Type*} (T : X → X) (h : X → ℝ)
    (hscale : ∀ x, h (T x) = 4*h x)
    (C : ℝ) (hC : ∀ x, |h x| ≤ C) : h = 0 := by
  obtain ⟨H,_,_,hu⟩ := exists_unique_scaling_height T (fun _ => (0:ℝ))
    (D := 0) (by intro; simp)
  have h₁ := hu h hscale ⟨C,fun x => by simpa only [zero_sub,abs_neg] using hC x⟩
  have h₂ := hu (fun _ => 0) (by intro; simp) ⟨0,by intro; simp⟩
  exact h₁.trans h₂.symm
theorem biadditive_of_uniform_graph_defect (k : G → G → ℝ) {C : ℝ}
    (hsym : ∀ x y, k x y = k y x)
    (hadd : ∀ x y z, |k (x+y) z-k x z-k y z| ≤ C) :
    ∃ b : G →+ G →+ ℝ, (∀ x y, b x y = b y x) ∧
      ∀ x y, |k x y-b x y| ≤ C := by
  let T : G × G → G × G := fun p => (p.1+p.1,p.2+p.2)
  let h : G × G → ℝ := fun p => k p.1 p.2
  have hstep (p : G × G) : |h (T p)-4*h p| ≤ 3*C := by
    change |k (p.1+p.1) (p.2+p.2)-4*k p.1 p.2| ≤ _
    have h₁ := abs_le.mp (hadd p.1 p.1 (p.2+p.2))
    have h₂ := abs_le.mp (hadd p.2 p.2 p.1)
    rw [hsym (p.2+p.2) p.1, hsym p.2 p.1] at h₂
    exact abs_le.mpr ⟨by linarith [h₁.1,h₂.1],by linarith [h₁.2,h₂.2]⟩
  obtain ⟨H,hscale,hclose,hu⟩ := exists_unique_scaling_height T h hstep
  have hc : ∀ x y, |k x y-H (x,y)| ≤ C := by
    intro x y
    have hb := hclose (x,y) 0
    rw [show 3*C/3=C by ring, pow_zero, mul_one] at hb
    simpa [h,normalized] using hb
  have hswap : ∀ x y, H (x,y) = H (y,x) := by
    let H' : G × G → ℝ := fun p => H (p.2,p.1)
    have hh : H'=H := hu H' (fun p => hscale (p.2,p.1))
      ⟨C,fun p => by simpa only [h,H',hsym p.1 p.2] using hc p.2 p.1⟩
    exact fun x y => (congrFun hh (x,y)).symm
  let D : G × G × G → ℝ := fun p => H (p.1+p.2.1,p.2.2)-H (p.1,p.2.2)-H (p.2.1,p.2.2)
  let T₃ : G × G × G → G × G × G := fun p =>
    (p.1+p.1,p.2.1+p.2.1,p.2.2+p.2.2)
  have hDscale (p : G × G × G) : D (T₃ p)=4*D p := by
    dsimp [D,T₃]
    rw [show (p.1+p.1)+(p.2.1+p.2.1) = (p.1+p.2.1)+(p.1+p.2.1) by abel]
    have h₁ := hscale (p.1+p.2.1,p.2.2)
    have h₂ := hscale (p.1,p.2.2)
    have h₃ := hscale (p.2.1,p.2.2)
    dsimp [T] at h₁ h₂ h₃
    rw [h₁,h₂,h₃]
    ring
  have hDclose (p : G × G × G) : |D p| ≤ 4*C := by
    have h₁ := abs_le.mp (hc (p.1+p.2.1) p.2.2)
    have h₂ := abs_le.mp (hc p.1 p.2.2)
    have h₃ := abs_le.mp (hc p.2.1 p.2.2)
    have h₄ := abs_le.mp (hadd p.1 p.2.1 p.2.2)
    dsimp [D]
    exact abs_le.mpr ⟨by linarith [h₁.2,h₂.1,h₃.1,h₄.1],
      by linarith [h₁.1,h₂.2,h₃.2,h₄.2]⟩
  have hd₀ := scaled_bounded_zero T₃ D hDscale (4*C) hDclose
  have hA (x y z : G) : H (x+y,z)=H (x,z)+H (y,z) := by
    have he := congrFun hd₀ (x,y,z)
    change H (x+y,z)-H (x,z)-H (y,z)=0 at he
    linarith
  have hzero (z : G) : H (0,z)=0 := by
    have he := hA 0 0 z
    rw [zero_add] at he
    linarith
  let b : G →+ G →+ ℝ :=
    { toFun := fun x =>
        { toFun := fun y => H (x,y)
          map_zero' := (hswap x 0).trans (hzero x)
          map_add' := fun y z => by rw [hswap x (y+z),hA,hswap y x,hswap z x] }
      map_zero' := by ext z; exact hzero z
      map_add' := by intro x y; ext z; exact hA x y z }
  exact ⟨b,hswap,hc⟩
end DotFaltGraphHomogenize
end

-- FaltDisjointPrincipalPairing
section
namespace DotFaltGraphHomogenize
variable {D G : Type*} [AddCommGroup D] [AddCommGroup G]
theorem pairing_of_disjoint_principal_control (cls : D →+ G)
    (small admissible : D → Prop) (disj : D → D → Prop)
    (raw : D →+ D →+ ℝ) (C : ℝ) (hC : 0≤C)
    (hsym : ∀ A B, raw A B=raw B A)
    (hdsym : ∀ A B, disj A B → disj B A)
    (hdsum : ∀ A B Z, disj A Z → disj B Z → disj (A+B) Z)
    (hsmall : ∀ A, small A → admissible A)
    (hsum : ∀ A B, small A → small B → admissible (A+B))
    (hmove : ∀ x A B, ∃ P, small P ∧ cls P=x ∧ disj P A ∧ disj P B)
    (hp : ∀ A B Z, admissible A → admissible B → admissible Z →
      cls A=cls B → disj A Z → disj B Z → |raw A Z-raw B Z|≤C) :
    ∃ b : G →+ G →+ ℝ, (∀ x y,b x y=b y x) ∧
      ∀ A B, admissible A → admissible B → disj A B →
        |raw A B-b (cls A) (cls B)|≤12*C := by
  classical
  have hc (A B A' B' : D) (hA : admissible A) (hB : admissible B)
      (hA' : admissible A') (hB' : admissible B')
      (heA : cls A=cls A') (heB : cls B=cls B')
      (hAB : disj A B) (hAB' : disj A' B') :
      |raw A B-raw A' B'|≤3*C := by
    obtain ⟨Z,hZ,hZe,hZA,hZA'⟩ := hmove (cls B) A A'
    have h₁ := abs_le.mp (hp B Z A hB (hsmall _ hZ) hA hZe.symm (hdsym _ _ hAB) hZA)
    have h₂ := abs_le.mp (hp A A' Z hA hA' (hsmall _ hZ) heA (hdsym _ _ hZA) (hdsym _ _ hZA'))
    have h₃ := abs_le.mp (hp Z B' A' (hsmall _ hZ) hB' hA' (hZe.trans heB) hZA' (hdsym _ _ hAB'))
    rw [hsym B A,hsym Z A] at h₁
    rw [hsym Z A',hsym B' A'] at h₃
    exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1,h₃.1],by linarith only [h₁.2,h₂.2,h₃.2]⟩
  choose a ha hae ha₁ ha₂ using fun x => hmove x 0 0
  choose z hz hze hzd hz₂ using fun (x y : G) => hmove y (a x) (a x)
  let f : G → G → ℝ := fun x y => raw (a x) (z x y)
  let k : G → G → ℝ := fun x y => (f x y+f y x)/2
  have hsymK (x y : G) : k x y=k y x := by dsimp [k]; ring
  have hk (x y : G) (A B : D) (hA : admissible A) (hB : admissible B)
      (hAx : cls A=x) (hBy : cls B=y) (hAB : disj A B) : |k x y-raw A B|≤3*C := by
    have h₁ := abs_le.mp (hc (a x) (z x y) A B (hsmall _ (ha x)) (hsmall _ (hz x y)) hA hB
      ((hae x).trans hAx.symm) ((hze x y).trans hBy.symm) (hdsym _ _ (hzd x y)) hAB)
    have h₂ := abs_le.mp (hc (a y) (z y x) B A (hsmall _ (ha y)) (hsmall _ (hz y x)) hB hA
      ((hae y).trans hBy.symm) ((hze y x).trans hAx.symm) (hdsym _ _ (hzd y x)) (hdsym _ _ hAB))
    rw [hsym B A] at h₂
    dsimp only [f,k]
    exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1],by linarith only [h₁.2,h₂.2]⟩
  have hdef (x y w : G) : |k (x+y) w-k x w-k y w|≤9*C := by
    let Z := a w
    have hZ : admissible Z := hsmall _ (ha w)
    obtain ⟨A,hA,hAx,hAZ,_⟩ := hmove x Z Z
    obtain ⟨B,hB,hBy,hBZ,_⟩ := hmove y Z Z
    have h₁ := abs_le.mp (hk (x+y) w (A+B) Z (hsum A B hA hB) hZ
      (by rw [map_add,hAx,hBy]) (hae w) (hdsum A B Z hAZ hBZ))
    have h₂ := abs_le.mp (hk x w A Z (hsmall _ hA) hZ hAx (hae w) hAZ)
    have h₃ := abs_le.mp (hk y w B Z (hsmall _ hB) hZ hBy (hae w) hBZ)
    simp only [map_add,AddMonoidHom.add_apply] at h₁
    exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2,h₃.2],by linarith only [h₁.2,h₂.1,h₃.1]⟩
  obtain ⟨b,hb,hbk⟩ := biadditive_of_uniform_graph_defect k hsymK hdef
  refine ⟨b,hb,fun A B hA hB hAB => ?_⟩
  have h₁ := abs_le.mp (hk (cls A) (cls B) A B hA hB rfl rfl hAB)
  have h₂ := abs_le.mp (hbk (cls A) (cls B))
  exact abs_le.mpr ⟨by linarith only [h₁.2,h₂.1],by linarith only [h₁.1,h₂.2]⟩
end DotFaltGraphHomogenize
end

-- FaltExactJetCRT
section
open Polynomial
namespace DotFaltIncidence
theorem choose_exact_ideal_power_jets {R ι : Type*} [CommRing R] [Finite ι]
    (I : ι → Ideal R) (n : ι → ℕ) (hcop : Pairwise (Function.onFun IsCoprime I))
    (h : ∀ i, ∃ a : R, a ∈ I i^n i ∧ a ∉ I i^(n i+1)) :
    ∃ a : R, ∀ i, a ∈ I i^n i ∧ a ∉ I i^(n i+1) := by
  classical
  choose u hu using h
  let J (i : ι) := I i^(n i+1)
  have hcJ : Pairwise (Function.onFun IsCoprime J) := by
    intro i j hij
    change IsCoprime (I i^(n i+1)) (I j^(n j+1))
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.pow_sup_pow_eq_top (hcop hij).sup_eq
  obtain ⟨a,ha⟩ := Ideal.exists_forall_sub_mem_ideal hcJ u
  refine ⟨a,fun i => ⟨?_,?_⟩⟩
  · have hm : a-u i ∈ I i^n i := Ideal.pow_le_pow_right (Nat.le_succ _) (ha i)
    simpa only [sub_add_cancel] using (I i^n i).add_mem hm (hu i).1
  · intro hm
    exact (hu i).2 (by simpa only [sub_sub_cancel] using (I i^(n i+1)).sub_mem hm (ha i))
theorem section_modByMonic_preserves_jets {K R ι : Type*} [Field K] [CommRing R]
    (e : K[X] →+* R) (y : R) (A B q : K[X])
    (hq : q.Monic) (hq1 : q≠1)
    (I : ι → Ideal R) (n : ι → ℕ)
    (hQ : ∀ i, e q ∈ I i^(n i+1))
    (h : ∀ i, e A+e B*y ∈ I i^n i ∧ e A+e B*y ∉ I i^(n i+1)) :
    ∃ A' B' : K[X], A'.natDegree<q.natDegree ∧ B'.natDegree<q.natDegree ∧
      ∀ i, e A'+e B'*y ∈ I i^n i ∧ e A'+e B'*y ∉ I i^(n i+1) := by
  let A' := A %ₘ q
  let B' := B %ₘ q
  refine ⟨A',B',natDegree_modByMonic_lt A hq hq1,natDegree_modByMonic_lt B hq hq1,?_⟩
  have hA : A=A'+q*(A /ₘ q) := by simpa only [A',mul_comm] using (modByMonic_add_div A q).symm
  have hB : B=B'+q*(B /ₘ q) := by simpa only [B',mul_comm] using (modByMonic_add_div B q).symm
  have he : (e A+e B*y)-(e A'+e B'*y)=e q*(e (A /ₘ q)+e (B /ₘ q)*y) := by
    have ha := congrArg e hA
    have hb := congrArg e hB
    simp only [map_add,map_mul] at ha hb
    rw [ha,hb]
    ring
  intro i
  have hdiff : (e A+e B*y)-(e A'+e B'*y) ∈ I i^(n i+1) := by
    rw [he,mul_comm]
    exact (I i^(n i+1)).mul_mem_left _ (hQ i)
  have hdiff' := Ideal.pow_le_pow_right (Nat.le_succ (n i)) hdiff
  refine ⟨?_,?_⟩
  · simpa only [sub_sub_cancel] using (I i^n i).sub_mem (h i).1 hdiff'
  · intro hg
    exact (h i).2 (by simpa only [sub_add_cancel] using (I i^(n i+1)).add_mem hdiff hg)
end DotFaltIncidence
end

-- FaltPrescribedPoleFromAnnihilator
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [Field K]
noncomputable def sectionPoleWeight (g : ℕ) (A B : K[X]) : ℕ := by
  classical
  exact max (2*A.natDegree) (if B=0 then 0 else 2*B.natDegree+(2*g+1))
theorem section_add_annihilator_prescribe_pole (g n : ℕ) (q A B : K[X])
    (hq : q.Monic) (hA : A.natDegree<q.natDegree) (hB : B.natDegree<q.natDegree)
    (hn : 2*q.natDegree+(2*g+1)≤n) :
    ∃ A' B' : K[X], q∣A'-A ∧ q∣B'-B ∧ sectionPoleWeight g A' B'=n := by
  classical
  have add_degree (P : K[X]) (hp : P.natDegree<q.natDegree) (j : ℕ) :
      (P+q*X^j).natDegree=q.natDegree+j := by
    have he : (q*X^j).natDegree=q.natDegree+j := by
      rw [hq.natDegree_mul (monic_X_pow _),natDegree_X_pow]
    have hlt : P.natDegree<(q*X^j).natDegree := by rw [he]; omega
    exact (natDegree_add_eq_right_of_natDegree_lt hlt).trans he
  have add_dvd (P : K[X]) (j : ℕ) : q∣P+q*X^j-P := by
    rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨l,hl⟩ := h
    let j := l-q.natDegree
    have hj : q.natDegree+j=l := by dsimp [j]; omega
    refine ⟨A+q*X^j,B,add_dvd _ _,by simp,?_⟩
    rw [sectionPoleWeight,add_degree A hA,hj,max_eq_left]
    · omega
    · split <;> omega
  · obtain ⟨l,hl⟩ := h
    let j := l-(q.natDegree+g)
    have hj : 2*(q.natDegree+j)+(2*g+1)=n := by dsimp [j]; omega
    have hj₀ : 0<q.natDegree+j := by omega
    have hBn : B+q*X^j≠0 := by
      intro hz
      have hh := add_degree B hB j
      rw [hz,natDegree_zero] at hh
      omega
    refine ⟨A,B+q*X^j,by simp,add_dvd _ _,?_⟩
    rw [sectionPoleWeight,if_neg hBn,add_degree B hB,hj,max_eq_right]
    omega
end DotFaltIncidence
end

-- FaltInfinityNumeratorNormalization
section
open Polynomial
namespace DotFaltActualInfinityJet
variable {R : Type*} [CommRing R]
theorem weighted_monomial_with_inverse
    (g i j b : ℕ) (u ui v W : R) (hinv : u*ui = 1) (hcurve : v^2 = u*W)
    (h : 2*i+(2*g+1)*j ≤ b) :
    v^b * ui^i * (v*ui^(g+1))^j =
      v^(b-(2*i+(2*g+1)*j))*W^(i+(g+1)*j) := by
  let a := 2*i+(2*g+1)*j
  let n := i+(g+1)*j
  have hb : b = b-a+a := by dsimp [a]; omega
  have ha : a+j = 2*n := by dsimp [a,n]; ring
  have hx : ui^i*(ui^(g+1))^j = ui^n := by rw [← pow_mul, ← pow_add]
  have hv : v^a*v^j = (v^2)^n := by rw [← pow_add, ha, pow_mul]
  have hunit : u^n*ui^n = 1 := by rw [← mul_pow, hinv, one_pow]
  calc
    _ = v^(b-a)*((v^a*v^j)*(ui^i*(ui^(g+1))^j)) := by
      rw [show v^b = v^(b-a)*v^a from (congrArg (fun t : ℕ => v^t) hb).trans (pow_add _ _ _),
        mul_pow]
      ring
    _ = v^(b-a)*(W^n*(u^n*ui^n)) := by rw [hx,hv,hcurve,mul_pow]; ring
    _ = _ := by rw [hunit,mul_one]
theorem normalizedNumerator_eq_pole_cleared
    {I : Type*} (S : Finset I) (b g : ℕ) (α : I → R) (i j : I → ℕ)
    (U Ui V W : PowerSeries R) (hinv : U*Ui = 1)
    (hcurve : V^2 = U*W) (h : ∀ s ∈ S, 2*i s+(2*g+1)*j s ≤ b) :
    normalizedNumerator S b α i j g V W =
      V^b * ∑ s ∈ S, PowerSeries.C (α s) * Ui^(i s) * (V*Ui^(g+1))^(j s) := by
  unfold normalizedNumerator
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hm := weighted_monomial_with_inverse g (i s) (j s) b U Ui V W hinv hcurve (h s hs)
  calc
    _ = PowerSeries.C (α s) * (V^(b-(2*i s+(2*g+1)*j s))*W^(i s+(g+1)*j s)) := by ring
    _ = _ := by rw [← hm]; ring
end DotFaltActualInfinityJet
end

-- FaltActualReciprocalNumerator
section
open Polynomial
namespace DotFaltActualInfinityJet
variable {F : Type*} [Field F] [CharZero F]
theorem reciprocal_weighted_numerator
    {I : Type*} (T : Finset I) (g A B : ℕ) (c u v y : F)
    (hu : u ≠ 0) (hy : y ≠ 0) (hyv : v = y*u^(g+1))
    (hc : y^2 = (u⁻¹)^(2*g+1)+c)
    (U : PowerSeries F) (hU : U.constantCoeff = u)
    (hV : (PowerSeries.C (-v)+PowerSeries.X)^2 =
      U*(1+PowerSeries.C c*U^(2*g+1)))
    (α : I → F) (i j r s : I → ℕ)
    (hB : ∀ t ∈ T, 2*r t+(2*g+1)*s t ≤ B) :
    let V := PowerSeries.C (-v)+PowerSeries.X
    let τ := PowerSeries.C ((4*y^2)⁻¹) * (U⁻¹-PowerSeries.C u⁻¹)
    let P := ∑ t ∈ T, PowerSeries.C (α t) * (PowerSeries.C u⁻¹)^(i t) *
      (PowerSeries.C y)^(j t) * (scaledAffineX u⁻¹ y)^(r t) *
      (scaledAffineY (2*g+1) u⁻¹ y)^(s t)
    normalizedNumerator T B (fun t => v^A*α t*(u⁻¹)^(i t)*y^(j t)) r s g
      V (1+PowerSeries.C c*U^(2*g+1)) =
      (PowerSeries.C (v^A)*V^B) * P.subst τ := by
  intro V τ P
  have hu' : U.constantCoeff ≠ 0 := by rwa [hU]
  have hV' : V^2 = U*(1+PowerSeries.C c*U^(2*g+1)) := hV
  rw [normalizedNumerator_eq_pole_cleared T B g _ r s U U⁻¹ V _
    (PowerSeries.mul_inv_cancel U hu') hV' hB]
  have hY₂ : (V*(U⁻¹)^(g+1)).constantCoeff = -y := by
    change (V*(U⁻¹)^(g+1) : PowerSeries F).constantCoeff = -y
    have hV0 : V.constantCoeff = -v := by simp [V]
    rw [map_mul, hV0, map_pow, PowerSeries.constantCoeff_inv, hU, hyv]
    calc
      _ = -y*((u*u⁻¹)^(g+1)) := by rw [mul_pow]; ring
      _ = _ := by rw [mul_inv_cancel₀ hu, one_pow, mul_one]
  have hX₂ : (U⁻¹ : PowerSeries F).constantCoeff = u⁻¹ := by
    rw [PowerSeries.constantCoeff_inv,hU]
  have hmatch := scaledAffine_numerator_matches (2*g+1) c u⁻¹ y hy hc
    U⁻¹ (V*(U⁻¹)^(g+1)) hX₂ hY₂
      (series_reciprocal_to_affine g c U V hu' hV') T α i j r s
  change P.subst τ = _ at hmatch
  rw [hmatch]
  rw [mul_comm (PowerSeries.C (v^A)) (V^B), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [map_mul, map_pow]
  ring
end DotFaltActualInfinityJet
end

-- FaltActualReciprocalSurviving
section
open Polynomial
namespace DotFaltActualInfinityJet
variable {F : Type*} [Field F] [CharZero F]
theorem reciprocal_numerator_surviving
    {I : Type*} (T : Finset I) (g A B m : ℕ) (hg : 1 ≤ g) (c u v y : F)
    (hu : u ≠ 0) (hy : y ≠ 0) (hyv : v = y*u^(g+1))
    (hc : y^2 = (u⁻¹)^(2*g+1)+c)
    (U : PowerSeries F) (hU : U.constantCoeff = u)
    (hV : (PowerSeries.C (-v)+PowerSeries.X)^2 =
      U*(1+PowerSeries.C c*U^(2*g+1)))
    (hw : v^2 = u*(1+c*u^(2*g+1)))
    (hJ : (X*(1+C c*X^(2*g+1)) : F[X]).derivative.eval u ≠ 0)
    (α : I → F) (i j r s : I → ℕ)
    (hB : ∀ t ∈ T, 2*r t+(2*g+1)*s t ≤ B)
    (hvanish : PowerSeries.X^m ∣
      (∑ t ∈ T, PowerSeries.C (α t) * (PowerSeries.C u⁻¹)^(i t) *
        (PowerSeries.C y)^(j t) * (scaledAffineX u⁻¹ y)^(r t) *
        (scaledAffineY (2*g+1) u⁻¹ y)^(s t))) :
    let J := (X*(1+C c*X^(2*g+1)) : F[X]).derivative.eval u
    let W := 1+c*u^(2*g+1)
    let V := PowerSeries.C (-v)+PowerSeries.X
    let P := ∑ t ∈ T, PowerSeries.C (α t) * (PowerSeries.C u⁻¹)^(i t) *
        (PowerSeries.C y)^(j t) * (scaledAffineX u⁻¹ y)^(r t) *
        (scaledAffineY (2*g+1) u⁻¹ y)^(s t)
    let N := normalizedNumerator T B (fun t => v^A*α t*(u⁻¹)^(i t)*y^(j t)) r s g
      V (1+PowerSeries.C c*U^(2*g+1))
    v^(A+B+2*(g-1)*m) * (P.coeff m / (-(2*y))^m) =
      (-J)^m * W^((g-1)*m) * (((-1:F)^B) * N.coeff m) := by
  intro J W V P N
  let τ := PowerSeries.C ((4*y^2)⁻¹) * (U⁻¹-PowerSeries.C u⁻¹)
  let G : F[X] := X*(1+C c*X^(2*g+1))
  have hG : Polynomial.aeval U G = V^2 := by
    change Polynomial.aeval U (X*(1+C c*X^(2*g+1))) = _
    rw [map_mul, Polynomial.aeval_X, map_add, map_mul, map_pow,
      Polynomial.aeval_X, Polynomial.aeval_C, map_one]
    exact hV.symm
  have ht := reciprocalHorizontal_leading G U u v y (g-1) hU hG hu hy hJ
    (by simpa only [show g-1+2=g+1 by omega] using hyv)
  have hτ0 : τ.constantCoeff = 0 := by
    change (PowerSeries.C ((4*y^2)⁻¹) * (U⁻¹-PowerSeries.C u⁻¹) : PowerSeries F).constantCoeff = 0
    simp only [map_mul, map_sub, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_inv,hU,sub_self,mul_zero]
  have hτ1 : τ.coeff 1 = -(u^(g-1)/J)/(-(2*y)) := by
    have hs := scaled_horizontal_eq U⁻¹ u⁻¹ y hy
    change reciprocalHorizontal U u y = PowerSeries.C (-(2*y))*τ at hs
    have he := congrArg (PowerSeries.coeff 1) hs
    rw [ht.2, PowerSeries.coeff_one_mul] at he
    simp only [PowerSeries.coeff_C, Nat.one_ne_zero, ite_false, PowerSeries.constantCoeff_C,
      zero_mul, zero_add] at he
    apply (eq_div_iff (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hy))).2
    simpa only [mul_comm] using he.symm
  have hM : (PowerSeries.C (v^A)*V^B).constantCoeff = v^A*(-v)^B := by
    simp [V]
  have hN : N = (PowerSeries.C (v^A)*V^B)*P.subst τ :=
    reciprocal_weighted_numerator T g A B c u v y hu hy hyv hc U hU hV α i j r s hB
  rw [hN]
  exact DotFaltSurvivingTransfer.infinity_scaled_jet m (g-1) A B P τ _ u v J W (-(2*y))
    hvanish hτ0 hτ1 hM hJ hw
end DotFaltActualInfinityJet
end

-- FaltInfinityChartField
section
open Polynomial
namespace DotFaltInfinityField
variable {K : Type*} [Field K]
theorem square_ne_at_simple_zero (W : K[X]) (hW : W.coeff 0 ≠ 0)
    (r : RatFunc K) : r^2 ≠ ((algebraMap K[X] (RatFunc K))) (X*W) := by
  intro h
  have hd := RatFunc.denom_ne_zero r
  have hd' : ((algebraMap K[X] (RatFunc K))) r.denom ≠ 0 :=
    fun he => hd ((FaithfulSMul.algebraMap_injective K[X] (RatFunc K)) (he.trans (map_zero ((algebraMap K[X] (RatFunc K)))).symm))
  have he : r.num^2 = (X*W)*r.denom^2 := by
    apply FaithfulSMul.algebraMap_injective K[X] (RatFunc K)
    simp only [map_mul, map_pow]
    have hh := h
    rw [← RatFunc.num_div_denom r, div_pow] at hh
    exact (div_eq_iff (pow_ne_zero _ hd')).mp (by simpa only [map_mul] using hh)
  have hnum : r.num.coeff 0 = 0 := by
    have h0 := congrArg (fun p : K[X] => p.eval 0) he
    simp only [eval_pow, eval_mul, eval_X, zero_mul] at h0
    rw [coeff_zero_eq_eval_zero]
    by_contra hn
    exact (pow_ne_zero 2 hn) h0
  obtain ⟨s,hs⟩ := X_dvd_iff.mpr hnum
  have hc : X * (X * s^2) = X * (W * r.denom^2) := by
    calc
      _ = r.num^2 := by rw [hs, mul_pow, pow_two X]; ring
      _ = _ := by rw [he]; ring
  have he' := mul_left_cancel₀ (X_ne_zero : (X : K[X]) ≠ 0) hc
  have hden : r.denom.eval 0 = 0 := by
    have hv := congrArg (fun p : K[X] => p.eval 0) he'
    simp only [eval_mul, eval_X, zero_mul, eval_pow] at hv
    have hw : W.eval 0 ≠ 0 := by rwa [← coeff_zero_eq_eval_zero]
    by_contra hn
    exact (pow_ne_zero 2 hn) ((mul_eq_zero.mp hv.symm).resolve_left hw)
  obtain ⟨a,b,hab⟩ := RatFunc.isCoprime_num_denom r
  have hf := congrArg (fun p : K[X] => p.eval 0) hab
  have hnum' : r.num.eval 0 = 0 := by rwa [← coeff_zero_eq_eval_zero]
  simp only [eval_add, eval_mul, eval_one, hnum', hden, mul_zero, add_zero] at hf
  exact zero_ne_one hf
abbrev InfinityField (W : K[X]) := QuadraticAlgebra (RatFunc K) (((algebraMap K[X] (RatFunc K))) (X*W)) 0
instance infinityRadicandFact (W : K[X]) [hW : Fact (W.coeff 0 ≠ 0)] :
    Fact (∀ r : RatFunc K, r^2 ≠ ((algebraMap K[X] (RatFunc K))) (X*W) + 0*r) :=
  ⟨fun r => by simpa only [zero_mul, add_zero] using square_ne_at_simple_zero W hW.out r⟩
noncomputable example (W : K[X]) [Fact (W.coeff 0 ≠ 0)] : Field (InfinityField W) :=
  inferInstance
end DotFaltInfinityField
end

-- FaltInfinityFieldLocalization
section
open Polynomial
namespace DotFaltInfinityField
variable {K : Type*} [Field K]
abbrev InfinityRing (W : K[X]) := QuadraticAlgebra K[X] (X*W) 0
noncomputable def chartToField (W : K[X]) : InfinityRing W →+* InfinityField W where
  toFun z := ⟨((algebraMap K[X] (RatFunc K))) z.re, ((algebraMap K[X] (RatFunc K))) z.im⟩
  map_one' := by
    apply QuadraticAlgebra.ext
    · change ((algebraMap K[X] (RatFunc K))) (1 : K[X]) = 1
      exact map_one ((algebraMap K[X] (RatFunc K)))
    · change ((algebraMap K[X] (RatFunc K))) (0 : K[X]) = 0
      exact map_zero ((algebraMap K[X] (RatFunc K)))
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
theorem chartToField_injective (W : K[X]) : Function.Injective (chartToField W) := by
  intro a b h
  apply QuadraticAlgebra.ext
  · exact (FaithfulSMul.algebraMap_injective K[X] (RatFunc K))
      (congrArg QuadraticAlgebra.re h)
  · exact (FaithfulSMul.algebraMap_injective K[X] (RatFunc K))
      (congrArg QuadraticAlgebra.im h)
noncomputable def chartJ (W : K[X]) : InfinityRing W :=
  ⟨(X*W).derivative, 0⟩
theorem chartJ_nonzero (W : K[X]) (hW : W.coeff 0 ≠ 0) : chartJ W ≠ 0 := by
  intro h
  have he := congrArg QuadraticAlgebra.re h
  have hzero : (X*W).derivative = 0 := he
  have h0 := congrArg (fun p : K[X] => p.eval 0) hzero
  simp only [derivative_mul, derivative_X, one_mul, eval_add, eval_mul,
    eval_X, zero_mul, add_zero, eval_zero] at h0
  exact hW (by rwa [coeff_zero_eq_eval_zero])
noncomputable def localizedChartToField (W : K[X]) [hW : Fact (W.coeff 0 ≠ 0)] :
    Localization.Away (chartJ W) →+* InfinityField W :=
  IsLocalization.Away.lift (chartJ W) (g := chartToField W)
    (isUnit_iff_ne_zero.mpr (fun hh => chartJ_nonzero W hW.out
      ((chartToField_injective W) (hh.trans (map_zero (chartToField W)).symm))))
@[simp] theorem localizedChartToField_on_base
    (W : K[X]) [Fact (W.coeff 0 ≠ 0)] (a : InfinityRing W) :
    localizedChartToField W (algebraMap (InfinityRing W) _ a) = chartToField W a := by
  exact IsLocalization.Away.lift_eq _ _ _
theorem mapped_chart_coefficient (W : K[X]) [Fact (W.coeff 0 ≠ 0)]
    (hJ : ((X*W).derivative).coeff 0 ≠ 0)
    (Q : PowerSeries (Localization.Away (chartJ W))) (n : ℕ) :
    ∃ A B T : K[X], T.coeff 0 ≠ 0 ∧
      localizedChartToField W (Q.coeff n) * (⟨((algebraMap K[X] (RatFunc K))) T,0⟩ : InfinityField W) =
        ⟨((algebraMap K[X] (RatFunc K))) A,((algebraMap K[X] (RatFunc K))) B⟩ := by
  letI : IsLocalization.Away
      (⟨(X*W).derivative,0⟩ : QuadraticAlgebra K[X] (X*W) 0)
      (Localization.Away (chartJ W)) :=
    inferInstanceAs (IsLocalization.Away (chartJ W) (Localization.Away (chartJ W)))
  obtain ⟨A,B,T,hT,h⟩ := DotFaltActualInfinityJet.quadratic_localized_coeff
    (X*W) (X*W).derivative hJ (Localization.Away (chartJ W)) Q n
  refine ⟨A,B,T,hT,?_⟩
  have he := congrArg (localizedChartToField W) h
  rw [map_mul, localizedChartToField_on_base, localizedChartToField_on_base] at he
  simpa only [chartToField, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_zero] using he
end DotFaltInfinityField
end

-- FaltMappedReciprocalSeries
section
open Polynomial
namespace DotFaltActualInfinityJet
variable {R R' : Type*} [CommRing R] [CommRing R']
theorem normalizedNumerator_map {I : Type*} (f : R →+* R')
    (T : Finset I) (b g : ℕ) (α : I → R) (i j : I → ℕ)
    (V W : PowerSeries R) :
    PowerSeries.map f (normalizedNumerator T b α i j g V W) =
      normalizedNumerator T b (fun k => f (α k)) i j g
        (PowerSeries.map f V) (PowerSeries.map f W) := by
  unfold normalizedNumerator
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul,map_mul,map_pow,map_pow,PowerSeries.map_C]
theorem mapped_local_coefficient {I : Type*} (f : R →+* R')
    (T : Finset I) (b g n : ℕ) (α : I → R) (i j : I → ℕ)
    (V W : PowerSeries R) :
    f ((normalizedNumerator T b α i j g V W).coeff n) =
      (normalizedNumerator T b (fun k => f (α k)) i j g
        (PowerSeries.map f V) (PowerSeries.map f W)).coeff n := by
  rw [← PowerSeries.coeff_map, normalizedNumerator_map]
theorem mapChartCurve (f : R →+* R') (d : ℕ) (c : R) (U V : PowerSeries R)
    (h : V^2 = U*(1+PowerSeries.C c*U^d)) :
    (PowerSeries.map f V)^2 = PowerSeries.map f U *
      (1+PowerSeries.C (f c)*(PowerSeries.map f U)^d) := by
  simpa only [map_pow,map_mul,map_add,map_one,PowerSeries.map_C] using
    congrArg (PowerSeries.map f) h
end DotFaltActualInfinityJet
end

-- FaltMappedInfinityJetDegree
section
open Polynomial
namespace DotFaltInfinityField
variable {K : Type*} [Field K]
noncomputable def hyperW (g : ℕ) (c : K) : K[X] := 1+C c*X^(2*g+1)
instance hyperW_const (g : ℕ) (c : K) : Fact ((hyperW g c).coeff 0 ≠ 0) := by
  constructor
  rw [coeff_zero_eq_eval_zero]
  simp [hyperW, zero_pow (show 2*g+1 ≠ 0 by omega)]
theorem hyperW_J_const (g : ℕ) (c : K) :
    ((X*hyperW g c).derivative).coeff 0 ≠ 0 := by
  have hW := (hyperW_const g c).out
  rw [coeff_zero_eq_eval_zero] at hW ⊢
  simpa only [derivative_mul, derivative_X, one_mul, eval_add, eval_mul,
    eval_X, zero_mul, add_zero] using hW
theorem pair_bound_from_mapped_jet
    (g b n : ℕ) (c : K) (p q D : K[X])
    (Q : PowerSeries (Localization.Away (chartJ (hyperW g c))))
    (h :
      (⟨0,1⟩ : InfinityField (hyperW g c))^b * ⟨((Polynomial.eval₂ (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K))⁻¹)) p, (((RatFunc.X : RatFunc K))⁻¹)^(g+1)*((Polynomial.eval₂ (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K))⁻¹)) q⟩ =
        (⟨((algebraMap K[X] (RatFunc K))) D,0⟩ : InfinityField (hyperW g c)) *
          localizedChartToField (hyperW g c) (Q.coeff n)) :
    2*p.natDegree ≤ b ∧ (q = 0 ∨ 2*g+1+2*q.natDegree ≤ b) := by
  let W := hyperW g c
  obtain ⟨A,B,T,hT,hTQ⟩ := mapped_chart_coefficient W (hyperW_J_const g c) Q n
  apply DotFaltInfinityCertificate.reduced_pair_bound_of_cleared_chart
    g b c p q W (D*A) (D*B) T (hyperW_const g c).out hT ((((RatFunc.X : RatFunc K))⁻¹)^(g+1))
    (DotFaltInfinityCertificate.infinity_chart_hyperelliptic_relation g c)
  change (⟨((algebraMap K[X] (RatFunc K))) T,0⟩ : InfinityField W) *
    (⟨0,1⟩ : InfinityField W)^b * ⟨((Polynomial.eval₂ (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K))⁻¹)) p,(((RatFunc.X : RatFunc K))⁻¹)^(g+1)*((Polynomial.eval₂ (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K))⁻¹)) q⟩ = _
  rw [mul_assoc, h]
  calc
    _ = (⟨((algebraMap K[X] (RatFunc K))) D,0⟩ : InfinityField W) *
      (localizedChartToField W (Q.coeff n) * ⟨((algebraMap K[X] (RatFunc K))) T,0⟩) := by dsimp only [W]; ac_rfl
    _ = _ := by rw [hTQ]; ext <;> simp [map_mul]
end DotFaltInfinityField
end

-- FaltActualLocalReciprocal
section
open Polynomial
namespace DotFaltInfinityField
variable {K : Type*} [Field K]
noncomputable def chartRingX (W : K[X]) : InfinityRing W := ⟨X,0⟩
noncomputable def chartRingV (W : K[X]) : InfinityRing W := ⟨0,1⟩
noncomputable def chartRingConst (W : K[X]) : K →+* InfinityRing W :=
  (algebraMap K[X] (InfinityRing W)).comp (Polynomial.C : K →+* K[X])
noncomputable def chartRingG (W : K[X]) : (InfinityRing W)[X] :=
  (X*W).map (chartRingConst W)
theorem eval_chartRingX (W P : K[X]) :
    P.eval₂ (chartRingConst W) (chartRingX W) = algebraMap K[X] (InfinityRing W) P := by
  have he : eval₂RingHom (chartRingConst W) (chartRingX W) =
      algebraMap K[X] (InfinityRing W) := by
    apply Polynomial.ringHom_ext
    · intro a
      change (C a).eval₂ (chartRingConst W) (chartRingX W) = _
      rw [eval₂_C]
      rfl
    · change X.eval₂ (chartRingConst W) (chartRingX W) = _
      rw [eval₂_X]
      rfl
  exact DFunLike.congr_fun he P
theorem eval_chartRingG (W : K[X]) :
    (chartRingG W).eval (chartRingX W) = (-(chartRingV W))^2 := by
  rw [chartRingG,eval_map,eval_chartRingX,neg_sq]
  ext <;> simp [chartRingV,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
theorem eval_chartRingG_derivative (W : K[X]) :
    (chartRingG W).derivative.eval (chartRingX W) = chartJ W := by
  rw [chartRingG,derivative_map,eval_map,eval_chartRingX]
  rfl
theorem actual_local_implicit_series (W : K[X]) :
    let S := Localization.Away (chartJ W)
    let f := algebraMap (InfinityRing W) S
    ∃ U : PowerSeries S,
      U.constantCoeff = f (chartRingX W) ∧
      Polynomial.aeval U ((chartRingG W).map f) =
        (PowerSeries.C (-(f (chartRingV W)))+PowerSeries.X)^2 := by
  intro S f
  letI : IsLocalization.Away
      ((chartRingG W).derivative.eval (chartRingX W)) S := by
    rw [eval_chartRingG_derivative]
    infer_instance
  obtain ⟨U,hU,hcurve,_⟩ := DotFaltInfinityJet.implicit_chart_series_away
    (chartRingG W) (chartRingX W) (-(chartRingV W)) (eval_chartRingG W) S
  exact ⟨U,hU,by simpa only [map_neg] using hcurve⟩
end DotFaltInfinityField
end

-- FaltAffineToInfinityField
section
open Polynomial
namespace DotFaltInfinityField
variable {K : Type*} [Field K]
noncomputable def inverseAEval : K[X] →+* RatFunc K :=
  (Polynomial.aeval (((RatFunc.X : RatFunc K))⁻¹)).toRingHom
theorem inverseAEval_injective : Function.Injective (inverseAEval (K := K)) := by
  have ht : Transcendental K (((RatFunc.X : RatFunc K))⁻¹) := by
    intro h
    exact RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)
  exact transcendental_iff_injective.mp ht
noncomputable def affineMultiplier (g : ℕ) : RatFunc K :=
  (((RatFunc.X : RatFunc K))⁻¹)^(g+1)
theorem affineMultiplier_ne_zero (g : ℕ) : affineMultiplier (K := K) g ≠ 0 :=
  pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)
abbrev ReducedAffine (g : ℕ) (c : K) :=
  QuadraticAlgebra K[X] (X^(2*g+1)+C c) 0
noncomputable def affineToInfinityField (g : ℕ) (c : K) :
    ReducedAffine g c →+* InfinityField (hyperW g c) where
  toFun z := ⟨inverseAEval z.re, affineMultiplier g * inverseAEval z.im⟩
  map_zero' := by
    apply QuadraticAlgebra.ext
    · change inverseAEval (0:K[X]) = 0
      exact map_zero _
    · change affineMultiplier g * inverseAEval (0:K[X]) = 0
      rw [map_zero, mul_zero]
  map_one' := by
    apply QuadraticAlgebra.ext
    · change inverseAEval (1:K[X]) = 1
      exact map_one _
    · change affineMultiplier g * inverseAEval (0:K[X]) = 0
      rw [map_zero, mul_zero]
  map_add' a b := by ext <;> simp [map_add, mul_add]
  map_mul' a b := by
    have hs : ((algebraMap K[X] (RatFunc K))) (X*hyperW g c) * (affineMultiplier g)^2 =
        inverseAEval (X^(2*g+1)+C c) := by
      simpa [inverseAEval, affineMultiplier, hyperW] using
        DotFaltInfinityCertificate.infinity_chart_hyperelliptic_relation (K := K) g c
    ext
    · simp only [QuadraticAlgebra.re_mul, map_add, map_mul]
      simp only [map_add,map_mul] at hs
      linear_combination -(inverseAEval a.im * inverseAEval b.im) * hs
    · simp only [QuadraticAlgebra.im_mul, map_zero, map_add, map_mul, zero_mul, mul_zero, add_zero]
      ring
theorem affineToInfinityField_injective (g : ℕ) (c : K) :
    Function.Injective (affineToInfinityField g c) := by
  intro a b he
  apply QuadraticAlgebra.ext
  · exact inverseAEval_injective (congrArg QuadraticAlgebra.re he)
  · apply inverseAEval_injective
    apply mul_left_cancel₀ (affineMultiplier_ne_zero g)
    exact congrArg QuadraticAlgebra.im he
end DotFaltInfinityField
end

-- FaltActualReciprocalFieldCoordinates
section
open Polynomial
namespace DotFaltInfinityField
variable {K : Type*} [Field K] [CharZero K]
abbrev CurveField (g : ℕ) (c : K) := InfinityField (hyperW g c)
instance curveFieldCharZero (g : ℕ) (c : K) : CharZero (CurveField g c) :=
  (RingHom.charZero_iff (algebraMap (RatFunc K) (CurveField g c)).injective).mp inferInstance
noncomputable def curveU (g : ℕ) (c : K) : CurveField g c :=
  algebraMap (RatFunc K) _ RatFunc.X
noncomputable def curveV (g : ℕ) (c : K) : CurveField g c := ⟨0,1⟩
noncomputable def curveY (g : ℕ) (c : K) : CurveField g c :=
  curveV g c * (curveU g c)⁻¹^(g+1)
theorem curveU_ne_zero (g : ℕ) (c : K) : curveU g c ≠ 0 :=
  (map_ne_zero (algebraMap (RatFunc K) (CurveField g c))).mpr RatFunc.X_ne_zero
theorem curveV_ne_zero (g : ℕ) (c : K) : curveV g c ≠ 0 := by
  intro h
  have he := congrArg QuadraticAlgebra.im h
  change (1 : RatFunc K) = 0 at he
  exact one_ne_zero he
theorem curveY_ne_zero (g : ℕ) (c : K) : curveY g c ≠ 0 :=
  mul_ne_zero (curveV_ne_zero g c) (pow_ne_zero _ (inv_ne_zero (curveU_ne_zero g c)))
theorem curveV_sq (g : ℕ) (c : K) :
    curveV g c ^ 2 = algebraMap (RatFunc K) (CurveField g c) (((algebraMap K[X] (RatFunc K))) (X*hyperW g c)) := by
  ext <;> simp [pow_two, curveV, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
theorem curveY_sq (g : ℕ) (c : K) :
    curveY g c ^ 2 =
      ((curveU g c)⁻¹)^(2*g+1) + algebraMap (RatFunc K) (CurveField g c)
        (algebraMap K (RatFunc K) c) := by
  unfold curveY
  rw [mul_pow,curveV_sq,curveU,← map_inv₀,← map_pow,← map_pow,← map_mul]
  rw [show ((algebraMap K[X] (RatFunc K))) (X*hyperW g c) * ((RatFunc.X : RatFunc K)⁻¹ ^ (g+1))^2 =
      (RatFunc.X⁻¹)^(2*g+1) + algebraMap K (RatFunc K) c from
      DotFaltInfinityCertificate.infinity_chart_hyperelliptic_relation g c]
  rw [map_add,map_pow,map_inv₀]
theorem affineToInfinityField_coordinates (g : ℕ) (c : K) (p q : K[X]) :
    affineToInfinityField g c (⟨p,q⟩ : ReducedAffine g c) =
      ⟨inverseAEval p, affineMultiplier g * inverseAEval q⟩ := rfl
end DotFaltInfinityField
end

-- FaltActualMappedLocalReciprocal
section
open Polynomial
namespace DotFaltInfinityField
variable {K : Type*} [Field K] [CharZero K]
private theorem map_reciprocal_polynomial
    {R S : Type*} [CommRing R] [CommRing S] (psi : R →+* S)
    (c : R) (d : ℕ) :
    (X*(1+C c*X^d)).map psi = X*(1+C (psi c)*X^d) := by
  rw [Polynomial.map_mul,Polynomial.map_X,Polynomial.map_add,
    Polynomial.map_one,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
private theorem eval_mapped_reciprocal_polynomial
    {R S : Type*} [CommRing R] [CommRing S] (psi : R →+* S)
    (c : R) (U : PowerSeries S) (d : ℕ) :
    Polynomial.aeval U ((X*(1+C c*X^d)).map psi) =
      U*(1+PowerSeries.C (psi c)*U^d) := by
  rw [map_reciprocal_polynomial, map_mul,Polynomial.aeval_X,map_add,map_one,map_mul,
    Polynomial.aeval_C,map_pow,Polynomial.aeval_X]
  rfl
theorem mapped_actual_local_implicit_series (g : ℕ) (c : K) :
    let W := hyperW g c
    let F := CurveField g c
    let S := Localization.Away (chartJ W)
    let L := localizedChartToField W
    let C₀ := algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c)
    ∃ U : PowerSeries S,
      (PowerSeries.map L U).constantCoeff = curveU g c ∧
      (PowerSeries.C (-(curveV g c))+PowerSeries.X)^2 =
        PowerSeries.map L U *
          (1+PowerSeries.C C₀*(PowerSeries.map L U)^(2*g+1)) := by
  intro W F S L C₀
  obtain ⟨U,hU,hcurve⟩ := actual_local_implicit_series W
  let f := algebraMap (InfinityRing W) S
  have hx : L (f (chartRingX W)) = curveU g c := by
    change localizedChartToField W (algebraMap (InfinityRing W) S (chartRingX W)) = _
    rw [localizedChartToField_on_base]
    apply QuadraticAlgebra.ext
    · change ((algebraMap K[X] (RatFunc K))) X = RatFunc.X
      exact RatFunc.algebraMap_X
    · exact map_zero ((algebraMap K[X] (RatFunc K)))
  have hv : L (f (chartRingV W)) = curveV g c := by
    change localizedChartToField W (algebraMap (InfinityRing W) S (chartRingV W)) = _
    rw [localizedChartToField_on_base]
    exact QuadraticAlgebra.ext (map_zero ((algebraMap K[X] (RatFunc K)))) (map_one ((algebraMap K[X] (RatFunc K))))
  have hc' : L (f (chartRingConst W c)) = C₀ := by
    change localizedChartToField W (algebraMap (InfinityRing W) S (chartRingConst W c)) = _
    rw [localizedChartToField_on_base]
    apply QuadraticAlgebra.ext
    · change ((algebraMap K[X] (RatFunc K))) (C c) = algebraMap K (RatFunc K) c
      rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    · exact map_zero ((algebraMap K[X] (RatFunc K)))
  have hconst : (PowerSeries.map L U).constantCoeff = curveU g c := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, hU]
    exact hx
  refine ⟨U,hconst,?_⟩
  have hh : (PowerSeries.C (-(f (chartRingV W)))+PowerSeries.X)^2 =
      U*(1+PowerSeries.C (f (chartRingConst W c))*U^(2*g+1)) := by
    have he : Polynomial.aeval U ((chartRingG W).map f) =
          (PowerSeries.C (-(f (chartRingV W)))+PowerSeries.X)^2 := hcurve
    have hpoly : (chartRingG W).map f =
        (X*(1+C (chartRingConst W c)*X^(2*g+1))).map f := by
      apply congrArg (Polynomial.map f)
      change ((X*hyperW g c).map (chartRingConst W)) = _
      have h0 : (X*hyperW g c : K[X]) = X*(1+C c*X^(2*g+1)) := rfl
      exact (congrArg (Polynomial.map (chartRingConst W)) h0).trans
        (map_reciprocal_polynomial (chartRingConst W) c (2*g+1))
    rw [hpoly] at he
    exact he.symm.trans (eval_mapped_reciprocal_polynomial f (chartRingConst W c) U (2*g+1))
  have h := DotFaltActualInfinityJet.mapChartCurve L (2*g+1) _ _ _ hh
  simpa only [map_add,PowerSeries.map_C,map_neg,PowerSeries.map_X,hc',hv] using h
end DotFaltInfinityField
end

-- FaltActualInfinityScalars
section
open Polynomial
namespace DotFaltInfinityField
variable {K : Type*} [Field K] [CharZero K]
noncomputable def curveScalars (g : ℕ) (c : K) : K[X] →+* CurveField g c :=
  (algebraMap (RatFunc K) (CurveField g c)).comp (algebraMap K[X] (RatFunc K))
@[simp] theorem curveScalars_X (g : ℕ) (c : K) :
    curveScalars g c X = curveU g c := by
  simp only [curveScalars, curveU, RingHom.comp_apply, RatFunc.algebraMap_X]
@[simp] theorem curveScalars_C (g : ℕ) (c a : K) :
    curveScalars g c (C a) =
      algebraMap (RatFunc K) (CurveField g c) (algebraMap K (RatFunc K) a) := by
  simp only [curveScalars, RingHom.comp_apply, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
theorem curveScalars_W (g : ℕ) (c : K) :
    curveScalars g c (hyperW g c) =
      1 + curveScalars g c (C c)*curveU g c^(2*g+1) := by
  change curveScalars g c (1 + C c * X^(2*g+1)) = _
  rw [map_add (curveScalars g c) (1 : K[X]) (C c * X^(2*g+1)),
    map_one (curveScalars g c),
    map_mul (curveScalars g c) (C c) (X^(2*g+1)),
    map_pow (curveScalars g c) X (2*g+1), curveScalars_X]
theorem curveScalars_J (g : ℕ) (c : K) :
    curveScalars g c ((X*hyperW g c).derivative) =
      (X*(1+C (curveScalars g c (C c))*X^(2*g+1)) : (CurveField g c)[X]).derivative.eval
        (curveU g c) := by
  let f : K →+* CurveField g c := (curveScalars g c).comp C
  have he : (X*hyperW g c).map f =
      X*(1+C (curveScalars g c (C c))*X^(2*g+1)) := by
    let F := Polynomial.mapRingHom f
    change F (X * (1 + C c * X^(2*g+1))) = _
    have hx : F X = X := Polynomial.map_X f
    have hc : F (C c) = C (curveScalars g c (C c)) := by
      change (C c).map f = C (f c)
      exact Polynomial.map_C ..
    rw [map_mul F X (1 + C c * X^(2*g+1)),
      map_add F (1 : K[X]) (C c * X^(2*g+1)), map_one F,
      map_mul F (C c) (X^(2*g+1)), map_pow F X (2*g+1), hx, hc]
  rw [← he, derivative_map, eval_map]
  have h : Polynomial.eval₂RingHom f (curveU g c) = curveScalars g c := by
    apply Polynomial.ringHom_ext
    · intro a
      change (C a).eval₂ f (curveU g c) = _
      rw [eval₂_C]
      rfl
    · change X.eval₂ f (curveU g c) = _
      rw [eval₂_X,curveScalars_X]
  exact (DFunLike.congr_fun h _).symm
theorem curveScalars_J_ne_zero (g : ℕ) (c : K) :
    curveScalars g c ((X*hyperW g c).derivative) ≠ 0 := by
  intro hz
  apply hyperW_J_const g c
  have hi : Function.Injective (curveScalars g c) :=
    (algebraMap (RatFunc K) (CurveField g c)).injective.comp
      (FaithfulSMul.algebraMap_injective K[X] (RatFunc K))
  rw [hi (hz.trans (map_zero _).symm),coeff_zero]
end DotFaltInfinityField
end

-- FaltActualInfinityFixedPoint
section
open Polynomial
namespace DotFaltInfinityField
variable {K : Type*} [Field K] [CharZero K]
theorem chartToField_scalar (g : ℕ) (c : K) (p : K[X]) :
    chartToField (hyperW g c) (algebraMap K[X] _ p) = curveScalars g c p := by
  apply QuadraticAlgebra.ext
  · rfl
  · exact map_zero ((algebraMap K[X] (RatFunc K)))
theorem curveV_sq_as_curve (g : ℕ) (c : K) :
    curveV g c^2 = curveU g c*(1+curveScalars g c (C c)*curveU g c^(2*g+1)) := by
  have hp := curveV_sq g c
  change curveV g c^2 = curveScalars g c (X*hyperW g c) at hp
  rw [hp, map_mul (curveScalars g c), curveScalars_X, curveScalars_W]
theorem curveV_from_Y (g : ℕ) (c : K) :
    curveV g c = curveY g c * curveU g c^(g+1) := by
  unfold curveY
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (curveU_ne_zero g c), one_pow, mul_one]
noncomputable def fixedChartMonomial (g A i j : ℕ) (c a : K) :
    InfinityRing (hyperW g c) :=
  chartRingConst (hyperW g c) a *
    (chartRingV (hyperW g c))^(A-(2*i+(2*g+1)*j)) *
    (algebraMap K[X] _ (hyperW g c))^(i+(g+1)*j)
private theorem map_weighted_product {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a v w : R) (h k : ℕ) :
    f (a*v^h*w^k) = f a*(f v)^h*(f w)^k := by
  simp only [map_mul,map_pow]
theorem fixedChartMonomial_eq (g A i j : ℕ) (c a : K)
    (h : 2*i+(2*g+1)*j ≤ A) :
    chartToField (hyperW g c) (fixedChartMonomial g A i j c a) =
      curveV g c^A * curveScalars g c (C a) * (curveU g c)⁻¹^i * curveY g c^j := by
  have hv : chartToField (hyperW g c) (chartRingV (hyperW g c)) = curveV g c := by
    exact QuadraticAlgebra.ext (map_zero ((algebraMap K[X] (RatFunc K)))) (map_one ((algebraMap K[X] (RatFunc K))))
  have ha : chartToField (hyperW g c) (chartRingConst (hyperW g c) a) =
      curveScalars g c (C a) := chartToField_scalar g c (C a)
  have hmap := map_weighted_product (chartToField (hyperW g c)) (chartRingConst (hyperW g c) a)
    (chartRingV (hyperW g c)) (algebraMap K[X] _ (hyperW g c))
      (A-(2*i+(2*g+1)*j)) (i+(g+1)*j)
  change chartToField (hyperW g c) (fixedChartMonomial g A i j c a) = _ at hmap
  rw [hmap, hv, ha, chartToField_scalar]
  have hm := DotFaltActualInfinityJet.weighted_monomial_with_inverse
    g i j A (curveU g c) (curveU g c)⁻¹ (curveV g c) (curveScalars g c (hyperW g c))
      (mul_inv_cancel₀ (curveU_ne_zero g c))
      (by rw [curveScalars_W]; exact curveV_sq_as_curve g c) h
  rw [mul_assoc, ← hm, ← curveY]
  ring
end DotFaltInfinityField
end

-- FaltInfinityLeadingRatio
section
open Polynomial
namespace DotFaltInfinityField
variable {K : Type*} [Field K]
noncomputable def chartOrigin (W : K[X]) : InfinityRing W →+* K where
  toFun z := z.re.eval 0
  map_one' := by change (1 : K[X]).eval 0 = 1; simp
  map_zero' := by change (0 : K[X]).eval 0 = 0; simp
  map_add' x y := by simp [QuadraticAlgebra.re_add]
  map_mul' x y := by simp [QuadraticAlgebra.re_mul]
@[simp] theorem chartOrigin_const (W : K[X]) (a : K) :
    chartOrigin W (chartRingConst W a) = a := by
  change (C a : K[X]).eval 0 = a
  simp
@[simp] theorem chartOrigin_v (W : K[X]) : chartOrigin W (chartRingV W) = 0 := by
  change (0 : K[X]).eval 0 = 0
  simp
variable [CharZero K]
theorem chartOrigin_fixedMonomial (g A i j : ℕ) (c a : K) :
    chartOrigin (hyperW g c) (fixedChartMonomial g A i j c a) =
      a * (0 : K)^(A-(2*i+(2*g+1)*j)) := by
  have hw : chartOrigin (hyperW g c)
      (algebraMap K[X] (InfinityRing (hyperW g c)) (hyperW g c)) = 1 := by
    change (hyperW g c).eval 0 = 1
    simp [hyperW]
  simp only [fixedChartMonomial, map_mul, map_pow, chartOrigin_const,
    chartOrigin_v, hw, one_pow, mul_one]
noncomputable def chartClearSection {I : Type*} (S : Finset I) (g A : ℕ)
    (c : K) (a : I → K) (i j : I → ℕ) : InfinityRing (hyperW g c) :=
  ∑ s ∈ S, fixedChartMonomial g A (i s) (j s) c (a s)
theorem chartClearSection_spec {I : Type*} (S : Finset I) (g A : ℕ)
    (c : K) (a : I → K) (i j : I → ℕ)
    (h : ∀ s ∈ S, 2*i s+(2*g+1)*j s ≤ A) :
    chartToField (hyperW g c) (chartClearSection S g A c a i j) =
      curveV g c^A * ∑ s ∈ S,
        curveScalars g c (C (a s)) * (curveU g c)⁻¹^(i s) * curveY g c^(j s) := by
  rw [chartClearSection, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [fixedChartMonomial_eq g A (i s) (j s) c (a s) (h s hs)]
  ring
theorem chartOrigin_clearSection_top {I : Type*} (S : Finset I) (g A : ℕ)
    (c : K) (a : I → K) (i j : I → ℕ) (t : I) (ht : t ∈ S)
    (he : 2*i t+(2*g+1)*j t = A)
    (hlt : ∀ s ∈ S, s ≠ t → 2*i s+(2*g+1)*j s < A) :
    chartOrigin (hyperW g c) (chartClearSection S g A c a i j) = a t := by
  classical
  rw [chartClearSection, map_sum, ← Finset.sum_erase_add _ _ ht,
    chartOrigin_fixedMonomial, he, Nat.sub_self, pow_zero, mul_one]
  rw [Finset.sum_eq_zero]
  · exact zero_add _
  · intro s hs
    have hn := Nat.sub_pos_of_lt
      (hlt s (Finset.mem_of_mem_erase hs) (Finset.ne_of_mem_erase hs))
    rw [chartOrigin_fixedMonomial, zero_pow (ne_of_gt hn), mul_zero]
theorem chartClearSection_ratio {I J : Type*} (S : Finset I) (T : Finset J)
    (g A : ℕ) (c : K) (a : I → K) (b : J → K) (i j : I → ℕ) (k l : J → ℕ)
    (s : I) (t : J) (hs : s ∈ S) (ht : t ∈ T)
    (heS : 2*i s+(2*g+1)*j s = A) (heT : 2*k t+(2*g+1)*l t = A)
    (hltS : ∀ z ∈ S, z ≠ s → 2*i z+(2*g+1)*j z < A)
    (hltT : ∀ z ∈ T, z ≠ t → 2*k z+(2*g+1)*l z < A)
    (hb : b t ≠ 0) :
    let P := chartClearSection S g A c a i j
    let Q := chartClearSection T g A c b k l
    chartOrigin (hyperW g c) Q ≠ 0 ∧
      chartOrigin (hyperW g c) P / chartOrigin (hyperW g c) Q = a s / b t ∧
      chartToField (hyperW g c) P / chartToField (hyperW g c) Q =
        (∑ z ∈ S, curveScalars g c (C (a z)) * (curveU g c)⁻¹^(i z) *
          curveY g c^(j z)) /
        (∑ z ∈ T, curveScalars g c (C (b z)) * (curveU g c)⁻¹^(k z) *
          curveY g c^(l z)) := by
  dsimp only
  have hS : ∀ z ∈ S, 2*i z+(2*g+1)*j z ≤ A := by
    intro z hz
    by_cases e : z = s
    · rw [e, heS]
    · exact (hltS z hz e).le
  have hT : ∀ z ∈ T, 2*k z+(2*g+1)*l z ≤ A := by
    intro z hz
    by_cases e : z = t
    · rw [e, heT]
    · exact (hltT z hz e).le
  rw [chartOrigin_clearSection_top S g A c a i j s hs heS hltS,
    chartOrigin_clearSection_top T g A c b k l t ht heT hltT,
    chartClearSection_spec S g A c a i j hS, chartClearSection_spec T g A c b k l hT]
  exact ⟨hb, rfl, mul_div_mul_left _ _ (pow_ne_zero _ (curveV_ne_zero g c))⟩
end DotFaltInfinityField
end
