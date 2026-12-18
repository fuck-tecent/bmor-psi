import Conjectures.Erdos.P389.Part010


               
section
                                                                         
                                                                                     

open Finset Filter Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitPairOf (M : ℕ → ℕ → ℂ) (p q X n : ℕ) : ℂ :=
  M X (p*n) * (starRingEnd ℂ) (M X (q*n))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lowDigitDistinct (d : ℕ) (B : ℕ → ℕ) (M : ℕ → ℕ → ℂ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
  ∀ u : Finset (Fin d) → ℕ, Function.Injective u → ∀ e : Finset (Fin d) → Bool,
    Tendsto (fun X => lowDigitAvg X (B X) (fun n => ∏ i,
      if e i then (starRingEnd ℂ) (lowDigitPairOf M p q X (u i+n))
      else lowDigitPairOf M p q X (u i+n))) atTop (𝓝 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarkerAt_distinct {v L d : ℕ} {B : ℕ → ℕ} (h : lowDigitLong id B)
    (a : Fin L → ℤ) (ha : a ≠ 0) (hv : 2*2^d * (L+2) < v) :
    lowDigitDistinct d B (fun X n => lowDigitMarkerAt v X n a) := by
  intro p q hp hq hne u hu e
  have ht := lowDigitPairFrozenHarmonic (v:=v) u a e hp.pos hq.pos hne hu ha
    (by simpa [Fintype.card_finset] using hv) id B (fun _ => le_rfl)
  apply lowDigitAvg_zero_of_raw h _ (z:=0)
  simpa only [lowDigitRaw, id_eq, lowDigitPairAt, lowDigitPairOf] using ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarker_distinct {v L d : ℕ} {B : ℕ → ℕ} (h : lowDigitLong id B)
    (a : Fin L → ℤ) (ha : a ≠ 0) (hv : 2*2^d * (L+2) < v) :
    lowDigitDistinct d B (fun _ n => lowDigitMarker v n a) := by
  intro p q hp hq hne u hu e
  obtain ⟨z,hz⟩ := lowDigitPairHarmonic (v:=v) u a e hp.pos hq.pos hne hu ha
    (by simpa [Fintype.card_finset] using hv)
  have ht := lowDigitAvg_zero_of_converges h
    (fun n => ∏ i, lowDigitPair v (u i+n) p q a (e i)) hz
  simpa only [lowDigitPair, lowDigitPairOf, id_eq] using ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitDistinct.real {d : ℕ} {B : ℕ → ℕ} {M : ℕ → ℕ → ℂ}
    (hu : lowDigitDistinct d B M) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (b : Bool) :
    ∀ k : ℕ, 0 < k → ∀ η : ℝ, 0 < η → ∀ᶠ X in atTop, ∀ u : Finset (Fin d) → ℤ,
      (∀ T, u T ∈ Ico (0:ℤ) k) → Function.Injective u →
      lowDigitE X (B X) (fun n => ∏ T, lowDigitPart b (lowDigitPairOf M p q X
        (n+(u T).toNat))) ≤ η := by
  intro k _ η hη
  have hall : ∀ᶠ X in atTop, ∀ r : Finset (Fin d) → Fin k, Function.Injective r →
      ∀ e : Finset (Fin d) → Bool,
        ‖lowDigitAvg X (B X) (fun n => ∏ i,
          if e i then (starRingEnd ℂ) (lowDigitPairOf M p q X ((r i).val+n))
          else lowDigitPairOf M p q X ((r i).val+n))‖ ≤ η := by
    refine Filter.eventually_all.mpr ?_
    intro r
    by_cases hr : Function.Injective r
    · have hri : Function.Injective (fun i => (r i).val) :=
        fun _ _ he => hr (Fin.ext he)
      have he : ∀ᶠ X in atTop, ∀ e : Finset (Fin d) → Bool,
          ‖lowDigitAvg X (B X) (fun n => ∏ i,
            if e i then (starRingEnd ℂ) (lowDigitPairOf M p q X ((r i).val+n))
            else lowDigitPairOf M p q X ((r i).val+n))‖ ≤ η := by
        refine Filter.eventually_all.mpr ?_
        intro e
        have ht := (hu p q hp hq hne _ hri e).norm
        rw [norm_zero] at ht
        exact (ht.eventually (gt_mem_nhds hη)).mono fun _ hx => le_of_lt hx
      exact he.mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => (hr h).elim
  filter_upwards [hall] with X hX
  intro u hU hinj
  let r (i : Finset (Fin d)) : Fin k :=
    ⟨(u i).toNat, (Int.toNat_lt (mem_Ico.mp (hU i)).1).mpr (mem_Ico.mp (hU i)).2⟩
  have hr : Function.Injective r := by
    intro i j he
    have hu' := congrArg (fun m : Fin k => (m.val:ℤ)) he
    apply hinj
    simpa only [r,Int.toNat_of_nonneg (mem_Ico.mp (hU _)).1] using hu'
  have he := lowDigitPart_moment X (B X) (fun _ => b)
    (fun i n => lowDigitPairOf M p q X ((r i).val+n)) (hX r hr)
  change lowDigitRAvg X (B X) (fun n => ∏ T,
    lowDigitPart b (lowDigitPairOf M p q X (n+(u T).toNat))) ≤ η
  apply le_trans (le_abs_self _)
  simpa only [r, Nat.add_comm] using he


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBound.over {B : ℕ → ℕ} {M : ℕ → ℕ → ℂ} {C : ℝ}
    (hm : lowDigitBound id B M C) (h : lowDigitLong id B) {p : ℕ} (hp : 0 < p) (k : ℕ) :
    ∀ᶠ X in atTop, ∀ n ∈ Icc X (B X+k), ‖M X (p*n)‖ ≤ C := by
  filter_upwards [h.le, hm (p*2) (by positivity), eventually_gt_atTop k] with X hX hu hk
  intro n hn
  obtain ⟨hl,hr⟩ := mem_Icc.mp hn
  change X ≤ B X at hX
  refine hu _ (mem_Ico.mpr ⟨hl.trans (Nat.le_mul_of_pos_left _ hp),?_⟩)
  rw [Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBound.part {B : ℕ → ℕ} {M : ℕ → ℕ → ℂ} {C : ℝ}
    (hm : lowDigitBound id B M C) (h : lowDigitLong id B) (hc : 0 ≤ C)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (b : Bool) (k : ℕ) :
    ∀ᶠ X in atTop, ∀ n ∈ Icc X (B X+k),
      |lowDigitPart b (lowDigitPairOf M p q X n)| ≤ C^2 := by
  filter_upwards [hm.over h hp k, hm.over h hq k] with X hu hv
  intro n hn
  let z := lowDigitPairOf M p q X n
  have he : |lowDigitPart b z| ≤ ‖z‖ := by
    cases b
    · exact Complex.abs_re_le_norm z
    · exact Complex.abs_im_le_norm z
  apply he.trans
  rw [show z = M X (p*n) * (starRingEnd ℂ) (M X (q*n)) from rfl, norm_mul,
      Complex.norm_conj, sq]
  exact mul_le_mul (hu n hn) (hv n hn) (norm_nonneg _) hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBound.repeated {B : ℕ → ℕ} {M : ℕ → ℕ → ℂ} {C : ℝ}
    (hm : lowDigitBound id B M C) (h : lowDigitLong id B) (hc : 0 ≤ C)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (b : Bool) (d : ℕ) :
    ∀ k : ℕ, 0 < k → ∀ᶠ X in atTop, ∀ u : Finset (Fin d) → ℤ,
      (∀ T, u T ∈ Ico (0:ℤ) k) → lowDigitE X (B X)
        (fun n => ∏ T, lowDigitPart b (lowDigitPairOf M p q X (n+(u T).toNat))) ≤
          (C^2)^(Fintype.card (Finset (Fin d))) := by
  intro k _
  filter_upwards [h.pos, hm.part h hc hp hq b k] with X hX hu
  intro u hd
  refine lowDigitRAvg_bound hX _ ?_
  intro n hn
  apply le_trans (le_abs_self _)
  rw [Finset.abs_prod, ← Finset.card_univ, ← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro T _
  have htk := (Int.toNat_lt (mem_Ico.mp (hd T)).1).mpr (mem_Ico.mp (hd T)).2
  obtain ⟨hl,hr⟩ := mem_Ico.mp hn
  exact hu _ (mem_Icc.mpr ⟨hl.trans (Nat.le_add_right _ _), Nat.add_le_add hr.le htk.le⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitDual_translate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (L : ℕ) (g : Finset ι → ℤ → ℝ) (x y : ℤ) :
    e396_interval_dual s L g (x+y) =
      e396_interval_dual s L (fun T z => g T (x+z)) y := by
  simp only [e396_interval_dual,add_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitDistinct.dual_real {d : ℕ} [Nontrivial (Fin d)]
    {B : ℕ → ℕ} {M : ℕ → ℕ → ℂ} {C : ℝ} (hu : lowDigitDistinct d B M)
    (h : lowDigitLong id B) (hc : 0 ≤ C) (hm : lowDigitBound id B M C)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (b : Bool)
    {l : Filter ℕ} (hl : l ≤ atTop)
    {κ : Type*} [Fintype κ] (s : κ → Finset (Fin d)) (R : ℕ → κ → ℕ)
    (hR : ∀ j, Tendsto (fun X => R X j) l atTop)
    (g : ℕ → κ → Finset (Fin d) → ℤ → ℝ)
    (hg : ∀ X j T z, |g X j T z| ≤ 1) (c : κ → ℕ) :
    Tendsto (fun X => lowDigitRAvg X (B X) (fun n =>
      lowDigitPart b (lowDigitPairOf M p q X n) *
      ∏ j, e396_interval_dual (s j) (R X j) (g X j) (c j * (n:ℤ)))) l (𝓝 0) := by
  let W (X n : ℕ) := ∏ j, e396_interval_dual (s j) (R X j) (g X j) (c j * (n:ℤ))
  let G (X n : ℕ) (j : κ) (T : Finset (Fin d)) (z : ℤ) := g X j T (c j * (n:ℤ)+z)
  let F (X n : ℕ) (x : ℤ) := lowDigitPart b (lowDigitPairOf M p q X (n+x.toNat))
  have he : ∀ᶠ X in l, lowDigitE X (B X) 1 = 1 := by
    filter_upwards [h.pos.filter_mono hl] with X hX
    exact lowDigitE_one hX
  have hG : ∀ᶠ X in l, ∀ n j, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |G X n j T z| ≤ 1 :=
    Eventually.of_forall fun X _ j T _ _ => hg X j T _
  have hW : ∀ X n, |W X n| ≤ 1 := by
    intro X n
    unfold W
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ =>
      e396_dual_le_one (s j) (R X j) (g X j) (hg X j) _)
  have hwhole : ∀ k : ℕ, ∀ᶠ X in atTop, ∀ n ∈ Icc X (B X+k),
      |lowDigitPart b (lowDigitPairOf M p q X n) * W X n| ≤ C^2 := by
    intro k
    filter_upwards [hm.part h hc hp.pos hq.pos b k] with X hX
    intro n hn
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hW X n)).trans (hX n hn)
  refine e396_distinct_correlation_tendsto_affine l (fun X => lowDigitE X (B X))
    (Eventually.of_forall fun _ => lowDigitE_mono _ _) he s R hR c F G hG _
    (by positivity) (fun k hk => (hm.repeated h hc hp.pos hq.pos b d k hk).filter_mono hl)
    (fun k hk ε hε => (hu.real hp hq hne b k hk ε hε).filter_mono hl) _ ?_
  intro x hx
  have heq : ∀ X n : ℕ, (∏ j, e396_interval_dual (s j) (R X j) (G X n j) (c j*x)) =
      W X (n+x.toNat) := by
    intro X n
    unfold W
    apply Finset.prod_congr rfl
    intro j _
    rw [Nat.cast_add, Int.toNat_of_nonneg hx, mul_add, lowDigitDual_translate]
  simp_rw [heq]
  exact (lowDigitRAvg_stationary h _ (sq_nonneg C) hwhole x.toNat).mono_left hl


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRAvg_parts {B : ℕ → ℕ} {l : Filter ℕ} (f : ℕ → ℕ → ℂ) :
    Tendsto (fun X => lowDigitAvg X (B X) (f X)) l (𝓝 0) ↔
      ∀ b : Bool, Tendsto (fun X => lowDigitRAvg X (B X)
        (fun n => lowDigitPart b (f X n))) l (𝓝 0) := by
  constructor
  · intro h b
    cases b
    · simpa only [lowDigitAvg, lowDigitRAvg, lowDigitPart, Bool.false_eq_true, ite_false,
        Function.comp_def, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re] using (Complex.continuous_re.tendsto 0).comp h
    · simpa only [lowDigitAvg, lowDigitRAvg, lowDigitPart, ite_true, Function.comp_def,
        Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        (add_zero), Complex.zero_im] using (Complex.continuous_im.tendsto 0).comp h
  · intro h
    have hr := (Complex.continuous_ofReal.tendsto 0).comp (h false)
    have hi := (Complex.continuous_ofReal.tendsto 0).comp (h true)
    have ht := hr.add (hi.const_mul Complex.I)
    simp only [Complex.ofReal_zero, mul_zero, add_zero, Function.comp_def] at ht
    apply ht.congr'
    filter_upwards with X
    rw [lowDigitAvg_real, lowDigitAvg_real, ← lowDigitAvg_mul, ← lowDigitAvg_add]
    congr 1
    funext n
    rw [mul_comm Complex.I]
    exact Complex.re_add_im _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPart_mul_real (b : Bool) (z : ℂ) (x : ℝ) :
    lowDigitPart b (z * (x:ℂ)) = lowDigitPart b z * x := by
  cases b <;> simp [lowDigitPart, Complex.mul_re, Complex.mul_im]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitWindow_prod {w : E396Window} {κ : Type} (s : Finset κ)
    (z : κ → w.A) (X : ℕ) (n : ℤ) :
    (∏ j ∈ s, z j : w.A).val X n = ∏ j ∈ s, (z j).val X n := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; rfl
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, ← ih]
    rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitDistinct.word {w : E396Window} {d : ℕ} [Nontrivial (Fin d)]
    {B : ℕ → ℕ} {M : ℕ → ℕ → ℂ} {C : ℝ} (hu : lowDigitDistinct d B M)
    (h : lowDigitLong id B) (hc : 0 ≤ C) (hm : lowDigitBound id B M C)
    {R : (ℕ → ℕ) → Prop} (hR : ∀ L, R L → Tendsto L w.base atTop)
    {κ : Type} [Fintype κ] (z : κ → w.A) (hz : ∀ j, w.Dual d R (z j)) :
    lowDigitPairNullAlong w.base id B
      (fun X n => M X n * (((∏ j, z j : w.A).val X (n:ℤ)):ℂ)) := by
  classical
  intro p q hp hq hne
  unfold E396Window.Dual at hz
  choose s L g hL hg he using hz
  let S := Sum.elim s s
  let H (X : ℕ) := Sum.elim (fun j => L j X) (fun j => L j X)
  let G (X : ℕ) := Sum.elim (fun j => g j X) (fun j => g j X)
  let c : κ ⊕ κ → ℕ := Sum.elim (fun _ => p) (fun _ => q)
  have ht : ∀ j, Tendsto (fun X => H X j) w.base atTop := by
    rintro (j|j) <;> exact hR _ (hL j)
  have hG : ∀ X j T x, |G X j T x| ≤ 1 := by
    intro X
    rintro (j|j) <;> exact hg j X
  have heq : ∀ X n : ℕ, (∏ j, e396_interval_dual (S j) (H X j) (G X j) (c j * (n:ℤ))) =
      (∏ j, z j : w.A).val X (p*n:ℕ) * (∏ j, z j : w.A).val X (q*n:ℕ) := by
    intro X n
    simp only [S,H,G,c,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,
      lowDigitWindow_prod, he, Nat.cast_mul]
  change Tendsto (fun X => lowDigitAvg X (B X) _) w.base (𝓝 0)
  rw [lowDigitRAvg_parts]
  intro b
  apply (hu.dual_real h hc hm hp hq hne b w.cofinal S H ht G hG c).congr'
  filter_upwards with X
  congr 1
  funext n
  rw [heq, ← lowDigitPart_mul_real]
  simp only [lowDigitPairOf, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
  congr 1
  ring


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitSignal (w : E396Window) (f : ℕ → ℕ → ℂ) (C : ℝ) (b : Bool) : w.A :=
  let g (X : ℕ) (n : ℤ) := lowDigitPart b (f X n.toNat)
  ⟨fun X n => if |g X n| ≤ C then g X n else 0,
    w.bdd (f:=fun X n => if |g X n| ≤ C then g X n else 0) |C|
      (fun X n => by split <;> first | exact le_trans ‹_› (le_abs_self _) | simp)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitSignal_value {w : E396Window} {f : ℕ → ℕ → ℂ} {C : ℝ} (b : Bool)
    {X n : ℕ} (hf : ‖f X n‖ ≤ C) :
    (lowDigitSignal w f C b).val X (n:ℤ) = lowDigitPart b (f X n) := by
  have he : |lowDigitPart b (f X n)| ≤ ‖f X n‖ := by
    cases b
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  simp only [lowDigitSignal, Int.toNat_natCast, ite_eq_left (he.trans hf)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.signal_limit {w : E396Window} {B : ℕ → ℕ}
    (hw : w.harmonic B) {f : ℕ → ℕ → ℂ} {C : ℝ} (hf : lowDigitBound id B f C)
    (b : Bool) (x : w.A) :
    Tendsto (fun X => lowDigitRAvg X (B X)
      (fun n => lowDigitPart b (f X n * (x.val X (n:ℤ):ℂ))))
      w.base (𝓝 (w.E (lowDigitSignal w f C b * x))) := by
  refine (hw.limit (lowDigitSignal w f C b * x)).congr' ?_
  filter_upwards [hf.base.filter_mono w.cofinal] with X hX
  unfold lowDigitRAvg
  apply Finset.sum_congr rfl
  intro n hn
  change _ * ((lowDigitSignal w f C b).val X (n:ℤ) * x.val X (n:ℤ)) = _
  rw [lowDigitSignal_value b (hX n hn)]
  simp only [lowDigitPart_mul_real]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.signal_zero {w : E396Window} {B : ℕ → ℕ}
    (hw : w.harmonic B) {f : ℕ → ℕ → ℂ} {C : ℝ} (hf : lowDigitBound id B f C) (x : w.A) :
    Tendsto (fun X => lowDigitAvg X (B X)
      (fun n => f X n * (x.val X (n:ℤ):ℂ))) w.base (𝓝 0) ↔
      ∀ b : Bool, w.E (lowDigitSignal w f C b * x) = 0 := by
  rw [lowDigitRAvg_parts]
  constructor
  · intro ht b
    exact tendsto_nhds_unique (hw.signal_limit hf b x) (ht b)
  · intro ht b
    rw [← ht b]
    exact hw.signal_limit hf b x


                                                                           
                                                                        
                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.marker_tests {w : E396Window} {B : ℕ → ℕ}
    (hw : w.harmonic B) (h : lowDigitLong id B)
    {d : ℕ} [Nontrivial (Fin d)] {R : (ℕ → ℕ) → Prop}
    (hR : ∀ L, R L → Tendsto L w.base atTop)
    {M y : ℕ → ℕ → ℂ} {Y C : ℝ} (hY : 0 ≤ Y) (hc : 0 ≤ C)
    (hy : lowDigitBound id B y Y) (hs : lowDigitStable id B y)
    (hm : lowDigitBound id B M C) (hu : lowDigitDistinct d B M)
    (x : w.A) (hx : x ∈ w.tests d R) :
    Tendsto (fun X => lowDigitAvg X (B X)
      (fun n => (y X n * M X n) * (x.val X (n:ℤ):ℂ))) w.base (𝓝 0) := by
  have hf := hy.mul hm hY
  rw [hw.signal_zero hf x]
  intro b
  refine w.orth d R (lowDigitSignal w (fun X n => y X n * M X n) (Y*C) b) ?_ x hx
  intro κ inst z hz
  suffices hh : Tendsto (fun X => lowDigitAvg X (B X)
      (fun n => (y X n * M X n) * (((∏ j, z j : w.A).val X (n:ℤ)):ℂ))) w.base (𝓝 0) from
    (hw.signal_zero hf _).mp hh b
  have hv : lowDigitBound id B (fun X n => (((∏ j, z j : w.A).val X (n:ℤ)):ℂ)) 1 := by
    intro c _
    refine Eventually.of_forall fun X n _ => ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    simp only [lowDigitWindow_prod, Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
    intro j _
    obtain ⟨s,L,g,_,hg,he⟩ := hz j
    rw [he]
    exact e396_dual_le_one s (L X) (g X) (hg X) _
  have ht := lowDigitKataiAlong w.cofinal h y _ hY (mul_nonneg hc zero_le_one) hy
    (hm.mul hv hc) hs (hu.word h hc hm hR z hz)
  simpa only [id_eq,mul_assoc] using ht


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_shift_tendsto {B : ℕ → ℕ} (h : lowDigitLong id B)
    {f : ℕ → ℕ → ℂ} {C : ℝ} (hc : 0 ≤ C) (hf : lowDigitBound id B f C)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (ht : Tendsto (fun X => lowDigitAvg X (B X) (f X)) l (𝓝 0)) (i : ℕ) :
    Tendsto (fun X => lowDigitAvg X (B X) (fun n => f X (n+i))) l (𝓝 0) := by
  rw [lowDigitRAvg_parts] at ht ⊢
  intro b
  have hpart : ∀ k : ℕ, ∀ᶠ X in atTop, ∀ n ∈ Icc X (B X+k),
      |lowDigitPart b (f X n)| ≤ C := by
    intro k
    filter_upwards [hf.over h Nat.one_pos k] with X hX
    intro n hn
    have hu := hX n hn
    rw [one_mul] at hu
    cases b
    · exact (Complex.abs_re_le_norm _).trans hu
    · exact (Complex.abs_im_le_norm _).trans hu
  have hδ := (lowDigitRAvg_stationary h (fun X n => lowDigitPart b (f X n))
    hc hpart i).mono_left hl
  simpa only [sub_sub_cancel, sub_zero] using (ht b).sub hδ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.marker_tests_shift {w : E396Window} {B : ℕ → ℕ}
    (hw : w.harmonic B) (h : lowDigitLong id B)
    {d : ℕ} [Nontrivial (Fin d)] {R : (ℕ → ℕ) → Prop}
    (hR : ∀ L, R L → Tendsto L w.base atTop)
    {M y : ℕ → ℕ → ℂ} {Y C : ℝ} (hY : 0 ≤ Y) (hc : 0 ≤ C)
    (hy : lowDigitBound id B y Y) (hs : lowDigitStable id B y)
    (hm : lowDigitBound id B M C) (hu : lowDigitDistinct d B M)
    (i : ℕ) (x : w.A) (hx : x ∈ w.tests d R) :
    Tendsto (fun X => lowDigitAvg X (B X)
      (fun n => (y X (n+i) * M X (n+i)) * (x.val X (n:ℤ):ℂ))) w.base (𝓝 0) := by
  have hx' := w.tests_T (hw.stationary h) d R (-(i:ℤ)) x hx
  have ht := hw.marker_tests h hR hY hc hy hs hm hu _ hx'
  obtain ⟨D,hD⟩ := hx'.1
  have hd : 0 ≤ D := (abs_nonneg _).trans (hD 0 0)
  have hg : lowDigitBound id B
      (fun X n => ((w.T (-(i:ℤ)) x).val X (n:ℤ):ℂ)) D := by
    intro c _
    refine Eventually.of_forall fun X n _ => ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hD X _
  have he := lowDigitAvg_shift_tendsto h (mul_nonneg (mul_nonneg hY hc) hd)
    ((hy.mul hm hY).mul hg (mul_nonneg hY hc)) w.cofinal ht i
  simpa only [w.T_apply,Nat.cast_add,add_neg_cancel_right] using he


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitSmoothAt_cast (w : E396Window) (u X n : ℕ) :
    ((w.Y u).val X (n:ℤ):ℂ) = lowDigitSmoothAt u X n := by
  have he (P : Prop) (d e : Decidable P) :
      ((@ite ℝ P d 1 0 : ℝ):ℂ) = @ite ℂ P e 1 0 := by
    rw [Subsingleton.elim e d]
    by_cases h : P
    · rw [ite_eq_left h, ite_eq_left h, Complex.ofReal_one]
    · rw [ite_eq_right h, ite_eq_right h, Complex.ofReal_zero]
  simp only [E396Window.Y,e396_SmoothAt,lowDigitSmoothAt,Int.toNat_natCast]
  exact he _ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.smooth_test_signal {w : E396Window} {B : ℕ → ℕ}
    (hw : w.harmonic B) (h : lowDigitLong id B)
    {d : ℕ} [Nontrivial (Fin d)] {R : (ℕ → ℕ) → Prop}
    (hR : ∀ L, R L → Tendsto L w.base atTop)
    {M : ℕ → ℕ → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (hm : lowDigitBound id B M C) (hu : lowDigitDistinct d B M)
    (u i : ℕ) (x : w.A) (hx : x ∈ w.tests d R) :
    Tendsto (fun X => lowDigitAvg X (B X)
      (fun n => (((w.T (i:ℤ) (w.Y u) * x : w.A).val X (n:ℤ)):ℂ) * M X (n+i)))
      w.base (𝓝 0) := by
  have ht := hw.marker_tests_shift h hR zero_le_one hc (lowDigitSmoothAt_bound u id B)
    (lowDigitSmoothAt_stable u id B) hm hu i x hx
  apply ht.congr'
  filter_upwards with X
  congr 1
  funext n
  change _ = (((w.Y u).val X ((n:ℤ)+i) * x.val X (n:ℤ):ℝ):ℂ) * M X (n+i)
  rw [← Nat.cast_add, Complex.ofReal_mul, lowDigitSmoothAt_cast]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.smooth_test_marker {w : E396Window} {B : ℕ → ℕ}
    (hw : w.harmonic B) (h : lowDigitLong id B)
    {d : ℕ} [Nontrivial (Fin d)] {R : (ℕ → ℕ) → Prop}
    (hR : ∀ L, R L → Tendsto L w.base atTop)
    {v L : ℕ} (a : Fin L → ℤ) (ha : a ≠ 0) (hv : 2*2^d * (L+2) < v)
    (u i : ℕ) (x : w.A) (hx : x ∈ w.tests d R) :
    Tendsto (fun X => lowDigitAvg X (B X)
      (fun n => (((w.T (i:ℤ) (w.Y u) * x : w.A).val X (n:ℤ)):ℂ) *
        lowDigitMarker v (n+i) a)) w.base (𝓝 0) := by
  exact hw.smooth_test_signal h hR (Nat.cast_nonneg v)
    (fun _ _ => Eventually.of_forall fun _ n _ => lowDigitMarker_norm v n a)
    (lowDigitMarker_distinct h a ha hv) u i x hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.smooth_test_markerAt {w : E396Window} {B : ℕ → ℕ}
    (hw : w.harmonic B) (h : lowDigitLong id B) (hB : lowDigitShort B)
    {d : ℕ} [Nontrivial (Fin d)] {R : (ℕ → ℕ) → Prop}
    (hR : ∀ L, R L → Tendsto L w.base atTop)
    {v L : ℕ} (a : Fin L → ℤ) (ha : a ≠ 0) (hv : 2*2^d * (L+2) < v)
    (u i : ℕ) (x : w.A) (hx : x ∈ w.tests d R) :
    Tendsto (fun X => lowDigitAvg X (B X)
      (fun n => (((w.T (i:ℤ) (w.Y u) * x : w.A).val X (n:ℤ)):ℂ) *
        lowDigitMarkerAt v X (n+i) a)) w.base (𝓝 0) := by
  exact hw.smooth_test_signal h hR (by positivity : 0 ≤ 2*((v:ℝ)+1))
    (lowDigitMarkerAt_bound hB a) (lowDigitMarkerAt_distinct h a ha hv) u i x hx


                                              
open Finset Filter Topology

section
open Nat

                                                                      
                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRecip_band {T r : ℕ} (hT : 1 < T) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ T ∧ T ≤ p ^ r) :
    ∑ p ∈ S, T / p ≤ r * T := by
  have hsub : S ⊆ (T !).primeFactors := by
    intro p hp
    obtain ⟨hp', hle, _⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨hp',hp'.dvd_factorial.mpr hle,factorial_ne_zero _⟩
  have hpr : (∏ p ∈ S, p ^ (T / p)) ≤ T ! := by
    calc
      _ ≤ ∏ p ∈ S, p ^ (T !).factorization p := by
        apply Finset.prod_le_prod
        intro p hp
        have hpp := (hs p hp).1
        apply Nat.pow_le_pow_right hpp.pos
        have h := ((Nat.factorization_le_iff_dvd (factorial_ne_zero _) (factorial_ne_zero _)).mpr
          (Nat.factorial_dvd_factorial (Nat.mul_div_le T p))) p
        rw [Nat.factorization_factorial_mul hpp] at h
        omega
      _ ≤ T ! := by
        apply Nat.le_of_dvd (factorial_pos _)
        have h := Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ (T !).factorization p) hsub
        rwa [← Nat.prod_primeFactors_pow_factorization (factorial_ne_zero _)] at h
  apply (Nat.pow_le_pow_iff_right hT).mp
  calc
    T ^ (∑ p ∈ S, T / p) = ∏ p ∈ S, T ^ (T / p) := (prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ p ∈ S, (p ^ r) ^ (T / p) := by
      exact Finset.prod_le_prod (fun p hp => Nat.pow_le_pow_left (hs p hp).2.2 _)
    _ = (∏ p ∈ S, p ^ (T / p)) ^ r := by
      rw [← Finset.prod_pow]
      exact prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm r, pow_mul]
    _ ≤ (T ^ T) ^ r := Nat.pow_le_pow_left (hpr.trans (factorial_le_pow T)) _
    _ = T ^ (r * T) := by rw [← pow_mul, mul_comm T]

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRecip {T r : ℕ} (hT : 1 < T) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ T ∧ T ≤ p ^ r) :
    ∑ p ∈ S, (p:ℝ)⁻¹ ≤ 2*r := by
  have ht := lowDigitRecip_band hT S hs
  have hT' : 0 < (T:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hT'
  rw [Finset.mul_sum]
  trans ∑ p ∈ S, 2 * ((T / p:ℕ):ℝ)
  · apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpp,hle,_⟩ := hs p hp
    have hu : T ≤ 2*(T/p)*p := by
      have hx := Nat.lt_mul_div_succ T hpp.pos
      have hy : 1 ≤ T / p := (Nat.one_le_div_iff hpp.pos).mpr hle
      rw [mul_comm _ p]
      exact hx.le.trans (Nat.mul_le_mul_left p (by omega))
    rw [← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast hpp.pos)]
    exact_mod_cast hu
  · rw [← Finset.mul_sum, ← Nat.cast_sum]
    have he : (((∑ p ∈ S, T/p : ℕ)):ℝ) ≤ (r:ℝ)*T := by exact_mod_cast ht
    linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lowDigitCrossPrimes (v X : ℕ) : Finset ℕ :=
  (Icc 1 (X^2)).filter (fun p => p.Prime ∧ X < p^v)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCrossPrimes_recip (v X : ℕ) (hX : 1 < X) :
    ∑ p ∈ lowDigitCrossPrimes v X, (p:ℝ)⁻¹ ≤ 4*v := by
  rw [show (4:ℝ)*v = 2*((v*2:ℕ):ℝ) by push_cast; ring]
  apply lowDigitRecip (Nat.one_lt_pow (by decide : 2 ≠ 0) hX)
  intro p hp
  obtain ⟨hle,hp',hgt⟩ := mem_filter.mp hp
  exact ⟨hp', (mem_Icc.mp hle).2, by rw [pow_mul]; exact Nat.pow_le_pow_left hgt.le _⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitCross (v c p n : ℕ) : ℝ :=
  if p ∣ n ∧ n < p^v ∧ p^v ≤ c*n then 1 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCross_nonneg (v c p n : ℕ) : 0 ≤ lowDigitCross v c p n := by
  unfold lowDigitCross
  split <;> norm_num


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCross_sum {X B v c p : ℕ} (hX : 0 < X) (hv : 0 < v) (hp : 0 < p) :
    ∑ n ∈ Ico X B, (n:ℝ)⁻¹ * lowDigitCross v c p n ≤ c * (p:ℝ)⁻¹ := by
  let S := (Ico X B).filter (fun n => p ∣ n ∧ n < p^v ∧ p^v ≤ c*n)
  have he : p^(v-1)*p = p^v := by rw [← pow_succ, Nat.sub_add_cancel hv]
  have hcard : S.card ≤ p^(v-1) := by
    rw [← Finset.card_range (p^(v-1))]
    apply Finset.card_le_card_of_injOn (fun n => n / p)
    · intro n hn
      change n / p ∈ range (p^(v-1))
      rw [mem_range,Nat.div_lt_iff_lt_mul hp,he]
      exact (mem_filter.mp hn).2.2.1
    · intro n hn m hm heq
      have h₁ := Nat.div_mul_cancel (mem_filter.mp hn).2.1
      have h₂ := Nat.div_mul_cancel (mem_filter.mp hm).2.1
      change n / p = m / p at heq
      rw [heq] at h₁
      exact h₁.symm.trans h₂
  have heq : ∑ n ∈ Ico X B, (n:ℝ)⁻¹ * lowDigitCross v c p n =
      ∑ n ∈ S, (n:ℝ)⁻¹ := by
    simp only [lowDigitCross,mul_ite,mul_one,mul_zero,S,Finset.sum_filter]
  rw [heq]
  refine (Finset.sum_le_card_nsmul _ _ ((c:ℝ) / ((p^v:ℕ):ℝ)) ?_).trans ?_
  · intro n hn
    obtain ⟨hl,_,_,hu⟩ := mem_filter.mp hn
    have hn' := hX.trans_le (mem_Ico.mp hl).1
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hu
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard :
      (S.card:ℝ) ≤ ((p^(v-1):ℕ):ℝ)) (by positivity : 0 ≤ (c:ℝ) / ((p^v:ℕ):ℝ))).trans ?_
    rw [← he,Nat.cast_mul]
    exact le_of_eq (by field_simp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitCrossTotal (v X c n : ℕ) : ℝ :=
  ∑ p ∈ lowDigitCrossPrimes v X, lowDigitCross v c p n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCrossTotal_nonneg (v X c n : ℕ) : 0 ≤ lowDigitCrossTotal v X c n :=
  Finset.sum_nonneg fun _ _ => lowDigitCross_nonneg _ _ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCrossTotal_sum {X v : ℕ} (hX : 1 < X) (hv : 0 < v) (B c : ℕ) :
    ∑ n ∈ Ico X B, (n:ℝ)⁻¹ * lowDigitCrossTotal v X c n ≤ (c:ℝ) * (4*v) := by
  simp only [lowDigitCrossTotal,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lowDigitCrossPrimes_recip v X hX)
    (Nat.cast_nonneg c))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  exact lowDigitCross_sum (Nat.zero_lt_of_lt hX) hv (mem_filter.mp hp).2.1.pos

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCrossTotal_limit {v : ℕ} (hv : 0 < v) {B : ℕ → ℕ}
    (h : lowDigitLong id B) (c : ℕ) :
    Tendsto (fun X => lowDigitRAvg X (B X) (lowDigitCrossTotal v X c))
      atTop (𝓝 0) := by
  have ht := h.const_div_atTop ((c:ℝ) * (4*v))
  apply squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (lowDigitWeightAB_nonneg _ _ _) (lowDigitCrossTotal_nonneg _ _ _ _)) _ ht
  filter_upwards [eventually_gt_atTop 1] with X hX
  simp only [lowDigitWeightAB,div_mul_eq_mul_div,← Finset.sum_div,id_eq]
  exact div_le_div_of_nonneg_right (lowDigitCrossTotal_sum hX hv _ _)
    (lowDigitHarm_nonneg _ _)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCrossTotal_ge {n X : ℕ} (v c : ℕ) (hl : X ≤ n) (hu : n ≤ X^2) :
    ∑ p ∈ n.primeFactors, lowDigitCross v c p n ≤ lowDigitCrossTotal v X c n := by
  let S := n.primeFactors.filter (fun p => X < p^v)
  have he : ∑ p ∈ n.primeFactors, lowDigitCross v c p n = ∑ p ∈ S, lowDigitCross v c p n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hps
    have hsmall : p^v ≤ X := le_of_not_gt (fun h => hps (mem_filter.mpr ⟨hp,h⟩))
    exact ite_eq_right (fun hs => hs.2.1.not_ge (hsmall.trans hl))
  rw [he]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun p _ _ => lowDigitCross_nonneg v c p n)
  intro p hp
  obtain ⟨hp',hgt⟩ := mem_filter.mp hp
  obtain ⟨hpp,hd,hn⟩ := Nat.mem_primeFactors.mp hp'
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.pos,(Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hu⟩,
    hpp,hgt⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCross_local {v n c p : ℕ} (hc : 0 < c) (hd : p ∣ n) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(if p^v ≤ c*n ∧ c*n < p^(v+1) then z else 0) -
       (if p^v ≤ n ∧ n < p^(v+1) then z else 0)‖ ≤
      lowDigitCross v c p n + lowDigitCross (v+1) c p n := by
  have hn := Nat.le_mul_of_pos_left n hc
  have he := add_nonneg (lowDigitCross_nonneg v c p n) (lowDigitCross_nonneg (v+1) c p n)
  by_cases ha : p^v ≤ c*n ∧ c*n < p^(v+1)
  · rw [ite_eq_left ha]
    by_cases hb : p^v ≤ n ∧ n < p^(v+1)
    · rw [ite_eq_left hb, sub_self, norm_zero]
      exact he
    · have hlt : n < p^v := lt_of_not_ge (fun h => hb ⟨h,hn.trans_lt ha.2⟩)
      have h1 : lowDigitCross v c p n = 1 := ite_eq_left ⟨hd,hlt,ha.1⟩
      rw [ite_eq_right hb, sub_zero, h1]
      exact hz.trans (le_add_of_nonneg_right (lowDigitCross_nonneg _ _ _ _))
  · rw [ite_eq_right ha]
    by_cases hb : p^v ≤ n ∧ n < p^(v+1)
    · have hgt : p^(v+1) ≤ c*n := le_of_not_gt (fun h => ha ⟨hb.1.trans hn,h⟩)
      have h1 : lowDigitCross (v+1) c p n = 1 := ite_eq_left ⟨hd,hb.2,hgt⟩
      rw [ite_eq_left hb, zero_sub, norm_neg, h1]
      exact hz.trans (le_add_of_nonneg_left (lowDigitCross_nonneg _ _ _ _))
    · rw [ite_eq_right hb, sub_self, norm_zero]
      exact he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitPhaseList {L : ℕ} (v c n : ℕ) (a : Fin L → ℤ) : ℂ :=
  ∑ p ∈ lowDigitBin v n, lowDigitChar (lowDigitPhase n p a)^c

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarker_mismatch {v c n X L : ℕ} (a : Fin L → ℤ) (hc : 0 < c)
    (hX : c^(v+1) ≤ X) (hl : X ≤ n) (hu : n ≤ X^2) :
    ‖lowDigitMarker v (c*n) a - lowDigitPhaseList v c n a‖ ≤
      lowDigitCrossTotal v X c n + lowDigitCrossTotal (v+1) X c n := by
  have he : c^(v+1) ≤ c*n := hX.trans (hl.trans (Nat.le_mul_of_pos_left _ hc))
  rw [← lowDigitMarkerAt_self, lowDigitMarkerAt_shared a hc he, lowDigitPhaseList,
    lowDigitBinAt, lowDigitBin, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (add_le_add
    (lowDigitCrossTotal_ge v c hl hu) (lowDigitCrossTotal_ge (v+1) c hl hu)))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  exact lowDigitCross_local hc (Nat.mem_primeFactors.mp hp).2.1 _
    (by simp only [norm_pow,lowDigitChar_norm,one_pow,le_refl])


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRAvg_nonneg {A B : ℕ} (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    0 ≤ lowDigitRAvg A B f :=
  Finset.sum_nonneg fun n _ => mul_nonneg (lowDigitWeightAB_nonneg A B n) (hf n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRAvg_mono {A B : ℕ} {f g : ℕ → ℝ} (h : ∀ n ∈ Ico A B, f n ≤ g n) :
    lowDigitRAvg A B f ≤ lowDigitRAvg A B g :=
  Finset.sum_le_sum fun n hn =>
    mul_le_mul_of_nonneg_left (h n hn) (lowDigitWeightAB_nonneg A B n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRAvg_add (A B : ℕ) (f g : ℕ → ℝ) :
    lowDigitRAvg A B (fun n => f n + g n) = lowDigitRAvg A B f + lowDigitRAvg A B g := by
  simp only [lowDigitRAvg,mul_add,Finset.sum_add_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRAvg_sum {ι : Type*} (A B : ℕ) (s : Finset ι) (V : ι → ℕ → ℝ) :
    lowDigitRAvg A B (fun n => ∑ i ∈ s, V i n) = ∑ i ∈ s, lowDigitRAvg A B (V i) := by
  simp only [lowDigitRAvg,Finset.mul_sum]
  exact Finset.sum_comm

                                                                       
                                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarker_dilate_limit {v c L : ℕ} (a : Fin L → ℤ) (hv : 0 < v) (hc : 0 < c)
    {B : ℕ → ℕ} (h : lowDigitLong id B) (hB : ∀ᶠ X in atTop, B X ≤ X^2) :
    Tendsto (fun X => lowDigitRAvg X (B X)
      (fun n => ‖lowDigitMarker v (c*n) a - lowDigitPhaseList v c n a‖)) atTop (𝓝 0) := by
  have ht := (lowDigitCrossTotal_limit hv h c).add
    (lowDigitCrossTotal_limit (Nat.succ_pos v) h c)
  rw [zero_add] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => lowDigitRAvg_nonneg _ (fun _ =>
    norm_nonneg _)) _ ht
  filter_upwards [hB, eventually_ge_atTop (c^(v+1))] with X hu hX
  rw [← lowDigitRAvg_add]
  apply lowDigitRAvg_mono
  intro n hn
  exact lowDigitMarker_mismatch a hc hX (mem_Ico.mp hn).1 ((mem_Ico.mp hn).2.le.trans hu)


                                                             
open Finset Filter Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMoving_comparison {v L X n : ℕ} (a : Fin L → ℤ) (V : ℕ → ℕ → ℝ)
    (S : Finset ℕ) (hp : ∀ p ∈ S, 0 < p) (hV : ∀ p ∈ S, ‖(V X (p*n):ℂ)‖ ≤ 1) :
    ‖∑ p ∈ S, (p:ℂ)⁻¹ * (lowDigitMarker v (p*n) a * (V X (p*n):ℂ))‖ ≤
      ‖∑ p ∈ S, (p:ℂ)⁻¹ * (lowDigitPhaseList v p n a * (V X (p*n):ℂ))‖ +
      ∑ p ∈ S, ‖lowDigitMarker v (p*n) a - lowDigitPhaseList v p n a‖ := by
  let f (p : ℕ) := (p:ℂ)⁻¹ * (lowDigitMarker v (p*n) a * (V X (p*n):ℂ))
  let g (p : ℕ) := (p:ℂ)⁻¹ * (lowDigitPhaseList v p n a * (V X (p*n):ℂ))
  have he : ∑ p ∈ S, f p = (∑ p ∈ S, g p) + ∑ p ∈ S, (f p - g p) := by
    rw [Finset.sum_sub_distrib, add_sub_cancel]
  change ‖∑ p ∈ S, f p‖ ≤ ‖∑ p ∈ S, g p‖ + _
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
  apply Finset.sum_le_sum
  intro p hps
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p from hp p hps)
  dsimp [f,g]
  rw [← mul_sub, ← sub_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hp')).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hV p hps))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMoving_cost {v L : ℕ} {B : ℕ → ℕ} (h : lowDigitLong id B)
    (hB : ∀ᶠ X in atTop, B X ≤ X^2) (a : Fin L → ℤ) (hv : 0 < v)
    (S : Finset ℕ) (hp : ∀ p ∈ S, 0 < p) :
    Tendsto (fun X => lowDigitRAvg X (B X)
      (fun n => ∑ p ∈ S, ‖lowDigitMarker v (p*n) a - lowDigitPhaseList v p n a‖))
        atTop (𝓝 0) := by
  simp_rw [lowDigitRAvg_sum]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (a:=fun _ => (0:ℝ)) S
    (fun p hps => lowDigitMarker_dilate_limit a hv (hp p hps) h hB)

                                                                          
                                                                        
                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarker_fourth {l : Filter ℕ} (hl : l ≤ atTop) {v L p₀ : ℕ} {B : ℕ → ℕ}
    (h : lowDigitLong id B) (hB : lowDigitShort B) (a : Fin L → ℤ) (hv : 0 < v)
    (y : ℕ → ℕ → ℂ) {Y : ℝ} (hY : 0 ≤ Y) (hy : lowDigitBound id B y Y)
    (hs : lowDigitStable id B y) (V : ℕ → ℕ → ℝ)
    (hV : lowDigitBound id B (fun X n => (V X n : ℂ)) 1)
    (hn : fourthNullAlong l id B p₀ (fun p X n => V X (p*n))) :
    Tendsto (fun X => lowDigitAvg X (B X)
      (fun n => y X n * (lowDigitMarker v n a * (V X n : ℂ)))) l (𝓝 0) := by
  let z (p X n : ℕ) := lowDigitPhaseList v p n a * (V X (p*n):ℂ)
  have hb : fourthBoundAlong l id B p₀ (fun p X n => V X (p*n)) := by
    intro p hp _
    simpa only [Complex.norm_real,Real.norm_eq_abs] using
      (hV.dilate hp.pos).filter_mono hl
  have hph : fourthPhaseFormAlong l id B p₀ v (fun p X n => V X (p*n)) z := by
    intro S _
    refine Eventually.of_forall fun X n _ _ => ?_
    exact ⟨lowDigitBin v n, fun j => lowDigitChar (lowDigitPhase n j a),
      lowDigitBin_card v n, fun _ _ => (lowDigitChar_norm _).le, fun _ _ => rfl⟩
  have hm : lowDigitBound id B (fun _ n => lowDigitMarker v n a) v :=
    fun _ _ => Eventually.of_forall fun _ n _ => lowDigitMarker_norm v n a
  obtain ⟨K,hK⟩ := fourth_insertion_bound_along hl h hb hn hph
  refine lowDigitInsertionAlong hl h p₀ y _ hY (by positivity : 0 ≤ (v:ℝ)*1) hy
    (hm.mul hV (Nat.cast_nonneg v)) hs ⟨K+1, ?_⟩
  intro S hS
  have hp : ∀ p ∈ S, 0 < p := fun p hps => (hS p hps).1.pos
  have hB' : ∀ᶠ X in atTop, B X ≤ X^2 := by simpa only [one_mul] using hB 1
  have herr := (lowDigitMoving_cost h hB' a hv S hp).eventually (gt_mem_nhds zero_lt_one)
  have hVS : ∀ᶠ X in atTop, ∀ p ∈ S, ∀ n ∈ Ico X (B X), ‖(V X (p*n):ℂ)‖ ≤ 1 :=
    (Finset.eventually_all S).mpr fun p hps => hV.dilate (hp p hps)
  filter_upwards [hK S hS, herr.filter_mono hl, hVS.filter_mono hl] with X hKX heX hVX
  refine le_trans ?_ (add_le_add hKX (le_of_lt heX))
  simp only [id_eq]
  rw [← lowDigitRAvg_add]
  apply lowDigitRAvg_mono
  intro n hn'
  exact lowDigitMoving_comparison a V S hp (fun p hps => hVX p hps n hn')
end

                     
section
open Filter Topology Finset

                                                                   
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.affineNull.smooth_uniform_marker
    {w : E396Window} {B : ℕ → ℕ} (hw : w.harmonic B)
    (h : lowDigitLong id B) (hB : lowDigitShort B)
    {d₀ : ℕ} {stable orth : w.A → Prop} (hl : w.affineNull d₀ stable orth)
    {K j : ℕ} (hj : j < K) {I : Finset ℕ} (hI : I ⊆ (range K).erase j) (hd₀ : 4 * I.card ≤ d₀)
    {f : ℕ → w.A} (hb : ∀ i ∈ I, ∀ X n, |(f i).val X n| ≤ 1)
    (hs : ∀ i ∈ I, ∀ r : ℕ, 1 ≤ r → r ≤ 4 → stable (f i ^ r))
    (ho : ∃ i ∈ I, orth (f i)) {v L : ℕ} (a : Fin L → ℤ) (hv : 0 < v) (u : ℕ) :
    w.markerNull B j v a
      (w.T (j:ℤ) (w.Y u) * ∏ i ∈ I, w.T (i:ℤ) (f i)) := by
  have hn := hl.fourth hw hj hI hd₀ hb hs ho
  have hV : lowDigitBound id B (fun X n => (w.nearby I j f X n : ℂ)) 1 := by
    intro c _
    refine Eventually.of_forall fun X n _ => ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact E396Window.nearby_le hb X n
  have hM : lowDigitBound id B (fun _ n => lowDigitMarker v n a) v :=
    fun _ _ => Eventually.of_forall fun _ n _ => lowDigitMarker_norm v n a
  have hy := lowDigitSmoothAt_bound u id B
  have ht := lowDigitMarker_fourth w.cofinal h hB a hv _ zero_le_one hy
    (lowDigitSmoothAt_stable u id B) (w.nearby I j f) hV hn
  have he := lowDigitAvg_shift_tendsto h (by positivity)
    (hy.mul (hM.mul hV (Nat.cast_nonneg v)) zero_le_one) w.cofinal ht j
  refine he.congr' ?_
  filter_upwards with X
  congr 1
  funext n
  change _ = (((w.Y u).val X ((n:ℤ)+j) * (∏ i ∈ I, w.T (i:ℤ) (f i)).val X n : ℝ):ℂ) *
    lowDigitMarker v (n+j) a
  rw [← Nat.cast_add, Complex.ofReal_mul, lowDigitSmoothAt_cast, w.eval_prod]
  have hi (i : ℕ) : ((n+j:ℕ):ℤ) + (i-j : ℤ) = (n:ℤ)+i := by omega
  simp only [nearby,hi,w.T_apply]
  ring


                                                                   
                                                                        
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.affineNull.smooth_block_marker
    {w : E396Window} {B : ℕ → ℕ} (hw : w.harmonic B)
    (h : lowDigitLong id B) (hB : lowDigitShort B)
    {d₀ : ℕ} {stable orth : w.A → Prop} (hl : w.affineNull d₀ stable orth)
    {K j : ℕ} (hj : j ∈ range K) (hd₀ : 4 * (K-1) ≤ d₀)
    {d : ℕ} [Nontrivial (Fin d)] {R : (ℕ → ℕ) → Prop}
    (hR : ∀ L, R L → Tendsto L w.base atTop)
    {u : ℕ} {F : w.A} (hF : w.isEstimator (w.tests d R) F)
    (hsF : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → stable (F ^ r))
    (hsU : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → stable ((w.Y u - F) ^ r))
    (ho : orth (w.Y u - F)) {v L : ℕ} (a : Fin L → ℤ) (ha : a ≠ 0)
    (hv : 2*2^d * (L+2) < v) :
    Tendsto (fun X => lowDigitAvg X (B X) (fun n =>
      ((∏ i ∈ range K, w.T (i:ℤ) (w.Y u)).val X n : ℂ) * lowDigitMarker v (n+j) a))
      w.base (𝓝 0) := by
  refine E396Window.markerNull.expand hj F ?_ ?_
  · apply hw.smooth_test_marker h hR a ha hv u j
    exact (w.tests d R).prod_mem fun i _ => w.tests_T (hw.stationary h) d R i F hF.1
  intro f hf hx
  have hb : ∀ i ∈ (range K).erase j, ∀ X n, |(f i).val X n| ≤ 1 := by
    intro i hi X n
    have hF0 : 0 ≤ F.val X n := hF.2.1 X n
    have hF1 : F.val X n ≤ 1 := hF.2.2 X n
    rcases hf _ hi with hi | hi
    · have hY0 : 0 ≤ (w.Y u).val X n := (w.Y_unit u).1 X n
      have hY1 : (w.Y u).val X n ≤ 1 := (w.Y_unit u).2 X n
      rw [hi]
      change |(w.Y u).val X n - F.val X n| ≤ 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [hi,abs_of_nonneg hF0]
      exact hF1
  have hs : ∀ i ∈ (range K).erase j, ∀ r : ℕ, 1 ≤ r → r ≤ 4 → stable (f i ^ r) := by
    intro i hi
    rcases hf i hi with he | he
    · rw [he]; exact hsU
    · rw [he]; exact hsF
  have hu : ∃ i ∈ (range K).erase j, orth (f i) := by
    obtain ⟨i,hi,he⟩ := hx
    exact ⟨i,hi,he.symm ▸ ho⟩
  have hc : 4 * ((range K).erase j).card ≤ d₀ := by
    rw [card_erase_of_mem hj,card_range]
    exact hd₀
  exact hl.smooth_uniform_marker hw h hB (mem_range.mp hj) (by exact subset_rfl)
    hc hb hs hu a (lt_of_le_of_lt (by positivity) hv) u


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_marker_length {d b u v : ℕ} (hb : 4 * 2^d ≤ b)
    (hu : 2 * b < u) (hv : u ≤ v) : 2*2^d * (v / b + 2) < v := by
  have he := (Nat.mul_le_mul_right (v / b) hb).trans (Nat.mul_div_le v b)
  rw [Nat.mul_assoc 4] at he
  rw [Nat.mul_add, Nat.mul_assoc 2]
  omega

                                                                      
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.affineNull.blockLaw
    {w : E396Window} {B : ℕ → ℕ} (hw : w.harmonic B)
    (h : lowDigitLong id B) (hB : lowDigitShort B)
    {d₀ : ℕ} {stable orth : w.A → Prop} (hl : w.affineNull d₀ stable orth)
    {K b u : ℕ} (hd₀ : 4 * (K-1) ≤ d₀)
    {d : ℕ} [Nontrivial (Fin d)] {R : (ℕ → ℕ) → Prop}
    (hb : 4 * 2^d ≤ b) (hu : 2 * b < u) (hR : ∀ L, R L → Tendsto L w.base atTop)
    {F : w.A} (hF : w.isEstimator (w.tests d R) F)
    (hsF : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → stable (F ^ r))
    (hsU : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → stable ((w.Y u - F) ^ r))
    (ho : orth (w.Y u - F)) (hp : 0 < w.E (∏ i ∈ range K, w.T (i:ℤ) (w.Y u))) :
    w.blockLaw B K b u := by
  refine ⟨hp, ?_⟩
  intro j hj v hv a ha
  exact hl.smooth_block_marker hw h hB hj hd₀ hR hF hsF hsU ho a
    (lowDigitFreq_mem ha).1 (e396_marker_length hb hu hv)
end

                      
section
open Filter Topology Finset

                                                                 
                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.affineNull.shift_zero
    {w : E396Window} (hw : w.stationary) {d₀ : ℕ} {stable orth : w.A → Prop}
    (hl : w.affineNull d₀ stable orth) (I : Finset ℤ) (hI : I.card ≤ d₀)
    (f : ℤ → w.A) (hb : ∀ i ∈ I, ∀ X n, |(f i).val X n| ≤ 1)
    (hs : ∀ i ∈ I, stable (f i)) (ho : ∃ i ∈ I, orth (f i)) :
    w.E (∏ i ∈ I, w.T i (f i)) = 0 := by
  obtain ⟨i,hi,ho⟩ := ho
  have hn : I.Nonempty := ⟨i,hi⟩
  let c := 1 - I.min' hn
  let a (_ : ↥I) := (1:ℕ)
  let b (i : ↥I) := c + i.val
  have hcard : Fintype.card ↥I ≤ d₀ := by rwa [Fintype.card_coe]
  have hne (j : ↥I) : b j ≠ 0 := by
    have := I.min'_le j.val j.property
    dsimp [b,c]
    omega
  have hinj (j k : ↥I) (e : b j * (a k:ℤ) = b k * (a j:ℤ)) : j = k := by
    simp only [a,b,Nat.cast_one,mul_one,add_right_inj] at e
    exact Subtype.ext e
  have ht := hl ↥I (fun j => f j) a b hcard (fun _ => Nat.one_pos) hne hinj
    (fun j => hb _ j.property) (fun j => hs _ j.property) ⟨⟨i,hi⟩,ho⟩
  rw [← w.T_invariant hw c]
  refine tendsto_nhds_unique (w.limit _) (ht.congr' ?_)
  filter_upwards with X
  refine congrArg (w.avg X) ?_
  funext n
  simp only [a,b,Nat.cast_one,one_mul,w.T_apply,w.eval_prod,add_assoc]
  rw [← prod_coe_sort I]

                                                                       
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.affineNull.shiftProduct
    {w : E396Window} (hw : w.stationary) {d₀ : ℕ} {stable orth : w.A → Prop}
    (hl : w.affineNull d₀ stable orth) (I : Finset ℤ) (hI : I.card ≤ d₀)
    {Y F : w.A} (hY : 0 ≤ Y ∧ Y ≤ 1) (hF : 0 ≤ F ∧ F ≤ 1)
    (hsF : stable F) (hsU : stable (Y-F)) (ho : orth (Y-F)) :
    w.E (∏ i ∈ I, w.T i Y) = w.E (∏ i ∈ I, w.T i F) := by
  let U (i : ℤ) := w.T i (Y - F)
  let P (i : ℤ) := w.T i F
  have he (i : ℤ) : w.T i Y = U i + P i := by simp [U,P]
  simp_rw [he]
  rw [Finset.prod_add, map_sum, Finset.sum_eq_single (∅ : Finset ℤ)]
  · simp [P]
  · intro S hS hne
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hs : S ⊆ I := mem_powerset.mp hS
    have hprod := Finset.prod_piecewise I S U P
    rw [Finset.inter_eq_right.mpr hs] at hprod
    rw [← hprod]
    let f := fun j => if j ∈ S then Y-F else F
    have hfun (j : ℤ) : S.piecewise U P j = w.T j (f j) := by
      by_cases hj : j ∈ S <;> simp [Finset.piecewise,hj,f,U,P]
    simp_rw [hfun]
    refine hl.shift_zero hw I hI f ?_ ?_ ?_
    · intro j _ X n
      have hF0 : 0 ≤ F.val X n := hF.1 X n
      have hF1 : F.val X n ≤ 1 := hF.2 X n
      have hY0 : 0 ≤ Y.val X n := hY.1 X n
      have hY1 : Y.val X n ≤ 1 := hY.2 X n
      dsimp [f]
      split
      · change |Y.val X n - F.val X n| ≤ 1
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [abs_of_nonneg hF0]
        exact hF1
    · intro j _
      dsimp [f]
      split <;> assumption
    · exact ⟨i,hs hi,by simpa only [f,ite_eq_left hi] using ho⟩
  · intro h
    exact (h (mem_powerset.mpr (empty_subset _))).elim


                                                                 
                                                                          
                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.affineNull.positive
    {w : E396Window} (hw : w.stationary) {d₀ : ℕ} {stable orth : w.A → Prop}
    (hl : w.affineNull d₀ stable orth) {K u d : ℕ} (hK : K ≤ d₀)
    {R : (ℕ → ℕ) → Prop} {F : w.A} (hF : w.isEstimator (w.tests d R) F)
    (hsF : stable F) (hsU : stable (w.Y u-F)) (ho : orth (w.Y u-F))
    (hproj : ∀ z ∈ w.tests d R, w.E ((w.Y u - F) * z) = 0)
    {μ l : ℝ} (hμ : 0 < μ) (hl' : 0 < l)
    (hbands : ∀ S ∈ w.tests d R, 0 ≤ S ∧ S ≤ 1 → ∀ N : ℕ, ∃ J : ℕ, N < J ∧
        Nonempty (Erdos389EntropyBands w.E (w.Y u) S μ l J)) :
    0 < w.E (∏ i ∈ range K, w.T (i:ℤ) (w.Y u)) := by
  let I := (range K).image (fun i : ℕ => (i:ℤ))
  have hI : I.card ≤ d₀ := card_image_le.trans (by rwa [card_range])
  have he := hl.shiftProduct hw I hI (w.Y_unit u) hF.2 hsF hsU ho
  have hp := erdos389_entropy_positive_shift w.E w.E_mono w.E_one w.sq_nonneg (w.Y u) F
    μ l hμ hl' (w.Y_unit u) hF.2 (w.tests d R) hF.1 hproj w.T w.T_mono (w.T_invariant hw)
    (fun i => w.T_back i F) (w.tests_T hw d R) hbands I he
  unfold I at hp
  rw [Finset.prod_image] at hp
  · exact hp
  · intro i _ j _ he
    exact Int.ofNat_injective he


                                                                    
                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.affineNull.blockLaw_of_entropy
    {w : E396Window} {B : ℕ → ℕ} (hw : w.harmonic B)
    (h : lowDigitLong id B) (hB : lowDigitShort B)
    {d₀ : ℕ} {stable orth : w.A → Prop} (hl : w.affineNull d₀ stable orth)
    {K b u : ℕ} (hK : K ≤ d₀) (hd₀ : 4 * (K-1) ≤ d₀)
    {d : ℕ} [Nontrivial (Fin d)] {R : (ℕ → ℕ) → Prop}
    (hb : 4 * 2^d ≤ b) (hu : 2 * b < u) (hR : ∀ L, R L → Tendsto L w.base atTop)
    {F : w.A} (hF : w.isEstimator (w.tests d R) F)
    (hsF : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → stable (F ^ r))
    (hsU : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → stable ((w.Y u - F) ^ r))
    (ho : orth (w.Y u - F))
    (hproj : ∀ z ∈ w.tests d R, w.E ((w.Y u - F) * z) = 0)
    {μ l : ℝ} (hμ : 0 < μ) (hl' : 0 < l)
    (hbands : ∀ S ∈ w.tests d R, 0 ≤ S ∧ S ≤ 1 → ∀ N : ℕ, ∃ J : ℕ, N < J ∧
        Nonempty (Erdos389EntropyBands w.E (w.Y u) S μ l J)) :
    w.blockLaw B K b u := by
  have hsF' : stable F := by simpa only [pow_one] using hsF 1 le_rfl (by decide)
  have hsU' : stable (w.Y u - F) := by simpa only [pow_one] using hsU 1 le_rfl (by decide)
  have hp := hl.positive (hw.stationary h) hK hF hsF' hsU' ho hproj hμ hl' hbands
  exact hl.blockLaw hw h hB hd₀ hb hu hR hF hsF hsU ho hp
end

            
section
open Filter Topology Finset

section

variable {w : E396Window} {x F Y : w.A} {d c u : ℕ} {R : (ℕ → ℕ) → Prop} {B : ℕ → ℕ}

                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.empty_stretch_sq (hw : w.harmonic B) (h : lowDigitLong id B)
    (hc : 0 < c) (he : ¬ ∃ L, R L) (hx : x ∈ w.tests d R) :
    w.E ((w.stretch c x hx.1 - x)^2) = 0 := by
  let V := w.stretch c x hx.1
  have hb : w.bounded x := hx.1
  have hconst (z : w.A) (hz : z ∈ w.duals d R) :
      ∀ X (n:ℤ), z.val X (c*n) = z.val X n := by
    induction hz using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨_,L,_,hL,_⟩ := ha
      exact False.elim (he ⟨L,hL⟩)
    | algebraMap r => exact fun _ _ => rfl
    | add a b _ _ ha hb => exact fun X n => congrArg₂ (·+·) (ha X n) (hb X n)
    | mul a b _ _ ha hb => exact fun X n => congrArg₂ (·*·) (ha X n) (hb X n)
  apply le_antisymm _ (w.E_sq _)
  by_contra! hpos
  obtain ⟨a,ha,ha'⟩ := hx.2 (w.E ((V-x)^2)/(2*(c+1:ℝ))) (by unfold V; positivity)
  have heq : V - a = w.stretch c (x-a) (hb.minus (w.duals_bdd d R a ha)) := by
    apply Subtype.ext
    ext X n
    change x.val X (c*n) - a.val X n = x.val X (c*n) - a.val X (c*n)
    rw [hconst _ ha X n]
  have hq := w.E_triangle V a x
  rw [heq,sub_sq_comm a x] at hq
  have he' := (lt_div_iff₀ (by positivity : 0 < 2*(c+1:ℝ))).mp ha'
  have hbq := hw.stretch_sq h hc (hb.minus (w.duals_bdd d R a ha))
  exact (not_lt_of_ge hq) (by nlinarith only [he',hbq])

                                                                          
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.project_stretch_sq (hw : w.harmonic B) (h : lowDigitLong id B)
    (hR : w.scaleClosed R c) (hc : 0 < c) (hd : 2 ≤ d) (hY : w.bounded Y)
    (hy : ∀ᶠ X in w.base, ∀ n : ℤ, Y.val X (c*n) = Y.val X n)
    (hF : F ∈ w.tests d R) (hproj : ∀ z ∈ w.tests d R, w.E ((Y-F)*z) = 0) :
    w.E ((w.stretch c F hF.1 - F)^2) = 0 := by
  by_cases hne : ∃ L, R L
  · have hb : w.bounded F := hF.1
    let V := w.stretch c F hb
    let A := V - F
    have hA : A ∈ w.tests d R :=
      (w.tests d R).sub_mem (hw.tests_stretch h hR hc hF) hF
    have hL := hw.tests_liftMul h hR hc hd hne hA
    have he := hw.adjoint h hc (hY.minus hb) (show w.bounded A from hA.1)
    rw [hproj _ hL,mul_zero] at he
    have he' : w.E ((Y - V)*A) = 0 := by
      refine Eq.trans (E396Window.E_ev_eq ?_) he
      filter_upwards [hy] with X hX
      intro n
      change (Y.val X n - F.val X (c*n)) * A.val X n =
        (Y.val X (c*n) - F.val X (c*n)) * A.val X n
      rw [hX]
    change w.E (A^2) = 0
    rw [show A^2 = (Y-F)*A - (Y-V)*A by unfold A; ring, map_sub, hproj _ hA, he', sub_zero]
  · exact hw.empty_stretch_sq h hc hne hF

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.abs_limit_zero (hx : w.bounded x) (h0 : w.E (x^2) = 0) :
    Tendsto (fun X => w.avg X (fun n => |x.val X n|)) w.base (𝓝 0) := by
  obtain ⟨C,hC⟩ := hx
  let v : w.A := ⟨fun X n => |x.val X n|, w.bdd (f := fun X n => |x.val X n|) C
    (fun X n => by rw [abs_abs]; exact hC X n)⟩
  have hv : v^2 = x^2 := by
    apply Subtype.ext
    ext X n
    exact sq_abs (x.val X n)
  have he := w.E_cs v 1
  rw [mul_one,hv,h0,zero_mul] at he
  have he' : w.E v = 0 := by nlinarith
  rw [← he']
  exact w.limit v

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.estimator_stretch_sq (hw : w.harmonic B) (h : lowDigitLong id B)
    (hR : w.scaleClosed R c) (hc : 0 < c) (hd : 2 ≤ d)
    (hF : w.isEstimator (w.tests d R) F)
    (hproj : ∀ z ∈ w.tests d R, w.E ((w.Y u-F)*z) = 0) :
    Tendsto (fun X => w.avg X (fun n => (F.val X (c*n) - F.val X n)^2)) w.base (𝓝 0) := by
  have he := hw.project_stretch_sq h hR hc hd (w.unit_bdd _ (w.Y_unit u))
    (w.Y_stretch_val u hc) hF.1 hproj
  rw [← he]
  exact w.limit _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.estimator_stretch (hw : w.harmonic B) (h : lowDigitLong id B)
    (hR : w.scaleClosed R c) (hc : 0 < c) (hd : 2 ≤ d)
    (hF : w.isEstimator (w.tests d R) F)
    (hproj : ∀ z ∈ w.tests d R, w.E ((w.Y u-F)*z) = 0) :
    Tendsto (fun X => w.avg X (fun n => |F.val X (c*n) - F.val X n|)) w.base (𝓝 0) := by
  have hb : w.bounded F := hF.1.1
  exact E396Window.abs_limit_zero ((hb.stretch c).minus hb)
    (hw.project_stretch_sq h hR hc hd (w.unit_bdd _ (w.Y_unit u))
      (w.Y_stretch_val u hc) hF.1 hproj)

end
end

             
section
open Filter Topology

                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.dStable (w : E396Window) (x : w.A) : Prop :=
  ∀ c : ℕ, 0 < c →
    Tendsto (fun X => w.avg X (fun n => |x.val X (c*n) - x.val X n|)) w.base (𝓝 0)

section

variable {w : E396Window} {x y : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.avg_nonneg_of (w : E396Window) (X : ℕ) {f : ℤ → ℝ}
    (hf : ∀ n, 0 ≤ f n) : 0 ≤ w.avg X f :=
  (map_zero (w.avg X)).ge.trans (w.mono X (show 0 ≤ f from hf))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.dStable.sub (hx : w.dStable x) (hy : w.dStable y) :
    w.dStable (x-y) := by
  intro c hc
  have ht := (hx c hc).add (hy c hc)
  rw [zero_add] at ht
  refine squeeze_zero (fun X => w.avg_nonneg_of _ (fun n => abs_nonneg _)) (fun X => ?_) ht
  rw [← map_add]
  apply w.mono
  intro n
  simp only [Subalgebra.coe_sub, Pi.sub_apply, Pi.add_apply]
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.dStable.pow (hx : w.dStable x) (k : ℕ) (hb : ∀ X n, |x.val X n| ≤ 1) :
    w.dStable (x^k) := by
  intro c hc
  have ht := (hx c hc).const_mul (k:ℝ)
  rw [mul_zero] at ht
  refine squeeze_zero (fun X => w.avg_nonneg_of _ (fun n => abs_nonneg _)) (fun X => ?_) ht
  rw [← smul_eq_mul, ← map_smul]
  apply w.mono
  intro n
  simp only [Subalgebra.coe_pow, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm (k:ℝ)]
  apply (abs_pow_sub_pow_le _ _ _).trans
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le (hb X _) (hb X _)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Y_dStable (w : E396Window) (u : ℕ) : w.dStable (w.Y u) := by
  intro c hc
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [w.Y_stretch_val u hc] with X hX
  simp only [hX,sub_self,abs_zero,w.const_avg]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.estimator_dStable {B : ℕ → ℕ} {R : (ℕ → ℕ) → Prop} {d u : ℕ}
    (hw : w.harmonic B) (h : lowDigitLong id B)
    (hR : ∀ c : ℕ, 0 < c → w.scaleClosed R c) (hd : 2 ≤ d)
    (hF : w.isEstimator (w.tests d R) x)
    (hproj : ∀ z ∈ w.tests d R, w.E ((w.Y u-x)*z) = 0) : w.dStable x :=
  fun c hc => hw.estimator_stretch h (hR c hc) hc hd hF hproj

end
end

                       
section
open Filter Topology Finset

section

variable {w : E396Window} {x : w.A} {B : ℕ → ℕ}

                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.avg_dilate (hw : w.harmonic B) (h : lowDigitLong id B)
    {a : ℕ} (ha : 0 < a) (F : ℕ → ℤ → ℝ) {C : ℝ} (hF : ∀ X n, |F X n| ≤ C) :
    Tendsto (fun X => w.avg X (fun n => F X (a*n)) -
      w.avg X (fun n => (if (a:ℤ) ∣ n then (a:ℝ) else 0) * F X n)) w.base (𝓝 0) := by
  let G : w.A := ⟨F,w.bdd C hF⟩
  have hb : w.bounded G := ⟨C,hF⟩
  have he := hw.adjoint h ha hb w.bdd_one
  rw [mul_one] at he
  have ht := (w.limit (w.stretch a G hb)).sub
    ((w.limit (G * w.liftMul a 1 w.bdd_one)).const_mul (a:ℝ))
  rw [he, sub_self] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro X
  dsimp only
  rw [← smul_eq_mul (a:ℝ), ← map_smul]
  congr 2
  ext n
  simp only [Pi.smul_apply, smul_eq_mul, Subalgebra.coe_mul, Pi.mul_apply,
    E396Window.liftMul_eval, Subalgebra.coe_one, Pi.one_apply]
  change (a:ℝ) * (F X n * (if (a:ℤ) ∣ n then 1 else 0)) =
    (if (a:ℤ) ∣ n then (a:ℝ) else 0) * F X n
  split <;> simp

                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.avg_small_shift (hw : w.harmonic B) (h : lowDigitLong id B)
    (F : ℕ → ℤ → ℝ) (hF : ∀ X n, |F X n| ≤ 2)
    (δ : ℕ → ℤ) (hδ : ∀ᶠ X in w.base, |δ X| < (X:ℤ)) :
    Tendsto (fun X => w.avg X (fun n => F X (n+δ X)) - w.avg X (F X)) w.base (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hs := hw.shortStable h id (Eventually.of_forall fun _ => le_rfl) (ε/4) (by positivity)
  filter_upwards [hδ,hs] with X hd hh
  rw [Real.dist_eq,sub_zero]
  let G := (2:ℝ)⁻¹ • F X
  have hG (n : ℤ) : |G n| ≤ 1 := by
    simp only [G,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [hF X n]
  have he : |w.avg X (fun n => G (n+δ X)) - w.avg X G| ≤ ε/4 := by
    by_cases hz : 0 ≤ δ X
    · exact hh _ (mem_Ico.mpr ⟨hz, (le_abs_self _).trans_lt hd⟩) G hG
    · rw [abs_sub_comm]
      have ht := hh (-δ X) (mem_Ico.mpr ⟨by omega,(neg_le_abs _).trans_lt hd⟩)
        (fun n => G (n+δ X)) (fun _ => hG _)
      simpa only [neg_add_cancel_right] using ht
  change |w.avg X ((2:ℝ)⁻¹ • (fun n => F X (n+δ X))) -
    w.avg X ((2:ℝ)⁻¹ • F X)| ≤ ε/4 at he
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,abs_inv,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  linarith

                                                                         
                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.avg_progression_zero (hw : w.harmonic B) (h : lowDigitLong id B)
    {a : ℕ} (ha : 0 < a) (F : ℕ → ℤ → ℝ) (hf : ∀ X n, 0 ≤ F X n)
    (hF : ∀ X n, |F X n| ≤ 2) (ht : Tendsto (fun X => w.avg X (F X)) w.base (𝓝 0))
    (δ : ℕ → ℤ) (hδ : ∀ᶠ X in w.base, |δ X| < (X:ℤ)) :
    Tendsto (fun X => w.avg X (fun n => F X (a*n+δ X))) w.base (𝓝 0) := by
  let G := fun X n => F X (n+δ X)
  have hg : Tendsto (fun X => w.avg X (G X)) w.base (𝓝 0) := by
    have hu := (hw.avg_small_shift h F hF δ hδ).add ht
    simpa only [sub_add_cancel,zero_add] using hu
  have ht' : Tendsto (fun X => w.avg X (fun n =>
      (if (a:ℤ) ∣ n then (a:ℝ) else 0) * G X n)) w.base (𝓝 0) := by
    have hu := hg.const_mul (a:ℝ)
    rw [mul_zero] at hu
    refine squeeze_zero (fun X => w.avg_nonneg_of _ (fun n => ?_)) (fun X => ?_) hu
    · apply mul_nonneg _ (hf _ _)
      split <;> positivity
    · rw [← smul_eq_mul,← map_smul]
      apply w.mono
      intro n
      simp only [Pi.smul_apply,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by split <;> simp) (hf _ _)
  have hh := (hw.avg_dilate h ha G (fun X n => hF X _)).add ht'
  simpa only [sub_add_cancel,zero_add] using hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.affine_error (hw : w.harmonic B) (h : lowDigitLong id B)
    {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hb : ∀ X n, |x.val X n| ≤ 1)
    (hx : w.dStable x) (δ : ℕ → ℤ) (hδ : ∀ᶠ X in w.base, |δ X| < (X:ℤ)) :
    Tendsto (fun X => w.avg X (fun n =>
      |x.val X (c*(a*n+δ X)) - x.val X (a*n+δ X)|)) w.base (𝓝 0) := by
  refine hw.avg_progression_zero h ha _ (fun _ _ => abs_nonneg _) ?_ (hx c hc) δ hδ
  intro X n
  rw [abs_abs]
  exact (abs_sub _ _).trans ((add_le_add (hb X _) (hb X _)).trans (by norm_num))

end
end

                  
section
open Filter Topology Finset

section

variable {ι : Type*}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_abs_prod_sub_prod (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    refine (abs_sub_le _ (g i * ∏ j ∈ s, f j) _).trans ?_
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_prod]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _)
      (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hf j)))
      ((mul_le_of_le_one_left (abs_nonneg _) (hg i)).trans ih)

variable [Fintype ι] {w : E396Window} {B : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.avg_prod_sub (w : E396Window) (F G : ι → ℕ → ℤ → ℝ)
    (hf : ∀ i X n, |F i X n| ≤ 1) (hg : ∀ i X n, |G i X n| ≤ 1)
    (ht : ∀ i, Tendsto (fun X => w.avg X (fun n => |F i X n - G i X n|)) w.base (𝓝 0)) :
    Tendsto (fun X => w.avg X (fun n => ∏ i, F i X n) -
      w.avg X (fun n => ∏ i, G i X n)) w.base (𝓝 0) := by
  have he := tendsto_finsetSum univ (fun i _ => ht i)
  rw [sum_const_zero] at he
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with X hX
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt _ hX
  rw [← map_sub, ← map_sum]
  apply abs_le'.mpr
  constructor
  · apply w.mono
    intro n
    rw [Finset.sum_apply]
    exact (le_abs_self _).trans (e396_abs_prod_sub_prod _ _ _ (fun i => hf i X n) (fun i => hg i X n))
  · rw [← map_neg]
    apply w.mono
    intro n
    rw [Finset.sum_apply]
    exact (neg_le_abs _).trans (e396_abs_prod_sub_prod _ _ _ (fun i => hf i X n) (fun i => hg i X n))

                                                                          
                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.affine_rescale (hw : w.harmonic B) (h : lowDigitLong id B)
    (f : ι → w.A) (a c : ι → ℕ) (δ : ι → ℕ → ℤ) (r : ι → ℕ → ℤ → ℤ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i)
    (hb : ∀ i X n, |(f i).val X n| ≤ 1) (hs : ∀ i, w.dStable (f i))
    (hδ : ∀ i, ∀ᶠ X in w.base, |δ i X| < (X:ℤ)) {Q : ℕ} (hQ : 0 < Q)
    (hr : ∀ i X n, r i X (Q*n) = (c i:ℤ) * (a i*n + δ i X)) :
    Tendsto (fun X => w.avg X (fun n => ∏ i, (f i).val X (a i*n + δ i X)) -
      w.avg X (fun n => (if (Q:ℤ) ∣ n then (Q:ℝ) else 0) *
        ∏ i, (f i).val X (r i X n))) w.base (𝓝 0) := by
  let F := fun (i : ι) (X : ℕ) (n : ℤ) => (f i).val X (r i X n)
  let G := fun (i : ι) (X : ℕ) (n : ℤ) => (f i).val X (a i*n + δ i X)
  have he := hw.avg_dilate h hQ (fun X n => ∏ i, F i X n) (C := 1) (by
    intro X n
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hb i X _))
  have ht := w.avg_prod_sub (fun i X n => F i X (Q*n)) G (fun i X _ => hb i X _)
    (fun i X _ => hb i X _) (by
      intro i
      simpa only [F,G,hr] using hw.affine_error h (ha i) (hc i) (hb i) (hs i) (δ i) (hδ i))
  have hu := he.sub ht
  simpa only [sub_sub_sub_cancel_left,sub_self] using hu

                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.affine_prime (hw : w.harmonic B) (h : lowDigitLong id B)
    (f : ι → w.A) (a : ι → ℕ) (b : ι → ℤ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i X n, |(f i).val X n| ≤ 1)
    (hs : ∀ i, w.dStable (f i)) {p : ℕ} (hp : 0 < p) :
    Tendsto (fun X => w.avg X (fun n => ∏ i, (f i).val X (a i*n+b i)) -
      w.avg X (fun n => (if (p:ℤ) ∣ n then (p:ℝ) else 0) *
        ∏ i, (f i).val X (a i*n+p*b i))) w.base (𝓝 0) := by
  refine hw.affine_rescale h f a (fun _ => p) (fun i _ => b i)
    (fun i _ n => a i*n+p*b i) ha (fun _ => hp) hb hs ?_ hp ?_
  · intro i
    filter_upwards [w.cofinal (eventually_gt_atTop (b i).natAbs)] with X hX
    rw [← Int.natCast_natAbs,Int.ofNat_lt]
    exact hX
  · intro i X n
    ring

                                                                          
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.affine_lcm (hw : w.harmonic B) (h : lowDigitLong id B)
    (f : ι → w.A) (a : ι → ℕ) (b : ι → ℤ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i X n, |(f i).val X n| ≤ 1)
    (hs : ∀ i, w.dStable (f i)) {Q : ℕ} (hQ : 0 < Q) (hdvd : ∀ i, a i ∣ Q)
    (p : ℕ → ℕ) (hp : ∀ C : ℕ, ∀ᶠ X in w.base, C * p X ≤ X) :
    Tendsto (fun X => w.avg X (fun n => ∏ i, (f i).val X (a i*n+p X*b i)) -
      w.avg X (fun n => (if (Q:ℤ) ∣ n then (Q:ℝ) else 0) *
        ∏ i, (f i).val X (n+((Q/a i : ℕ):ℤ)*b i*(p X:ℤ)))) w.base (𝓝 0) := by
  refine hw.affine_rescale h f a (fun i => Q/a i) (fun i X => p X*b i)
    (fun i X n => n+((Q/a i : ℕ):ℤ)*b i*(p X:ℤ)) ha
    (fun i => Nat.div_pos (Nat.le_of_dvd hQ (hdvd i)) (ha i)) hb hs ?_ hQ ?_
  · intro i
    filter_upwards [hp ((b i).natAbs+1), w.cofinal (eventually_gt_atTop 0)] with X ht hX
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),mul_comm,← Int.natCast_natAbs,
      ← Nat.cast_mul,Int.ofNat_lt]
    rw [add_mul,one_mul] at ht
    by_cases hz : p X = 0
    · simpa [hz] using hX
    · omega
  · intro i X n
    have ht : ((Q/a i:ℕ):ℤ) * a i = Q := by exact_mod_cast Nat.div_mul_cancel (hdvd i)
    rw [mul_add,mul_assoc,← mul_assoc ((Q/a i:ℕ):ℤ) (a i:ℤ),ht]
    ring

end
end

                
section
open Finset Filter Topology
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_part (P : Finset ℕ) (j : ℕ) := P.filter (fun p => Nat.log 2 p = j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mass (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p:ℝ)⁻¹
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_weighted (P : Finset ℕ) (F : ℕ → ℝ) : ℝ := ∑ p ∈ P, (p:ℝ)⁻¹ * F p
end
end

             
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] {w : E396Window}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.pEval (w : E396Window) (x : w.A) (a : ℤ)
    (b : ι → ℤ) (g : ℕ → ι → ℤ → ℝ) (X p : ℕ) :=
  w.avg X (e396_AProw a b (x.val X) (g X) p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_AProw_le (a : ℤ) (b : ι → ℤ) (f : ℤ → ℝ) (g : ι → ℤ → ℝ)
    (hg : ∀ i n, |g i n| ≤ 1) (p : ℕ) (n : ℤ) :
    |e396_AProw a b f g p n| ≤ |f (n+a*p)| := by
  rw [e396_AProw,abs_mul,Finset.abs_prod]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hg i _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_APoffset {a t : ℤ} {B M p : ℕ}
    (ha : |a| ≤ B) (hp : p ≤ M) (ht : |t| ≤ ↑((2*B+1)*M)) :
    |t+a*p| ≤ ↑((4*B+1)*M) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p)]
  have he := mul_le_mul ha (show (p:ℤ) ≤ M by exact_mod_cast hp)
    (Int.natCast_nonneg p) (Int.natCast_nonneg B)
  push_cast at ht ⊢
  linarith [show (0:ℤ) ≤ B*M by positivity]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.pEval_bdd {x : w.A} {a : ℤ}
    (b : ι → ℤ) {g : ℕ → ι → ℤ → ℝ} (hg : ∀ X i n, |g X i n| ≤ 1)
    {B : ℕ} (ha : |a| ≤ B) {M : ℕ → ℕ}
    (hx : w.APmoments (fun X => (4*B+1)*M X) x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in w.base, ∀ p ≤ M X, |w.pEval x a b g X p| ≤ C := by
  obtain ⟨C,hC⟩ := hx 1
  simp only [pow_one] at hC
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [hC] with X hX
  intro p hp
  have hh := e396_APoffset (t := 0) ha hp (by simp)
  rw [zero_add] at hh
  exact (e396_linear_abs _ (w.mono X) _).trans
    ((w.mono X (fun n => e396_AProw_le a b _ _ (hg X) p n)).trans
      ((hX _ hh).trans (by linarith [le_abs_self C])))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.pEval_shift {x : w.A} {a : ℤ}
    (b : ι → ℤ) {g : ℕ → ι → ℤ → ℝ} (hg : ∀ X i n, |g X i n| ≤ 1)
    {B : ℕ} (ha : |a| ≤ B) {M : ℕ → ℕ}
    (hx : w.APmoments (fun X => (4*B+1)*M X) x)
    (hs : w.shortStable (fun X => (4*B+1)*M X))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ p ≤ M X, ∀ t ∈ Ico (0:ℤ) ↑((2*B+1)*M X),
      |w.pEval x a b g X p - w.avg X (fun n => e396_AProw a b (x.val X) (g X) p (n+t))| ≤ ε := by
  obtain ⟨C,hC⟩ := hx 2
  filter_upwards [hC,hs.pair C ε hε] with X hX hX'
  intro p hp t ht
  obtain ⟨hu,hv⟩ := mem_Ico.mp ht
  have hi (v : ℤ) (hv : |v| ≤ ↑((2*B+1)*M X)) :
      w.avg X (fun n => |e396_AProw a b (x.val X) (g X) p (n+v)|^2) ≤ C := by
    refine le_trans (w.mono X ?_) (hX _ (e396_APoffset ha hp hv))
    intro n
    simpa only [add_assoc] using
      pow_le_pow_left₀ (abs_nonneg _) (e396_AProw_le a b (x.val X) (g X) (hg X) p (n+v)) 2
  apply hX' t (mem_Ico.mpr ⟨hu, hv.trans_le (by exact_mod_cast Nat.mul_le_mul_right (M X) (show 2*B+1 ≤ 4*B+1 by omega))⟩)
  · simpa only [add_zero] using hi 0 (by simp)
  · exact hi t (by rw [abs_of_nonneg hu]; exact hv.le)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_avg_translate_offset (A : (ℤ → ℝ) →ₗ[ℝ] ℝ) (D : ℕ) (hD : 0 < D)
    (F : ℤ → ℝ) (t : ℤ) (ε : ℝ)
    (he : ∀ b ∈ Ico (0:ℤ) D, |A F - A (fun n => F (n+b+t))| ≤ ε) :
    |A F - A (fun n => 𝔼 m ∈ Ico n (n+D), F (m+t))| ≤ ε := by
  let T := Ico (0:ℤ) D
  have ht : T.Nonempty := ⟨0, by simp [T,hD]⟩
  have hh (n : ℤ) : (𝔼 m ∈ Ico n (n+D), F (m+t)) = ∑ b ∈ T, (D:ℝ)⁻¹ * F (n+b+t) := by
    rw [expect_eq_sum_div_card, ← mul_sum, mul_comm, ← div_eq_mul_inv]
    let G := fun m => F (m+t)
    change (∑ m ∈ Ico n (n+D), G m) / ↑(Ico n (n+D)).card = (∑ b ∈ T, G (n+b)) / D
    simp only [T, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
    simp_rw [add_comm n _]
    conv_rhs => rw [sum_Ico_add', zero_add]
  simp only [hh, e396_avg_finsum]
  have hi : A F - ∑ b ∈ T, (D:ℝ)⁻¹ * A (fun n => F (n+b+t)) =
      𝔼 b ∈ T, (A F - A (fun n => F (n+b+t))) := by
    rw [expect_sub_distrib, expect_const ht, expect_eq_sum_div_card, ← mul_sum, mul_comm, ← div_eq_mul_inv]
    simp [T, Int.card_Ico]
  rw [hi]
  exact (Finset.abs_expect_le _ _).trans (expect_le ht he)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.pSmooth (w : E396Window) (x : w.A) (a : ℤ)
    (b : ι → ℤ) (g : ℕ → ι → ℤ → ℝ) (B : ℕ) (X : ℕ) (P : Finset ℕ) (D : ℕ) :=
  w.avg X (fun u => e396_APsum P D u a b
    (fun n => x.val X (n+2*B*D)) (fun i n => g X i (n+2*B*D)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.pSmooth_close {x : w.A} {a : ℤ}
    (b : ι → ℤ) {g : ℕ → ι → ℤ → ℝ} (hg : ∀ X i n, |g X i n| ≤ 1)
    {B : ℕ} (ha : |a| ≤ B) {M : ℕ → ℕ}
    (hx : w.APmoments (fun X => (4*B+1)*M X) x)
    (hs : w.shortStable (fun X => (4*B+1)*M X))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ P : Finset ℕ, (∀ p ∈ P, p ≤ M X) → ∀ D, 0 < D → D ≤ M X →
      |e396_weighted P (w.pEval x a b g X) - w.pSmooth x a b g B X P D| ≤ ε * e396_mass P := by
  filter_upwards [pEval_shift b hg ha hx hs ε hε] with X hX
  intro P hP D hD hDM
  let t : ℤ := 2*B*D
  have hh (p : ℕ) (m : ℤ) :
      x.val X (m+a*p+2*B*D) * ∏ i, g X i (m+b i*p+2*B*D) =
        e396_AProw a b (x.val X) (g X) p (m+t) := by
    simp only [e396_AProw, t, add_right_comm m _ (2*B*D : ℤ)]
  simp only [e396_weighted,pSmooth,e396_APsum,one_div,hh,e396_avg_finsum,
    ← sum_sub_distrib,e396_mass,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p hp
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹),mul_comm ε]
  refine mul_le_mul_of_nonneg_left (e396_avg_translate_offset (w.avg X) D hD
    (e396_AProw a b (x.val X) (g X) p) t ε ?_) (by positivity)
  intro v hv
  obtain ⟨hu,hv⟩ := mem_Ico.mp hv
  have hv' : v+t ∈ Ico (0:ℤ) ↑((2*B+1)*M X) := by
    rw [mem_Ico]
    have hi : (D:ℤ) ≤ M X := by exact_mod_cast hDM
    have hj := mul_le_mul_of_nonneg_left hi (show (0:ℤ) ≤ 2*B by positivity)
    unfold t
    push_cast
    constructor
    · positivity
    · linarith
  simpa only [add_assoc,pEval] using hX p (hP p hp) _ hv'
end
end

              
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.uniform_gt (w : E396Window) (S : ℕ → Finset ℕ)
    (F : ℕ → ℕ → Prop) (h : ∀ j : ℕ → ℕ, Tendsto j w.base atTop →
      (∀ᶠ X in w.base, j X ∈ S X) → ∀ᶠ X in w.base, F X (j X)) :
    ∃ j₀ : ℕ, ∀ᶠ X in w.base, ∀ j ∈ S X, j₀ ≤ j → F X j := by
  classical
  by_contra hn
  let T (X : ℕ) := (S X).filter (fun j => ¬ F X j)
  let j (X : ℕ) := if h : (T X).Nonempty then (T X).max' h else 0
  have hj (k : ℕ) : ∀ᶠ X in w.base, j X ∈ T X ∧ k ≤ j X := by
    have hh : ∃ᶠ X in w.base, ¬ (∀ i ∈ S X, k ≤ i → F X i) :=
      Filter.not_eventually.mp (fun hk => hn ⟨k,hk⟩)
    refine Ultrafilter.frequently_iff_eventually.mp (hh.mono ?_)
    intro X hX
    push Not at hX
    obtain ⟨i,hi,hk,hf⟩ := hX
    have hi' : i ∈ T X := mem_filter.mpr ⟨hi,hf⟩
    have hne : (T X).Nonempty := ⟨i,hi'⟩
    simp only [j,dite_eq_left hne]
    exact ⟨Finset.max'_mem _ _,hk.trans (Finset.le_max' _ _ hi')⟩
  have hmk : ∀ᶠ X in w.base, j X ∈ S X ∧ ¬ F X (j X) :=
    (hj 0).mono (fun _ hx => mem_filter.mp hx.1)
  have he := h j (tendsto_atTop.2 (fun k => (hj k).mono (fun _ hx => hx.2)))
    (hmk.mono (fun _ hx => hx.1))
  obtain ⟨X,hX,hX'⟩ := (hmk.and he).exists
  exact hX.2 hX'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.APscales (w : E396Window) (P : ℕ → Finset ℕ)
    (R : (ℕ → ℕ) → Prop) : Prop :=
  ∀ D : ℕ → ℕ, Tendsto D w.base atTop →
  (∀ᶠ X in w.base, ∃ p ∈ P X, D X ≤ p ∧ p < 2*D X) →
  ∃ L, R L ∧ (∀ᶠ X in w.base, 0 < L X) ∧ Tendsto (fun X => (L X:ℝ) / D X) w.base (𝓝 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_in_part {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {p j : ℕ} (hp : p ∈ e396_part P j) : Nat.Prime p ∧ 2^j ≤ p ∧ p < 2*2^j := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  subst j
  have h := hP p h₁
  refine ⟨h,Nat.pow_log_le_self _ h.ne_zero,?_⟩
  rw [← pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide) p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_log_smooth_bound {j k : ℕ} (hj : 0 < j) {s ε : ℝ} (hε : 0 < ε)
    (h : |Real.log (↑(2^j:ℕ)) * s| ^ k < (ε * Real.log 2) ^ k) :
    |s| ≤ ε * (j:ℝ)⁻¹ := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hi := lt_of_pow_lt_pow_left₀ k (by positivity) h
  rw [abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _),Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hi
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_iff_left₀ h₂).mp (by linarith)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.APscales.bottom {w : E396Window} (P : ℕ → Finset ℕ)
    {R : (ℕ → ℕ) → Prop} (H : ℕ → ℕ)
    (hH : Tendsto H w.base atTop)
    (hR : ∀ L : ℕ → ℕ, Tendsto L w.base atTop → (∀ᶠ X in w.base, L X ≤ H X) → R L) :
    w.APscales P R := by
  intro D hD _
  let L (X : ℕ) := min (Nat.sqrt (D X)) (H X)
  have hL : Tendsto L w.base atTop := by
    refine tendsto_atTop.2 ?_
    intro k
    filter_upwards [hD.eventually (eventually_ge_atTop (k*k)), hH.eventually (eventually_ge_atTop k)] with X hu hv
    exact le_min (Nat.le_sqrt.mpr hu) hv
  have hp := hL.eventually (eventually_gt_atTop 0)
  refine ⟨L,hR L hL (Eventually.of_forall (fun _ => min_le_right _ _)),hp,?_⟩
  have hi : Tendsto (fun X => (L X:ℝ)⁻¹) w.base (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hL).inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ hi
  filter_upwards [hp, hD.eventually (eventually_gt_atTop 0)] with X hl hd
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Nat.le_sqrt.mp (show L X ≤ Nat.sqrt (D X) from min_le_left _ _)
end
end

            
section
open Filter Topology

                                                                         
                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.bottom (w : E396Window) (H L : ℕ → ℕ) : Prop :=
  Tendsto L w.base atTop ∧ (∀ c : ℕ, 0 < c → ∀ᶠ X in w.base, c ∣ L X) ∧
    (∃ C : ℕ, ∀ᶠ X in w.base, L X ≤ C * H X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.bottom_scaleClosed (w : E396Window) (H : ℕ → ℕ) {c : ℕ} (hc : 0 < c) :
    w.scaleClosed (w.bottom H) c where
  pos _ h := h.1.eventually (eventually_gt_atTop 0)
  dvd _ h := h.2.1 c hc
  mul L h := by
    obtain ⟨hl,hd,C,hC⟩ := h
    refine ⟨tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left (L i) hc) hl,?_,c*C,?_⟩
    · intro a ha
      filter_upwards [hd a ha] with i hi
      exact dvd_mul_of_dvd_right hi _
    · filter_upwards [hC] with i hi
      rw [mul_assoc]
      exact Nat.mul_le_mul_left c hi
  div L h := by
    obtain ⟨hl,hd,C,hC⟩ := h
    refine ⟨tendsto_atTop.2 ?_,?_,C,?_⟩
    · intro a
      filter_upwards [hl.eventually (eventually_ge_atTop (a*c))] with i hi
      exact (Nat.le_div_iff_mul_le hc).mpr hi
    · intro a ha
      filter_upwards [hd (c*a) (Nat.mul_pos hc ha)] with i hi
      exact Nat.dvd_div_of_mul_dvd hi
    · filter_upwards [hC] with i hi
      exact (Nat.div_le_self _ _).trans hi

                                                                           
                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.bottom_small (w : E396Window) {H D : ℕ → ℕ}
    (hH : Tendsto H w.base atTop) (hD : Tendsto D w.base atTop) :
    ∃ L, w.bottom H L ∧ (∀ᶠ X in w.base, 0 < L X) ∧
      Tendsto (fun X => (L X:ℝ) / D X) w.base (𝓝 0) := by
  let R (m X : ℕ) := m.factorial ≤ H X ∧ m.factorial * m.factorial ≤ D X
  have hr : ∀ m : ℕ, ∀ᶠ X in w.base, R m X := fun m =>
    (hH.eventually (eventually_ge_atTop m.factorial)).and
      (hD.eventually (eventually_ge_atTop (m.factorial * m.factorial)))
  obtain ⟨k,hk,hkR⟩ := w.diagonal R hr
  let L (X : ℕ) := (k X).factorial
  have hL : Tendsto L w.base atTop :=
    tendsto_atTop_mono (fun X => Nat.self_le_factorial (k X)) hk
  have hp (X : ℕ) : 0 < L X := Nat.factorial_pos _
  refine ⟨L,⟨hL,?_,1,?_⟩,Eventually.of_forall hp,?_⟩
  · intro c hc
    filter_upwards [hk.eventually (eventually_ge_atTop c)] with X hX
    exact Nat.dvd_factorial hc hX
  · filter_upwards [hkR] with X hX
    rw [one_mul]
    exact hX.1
  · have hi : Tendsto (fun X => (L X:ℝ)⁻¹) w.base (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp hL).inv_tendsto_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hi
    filter_upwards [hkR,hD.eventually (eventually_gt_atTop 0)] with X hX hd
    have hl := hp X
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (show L X * L X ≤ D X from hX.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.bottom_nonempty (w : E396Window) {H : ℕ → ℕ}
    (hH : Tendsto H w.base atTop) : ∃ L, w.bottom H L := by
  obtain ⟨L,hL,_⟩ := w.bottom_small hH hH
  exact ⟨L,hL⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.bottom_APscales (w : E396Window) (P : ℕ → Finset ℕ) {H : ℕ → ℕ}
    (hH : Tendsto H w.base atTop) : w.APscales P (w.bottom H) :=
  fun _ hD _ => w.bottom_small hH hD
end

                   
section
open Finset

                                                                              
                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_cube_transport {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (u : ℤ) (T : ℕ) (f : ℤ → ℝ) :
    e396_interval_cube ι (Ico u (u+T)) (fun _ => f) =
      e396_interval_cube κ (Ico (0 : ℤ) T) (fun _ z => f (u+z)) := by
  let I := Ico u (u+T)
  let J := Ico (0 : ℤ) T
  have hm : ∀ a : ℤ, a ∈ I ↔ a-u ∈ J := by
    intro a
    simp only [I, J, mem_Ico]
    omega
  let p : I ≃ J := {
    toFun := fun x => ⟨x.val-u, (hm x.val).mp x.property⟩
    invFun := fun x => ⟨u+x.val, (hm _).mpr (by simp)⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun x => Subtype.ext (by simp)
  }
  unfold e396_interval_cube
  simp only [powerset_univ]
  apply Fintype.expect_equiv p
  intro x
  apply Fintype.expect_equiv (Equiv.arrowCongr e p)
  intro y
  apply Fintype.prod_equiv e.finsetCongr
  intro U
  have he : e396_vertex (p x).val (fun j => (Equiv.arrowCongr e p y j).val) (e.finsetCongr U) =
      e396_vertex x.val (fun i => (y i).val) U - u := by
    unfold e396_vertex
    rw [Equiv.finsetCongr_apply, Finset.sum_map]
    have hv : ∀ i, (Equiv.arrowCongr e p y (e.toEmbedding i)).val - (p x).val =
        (y i).val - x.val := by
      intro i
      change ((y (e.symm (e i))).val-u) - (x.val-u) = (y i).val - x.val
      rw [Equiv.symm_apply_apply]
      ring
    simp only [hv]
    change x.val-u + _ = _
    ring
  dsimp only [I, J] at hm
  simp only [he, ← hm, add_sub_cancel]
end

            
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] {w : E396Window}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.pSmooth_bound [DecidableEq ι] (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop,
      ∀ (P : Finset ℕ) (a : ℤ) (b : ι → ℤ) (x : w.A) (g : ℕ → ι → ℤ → ℝ),
      (∀ p ∈ P, Nat.Prime p ∧ D ≤ p ∧ p < 2*D) →
      |a| ≤ B → (∀ i, |b i| ≤ B) → a ≠ 0 → (∀ i, a ≠ b i) →
      (∀ X i n, |g X i n| ≤ 1) → ∀ X,
      |Real.log D * w.pSmooth x a b g B X P D| ^ (2 ^ (Fintype.card ι + 2)) ≤
        C * w.avg X (fun u => e396_interval_cube (Fin (Fintype.card ι + 2))
          (Ico (0:ℤ) ↑((4*B+1)*D)) (fun _ z => x.val X (u+z))) := by
  obtain ⟨C,hC,h⟩ := e396_prime_dyadic_avg ι B
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with D hD
  intro P a b x g hp ha hb ha₀ hab hg X
  let t : ℤ := 2*B*D
  let f' (n : ℤ) := x.val X (n+t)
  let g' (i : ι) (n : ℤ) := g X i (n+t)
  let e : Option (Option ι) ≃ Fin (Fintype.card ι + 2) := Fintype.equivOfCardEq (by simp)
  have he (u : ℤ) :
      e396_interval_cube (Option (Option ι)) (e396_APwin u B D) (fun _ => f') =
        e396_interval_cube (Fin (Fintype.card ι + 2)) (Ico (0:ℤ) ↑((4*B+1)*D))
          (fun _ z => x.val X (u+z)) := by
    have hu (z : ℤ) : u-t+z+t = u+z := by omega
    simpa only [f',hu,e396_APwin] using e396_interval_cube_transport e (u-t) ((4*B+1)*D) f'
  have hi := hD P a b f' g' hp ha hb ha₀ hab (fun i n => hg X i _) (w.avg X) (w.mono X) (w.norm X)
  simp only [he] at hi
  exact hi

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.pSmooth_decay {Y : ℕ → ℕ} (hw : w.harmonic Y) (h : lowDigitLong id Y)
    {P : ℕ → Finset ℕ} (hP : ∀ᶠ X in w.base, ∀ p ∈ P X, Nat.Prime p)
    {M : ℕ → ℕ} (hPM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    {B : ℕ} (hM : ∀ᶠ X in w.base, (4*B+1)*M X ≤ X)
    {R : (ℕ → ℕ) → Prop} (hR : w.APscales P R)
    {a : ℤ} {b : ι → ℤ} (ha : |a| ≤ B) (hb : ∀ i, |b i| ≤ B) (ha₀ : a ≠ 0) (hab : ∀ i, a ≠ b i)
    {g : ℕ → ι → ℤ → ℝ} (hg : ∀ X i n, |g X i n| ≤ 1)
    {x : w.A} (hx : w.APmoments (fun X => (4*B+1)*M X) x)
    (horth : ∀ z ∈ w.tests (Fintype.card ι + 2) R, w.E (x*z) = 0)
    (j : ℕ → ℕ) (hj : Tendsto j w.base atTop)
    (hne : ∀ᶠ X in w.base, (e396_part (P X) (j X)).Nonempty)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in w.base, |w.pSmooth x a b g B X (e396_part (P X) (j X)) (2^j X)| ≤ ε * (j X:ℝ)⁻¹ := by
  classical
  let D (X : ℕ) := 2^j X
  let T (X : ℕ) := (4*B+1)*D X
  have hD : Tendsto D w.base atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)).comp hj
  have hq : ∀ᶠ X in w.base, ∃ p ∈ P X, D X ≤ p ∧ p < 2*D X := by
    filter_upwards [hne,hP] with X hn hp
    obtain ⟨p,hp'⟩ := hn
    exact ⟨p,(mem_filter.mp hp').1,(e396_in_part hp hp').2⟩
  obtain ⟨L,hL,h₀,hr⟩ := hR D hD hq
  have ht : ∀ᶠ X in w.base, T X ≤ (4*B+1)*M X := by
    filter_upwards [hq,hPM] with X hqX hpm
    obtain ⟨p,hp,hd,_⟩ := hqX
    exact Nat.mul_le_mul_left _ (hd.trans (hpm p hp))
  have hs := hw.shortStable h T (ht.and hM |>.mono (fun _ hh => hh.1.trans hh.2))
  have ht' (X : ℕ) : 0 < T X := by unfold T D; positivity
  have hr' : Tendsto (fun X => (L X:ℝ) / T X) w.base (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) (Eventually.of_forall ?_) hr
    intro X
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by unfold D; positivity)
      (by exact_mod_cast Nat.le_mul_of_pos_left (D X) (show 0 < 4*B+1 by omega))
  have hu := w.cube_of_orth (Fintype.card ι + 2) R L T hL
    (h₀.mono (fun X hX => ⟨hX,ht' X⟩)) hr' hs x (hx.short T ht) horth
  obtain ⟨C,hC,hbnd⟩ := E396Window.pSmooth_bound (w := w) (ι := ι) B
  have hh : C * (0:ℝ) < (ε * Real.log 2) ^ (2 ^ (Fintype.card ι + 2)) := by
    rw [mul_zero]
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  filter_upwards [hj.eventually (eventually_gt_atTop 0), hP, hD.eventually hbnd,
    (hu.const_mul C).eventually_lt_const hh] with X hjX hp hd hhX
  refine e396_log_smooth_bound (k := 2 ^ (Fintype.card ι + 2)) hjX hε ?_
  exact lt_of_le_of_lt (hd _ a b x g (fun _ hp' => e396_in_part hp hp')
    ha hb ha₀ hab hg X) hhX
end
end

                  
section
open Finset Filter Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mass_nonneg (P : Finset ℕ) : 0 ≤ e396_mass P :=
  sum_nonneg (fun _ _ => by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mass_partition (P J : Finset ℕ) (hj : ∀ p ∈ P, Nat.log 2 p ∈ J) :
    (∑ j ∈ J, e396_mass (e396_part P j)) = e396_mass P :=
  Finset.sum_fiberwise_of_maps_to hj (fun p => (p:ℝ)⁻¹)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_weighted_partition (P J : Finset ℕ) (F : ℕ → ℝ)
    (hj : ∀ p ∈ P, Nat.log 2 p ∈ J) :
    (∑ j ∈ J, e396_weighted (e396_part P j) F) = e396_weighted P F :=
  Finset.sum_fiberwise_of_maps_to hj (fun p => (p:ℝ)⁻¹ * F p)

                                                                      
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_collect_finite (P J : Finset ℕ) (F : ℕ → ℝ) (M δ : ℝ) (j₀ : ℕ)
    (hM : 0 < M) (hδ : 0 < δ) (hj : ∀ p ∈ P, Nat.log 2 p ∈ J)
    (hb : ∀ p ∈ P, |F p| ≤ M)
    (hu : ∀ j ∈ J, j₀ ≤ j →
      |e396_weighted (e396_part P j) F| ≤ δ * ((j:ℝ)⁻¹ + e396_mass (e396_part P j))) :
    |e396_weighted P F| ≤ δ * ((∑ j ∈ J, (j:ℝ)⁻¹) + e396_mass P) +
      M * e396_mass (P.filter (fun p => Nat.log 2 p < j₀)) := by
  let S := P.filter (fun p => Nat.log 2 p < j₀)
  have hs : ∀ p ∈ S, Nat.log 2 p ∈ J := fun p hp => hj p (mem_filter.mp hp).1
  rw [← e396_weighted_partition P J F hj]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ J, (δ * ((j:ℝ)⁻¹ + e396_mass (e396_part P j)) +
        M * e396_mass (e396_part S j)) := by
      apply sum_le_sum
      intro j hJ
      rcases le_or_gt j₀ j with h | h
      · exact le_add_of_le_of_nonneg (hu j hJ h)
          (mul_nonneg hM.le (e396_mass_nonneg _))
      have he : e396_part S j = e396_part P j := by
        ext p
        simp only [e396_part, S, mem_filter]
        exact ⟨fun hp => ⟨hp.1.1,hp.2⟩,
          fun hp => ⟨⟨hp.1, hp.2.trans_lt h⟩,hp.2⟩⟩
      rw [he]
      refine le_add_of_nonneg_of_le
        (mul_nonneg hδ.le (add_nonneg (by positivity) (e396_mass_nonneg _))) ?_
      unfold e396_weighted e396_mass
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro p hp
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hb p (mem_filter.mp hp).1) (by positivity)
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib,
        e396_mass_partition P J hj, e396_mass_partition S J hs]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_collect {l : Filter ℕ} (P J : ℕ → Finset ℕ) (F : ℕ → ℕ → ℝ)
    (hw : ∀ᶠ X in l, 0 < e396_mass (P X))
    (hj : ∀ᶠ X in l, ∀ p ∈ P X, Nat.log 2 p ∈ J X)
    (hc : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X in l, (∑ j ∈ J X, (j:ℝ)⁻¹) ≤ K * e396_mass (P X))
    (hsmall : ∀ j₀ : ℕ, Tendsto (fun X =>
      e396_mass ((P X).filter (fun p => Nat.log 2 p < j₀)) / e396_mass (P X)) l (𝓝 0))
    (hb : ∃ M : ℝ, 0 < M ∧ ∀ᶠ X in l, ∀ p ∈ P X, |F X p| ≤ M)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ᶠ X in l, ∀ j ∈ J X, j₀ ≤ j →
      |e396_weighted (e396_part (P X) j) (F X)| ≤
        ε * ((j:ℝ)⁻¹ + e396_mass (e396_part (P X) j))) :
    Tendsto (fun X => e396_weighted (P X) (F X) / e396_mass (P X)) l (𝓝 0) := by
  obtain ⟨K,hK,hc⟩ := hc
  obtain ⟨M,hM,hb⟩ := hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := (ε / 2) / (K+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ * (K+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨j₀,hj₀⟩ := hu δ hδ
  have ht := (hsmall j₀).const_mul M
  rw [mul_zero] at ht
  filter_upwards [hw,hj,hc,hb,hj₀,ht.eventually (gt_mem_nhds (half_pos hε))] with X hw' hj' hc' hb' hu' hs
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hw', div_lt_iff₀ hw']
  refine (e396_collect_finite (P X) (J X) (F X) M δ j₀ hM hδ hj' hb' hu').trans_lt ?_
  let S := (P X).filter (fun p => Nat.log 2 p < j₀)
  have hlow : M * e396_mass S < ε / 2 * e396_mass (P X) := by
    rw [← div_lt_iff₀ hw', mul_div_assoc]
    exact hs
  have hhi : δ * ((∑ j ∈ J X, (j:ℝ)⁻¹) + e396_mass (P X)) ≤ ε / 2 * e396_mass (P X) := by
    rw [← hd, mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hc' _) hδ.le
  exact (add_lt_add_of_le_of_lt hhi hlow).trans_eq (by ring)
end

               
section
open Finset Filter

                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_loglog_le_twice_prime_mass (M : ℕ) (hM : 2 ≤ M) :
    Real.log (Real.log M) ≤ 2 * ∑ p ∈ (Icc 1 M).filter Nat.Prime, (p:ℝ)⁻¹ := by
  have hm : 1 < (M:ℝ) := by exact_mod_cast (show 1 < M by omega)
  have he := Real.log_le_log (Real.log_pos hm) (sieve_log_euler M)
  rw [Real.log_prod (fun p hp => (sieve_prime_log_pos (Nat.prime_of_mem_primeFactors hp)).1.ne')] at he
  refine he.trans ?_
  have hs : (Nat.factorial M).primeFactors ⊆ (Icc 1 M).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.pos, hpp.dvd_factorial.mp hd⟩, hpp⟩
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have h1 : (0:ℝ) < p - 1 := by linarith
  have h0 : (0:ℝ) < p := by linarith
  refine (Real.log_le_sub_one_of_pos (sieve_prime_log_pos hpp).1).trans ?_
  field_simp
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dyadic_cost_bound : ∃ K : ℝ, 0<K ∧ ∀ M : ℕ, 2≤M →
    (∑ j ∈ Finset.Icc 1 (Nat.log 2 M), (j:ℝ)⁻¹) ≤
      K * ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (p:ℝ)⁻¹ := by
  refine ⟨4 + 2 * |Real.log (Real.log 2)|, by positivity, ?_⟩
  intro M hM
  let L := Nat.log 2 M
  have hL : 1 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) (by simpa using hM)
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have he : (L:ℝ) * Real.log 2 ≤ Real.log M := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (show M ≠ 0 by omega)
  have hlog := Real.log_le_log (mul_pos hL' h2) he
  rw [Real.log_mul hL'.ne' h2.ne'] at hlog
  let S := (Icc 1 M).filter Nat.Prime
  let m := ∑ p ∈ S, (p:ℝ)⁻¹
  have hhalf : 1/2 ≤ m := by
    have hm : 2 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hM⟩, Nat.prime_two⟩
    simpa [one_div] using
      (single_le_sum (f := fun p : ℕ => (p:ℝ)⁻¹) (fun _ _ => by positivity) hm)
  have hcost : 1 + |Real.log (Real.log 2)| ≤ 2 * (1 + |Real.log (Real.log 2)|) * m := by
    nlinarith [mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 1 + |Real.log (Real.log 2)|)]
  have he' : Real.log (Real.log M) ≤ 2 * m := e396_loglog_le_twice_prime_mass M hM
  have hh := harmonic_le_one_add_log L
  rw [harmonic_eq_sum_Icc] at hh
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  change (∑ j ∈ Icc 1 L, (j:ℝ)⁻¹) ≤ (4 + 2 * |Real.log (Real.log 2)|) * m
  linarith [neg_le_abs (Real.log (Real.log 2))]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_mass_infinite :
    Tendsto (fun M : ℕ => ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (p:ℝ)⁻¹) atTop atTop := by
  have ht : Tendsto (fun M : ℕ => Real.log (Real.log M)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [eventually_ge_atTop (2:ℕ), ht.eventually (eventually_ge_atTop (2*b))]
    with M hM hb
  change 2 * b ≤ Real.log (Real.log M) at hb
  linarith [e396_loglog_le_twice_prime_mass M hM]
end

               
section
open Finset Filter Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Window.AdmissibleP (w : E396Window) (P : ℕ → Finset ℕ) : Prop where
  prime : ∀ᶠ X in w.base, ∀ p ∈ P X, Nat.Prime p
  pos : ∀ᶠ X in w.base, 0 < e396_mass (P X)
  small : ∀ j₀ : ℕ, Tendsto (fun X =>
    e396_mass ((P X).filter (fun p => Nat.log 2 p < j₀)) / e396_mass (P X)) w.base (𝓝 0)
  cost : ∃ J : ℕ → Finset ℕ, (∀ᶠ X in w.base, ∀ p ∈ P X, Nat.log 2 p ∈ J X) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ X in w.base, (∑ j ∈ J X, (j:ℝ)⁻¹) ≤ K * e396_mass (P X))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.AdmissibleP.initial (w : E396Window) (M : ℕ → ℕ)
    (hM : Tendsto M w.base atTop) :
    w.AdmissibleP (fun X => (Icc 1 (M X)).filter Nat.Prime) := by
  let P := fun X => (Icc 1 (M X)).filter Nat.Prime
  have ht : Tendsto (fun X => e396_mass (P X)) w.base atTop :=
    e396_prime_mass_infinite.comp hM
  have hpos : ∀ᶠ X in w.base, 0 < e396_mass (P X) :=
    ht.eventually (eventually_gt_atTop 0)
  refine ⟨Eventually.of_forall (fun _ _ hp => (mem_filter.mp hp).2), hpos, ?_, ?_⟩
  · intro j₀
    let B := range (2 ^ j₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ht.const_div_atTop (e396_mass B)) ?_ ?_
    · filter_upwards [hpos] with X hX
      exact div_nonneg (sum_nonneg (fun _ _ => by positivity)) hX.le
    · filter_upwards [hpos] with X hX
      refine div_le_div_of_nonneg_right ?_ hX.le
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      exact mem_range.mpr ((Nat.log_lt_iff_lt_pow (by decide : 1 < (2:ℕ))
        (mem_filter.mp hp).2.ne_zero).mp hp')
  · obtain ⟨K,hK,hcost⟩ := e396_dyadic_cost_bound
    refine ⟨fun X => Icc 1 (Nat.log 2 (M X)), ?_, K,hK,?_⟩
    · refine Eventually.of_forall ?_
      intro X p hp
      obtain ⟨hI,hp⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ))
        (by simpa using hp.two_le), Nat.log_mono_right (mem_Icc.mp hI).2⟩
    · filter_upwards [hM.eventually (eventually_ge_atTop 2)] with X hX
      exact hcost (M X) hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.AdmissibleP.band (w : E396Window) (P : ℕ → Finset ℕ)
    (k : ℕ → ℕ) (C : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hk : Tendsto k w.base atTop)
    (hp : ∀ᶠ X in w.base, ∀ p ∈ P X, Nat.Prime p)
    (hb : ∀ᶠ X in w.base, ∀ p ∈ P X, k X ≤ Nat.log 2 p ∧ Nat.log 2 p ≤ C * k X)
    (hm : ∀ᶠ X in w.base, δ ≤ e396_mass (P X)) :
    w.AdmissibleP P := by
  refine ⟨hp, hm.mono (fun _ h => hδ.trans_le h), ?_, ?_⟩
  · intro j₀
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb,hk.eventually (eventually_ge_atTop j₀)] with X hX hX'
    have h : (P X).filter (fun p => Nat.log 2 p < j₀) = ∅ := by
      exact filter_eq_empty_iff.mpr (fun p hp => not_lt.mpr (hX'.trans (hX p hp).1))
    simp [h, e396_mass]
  · refine ⟨fun X => Icc (k X) (C * k X),
      hb.mono (fun _ h p hp => mem_Icc.mpr (h p hp)), ((C:ℝ) + 1) / δ, by positivity, ?_⟩
    filter_upwards [hk.eventually (eventually_gt_atTop 0), hm] with X hX hmass
    have hpos : 0 < (k X : ℝ) := by exact_mod_cast hX
    have hcard : ((Icc (k X) (C * k X)).card:ℝ) ≤ ((C:ℝ)+1) * k X := by
      norm_cast
      rw [Nat.card_Icc, add_mul, one_mul]
      omega
    calc
      _ ≤ ∑ _j ∈ Icc (k X) (C * k X), (k X:ℝ)⁻¹ := by
        apply sum_le_sum
        intro j hj
        exact inv_anti₀ hpos (by exact_mod_cast (mem_Icc.mp hj).1)
      _ = ((Icc (k X) (C * k X)).card:ℝ) * (k X:ℝ)⁻¹ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (((C:ℝ) + 1) * k X) * (k X:ℝ)⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((C:ℝ) + 1) / δ * δ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
end

            
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] {w : E396Window}

                                                                             
                                                                      
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.prime_corr {Y : ℕ → ℕ} (hw : w.harmonic Y) (h : lowDigitLong id Y)
    {P : ℕ → Finset ℕ} (hP : w.AdmissibleP P)
    {M : ℕ → ℕ} (hPM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    {B : ℕ} (hM : ∀ᶠ X in w.base, (4*B+1)*M X ≤ X)
    {R : (ℕ → ℕ) → Prop} (hR : w.APscales P R)
    {a : ℤ} {b : ι → ℤ} (ha : |a| ≤ B) (hb : ∀ i, |b i| ≤ B) (ha₀ : a ≠ 0) (hab : ∀ i, a ≠ b i)
    {g : ℕ → ι → ℤ → ℝ} (hg : ∀ X i n, |g X i n| ≤ 1)
    {x : w.A} (hx : w.APmoments (fun X => (4*B+1)*M X) x)
    (horth : ∀ z ∈ w.tests (Fintype.card ι + 2) R, w.E (x*z) = 0) :
    Tendsto (fun X => e396_weighted (P X) (w.pEval x a b g X) / e396_mass (P X))
      w.base (𝓝 0) := by
  obtain ⟨J,hJ,hcost⟩ := hP.cost
  obtain ⟨C,hC,hCb⟩ := E396Window.pEval_bdd b hg ha hx
  refine e396_collect P J _ hP.pos hJ hcost hP.small ⟨C,hC,?_⟩ ?_
  · filter_upwards [hPM,hCb] with X hpm hc
    exact fun p hp => hc p (hpm p hp)
  intro ε hε
  apply w.uniform_gt J
  intro j hj hjJ
  by_cases hn : ∀ᶠ X in w.base, (e396_part (P X) (j X)).Nonempty
  · have hs := hw.shortStable h _ hM
    have hu := E396Window.pSmooth_close b hg ha hx hs ε hε
    have hv := E396Window.pSmooth_decay hw h hP.prime hPM hM hR ha hb ha₀ hab hg hx horth j hj hn ε hε
    filter_upwards [hu,hv,hn,hPM,hP.prime] with X huX hvX hnX hpm hp
    obtain ⟨p,hp'⟩ := hnX
    have hd := (e396_in_part hp hp').2.1.trans (hpm p (mem_filter.mp hp').1)
    have hi := huX (e396_part (P X) (j X)) (fun q hq => hpm q (mem_filter.mp hq).1)
      _ (by positivity) hd
    rw [abs_le] at hi hvX ⊢
    constructor <;> linarith
  · have hne := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
    filter_upwards [hne] with X hX
    rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    simp only [e396_weighted,e396_mass,sum_empty,abs_zero,add_zero]
    positivity
end
end
