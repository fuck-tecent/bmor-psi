import Mathlib

namespace MGTLocalPacking

open Finset MeasureTheory Metric Function Filter
open scoped Topology ENNReal

noncomputable section

variable {g : ℕ}

private abbrev E (g : ℕ) := Fin g → ℂ

private def μ (g : ℕ) : Measure (E g) := Measure.addHaar

set_option maxHeartbeats 1500000 in
private lemma unit_pos (g : ℕ) : 0 < (μ g).real (ball 0 1) := by
  unfold μ
  exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne

set_option maxHeartbeats 1500000 in
private lemma ball_scale (a : E g) (r : ℝ) (hr : 0 < r) :
    (μ g).real (ball a r) = r ^ (2*g) * (μ g).real (ball 0 1) := by
  have hd : Module.finrank ℝ (E g) = 2*g := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (E g), Complex.finrank_real_complex]
    simp [E]
  unfold μ
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _), hd, measureReal_def]

set_option maxHeartbeats 1500000 in
private lemma pack_count {I : Type} [Fintype I] (f : I → E g)
    (C r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (hb : ∀ i, ‖f i‖ ≤ C) (hs : ∀ i j, dist (f i) (f j) < 2*r → i = j) :
    (Fintype.card I : ℝ) * r ^ (2*g) ≤ (C+1) ^ (2*g) := by
  by_cases h : Nonempty I
  · have hc : 0 ≤ C := (norm_nonneg (f h.some)).trans (hb _)
    let V := fun i => ball (f i) r
    have hd : Pairwise (Disjoint on V) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun x hx hy => hij (hs _ _ ?_)
      change dist x (f i) < r at hx
      change dist x (f j) < r at hy
      rw [dist_comm] at hx
      linarith [dist_triangle (f i) x (f j)]
    have hsub : (⋃ i, V i) ⊆ ball 0 (C+1) := by
      intro x hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      change dist x (f i) < r at hi
      rw [mem_ball]
      have h0 : dist (f i) 0 ≤ C := by simpa using hb i
      linarith [dist_triangle x (f i) 0]
    have ht (i : I) : μ g (V i) ≠ ⊤ := by unfold μ V; exact measure_ball_lt_top.ne
    have le := measureReal_mono (μ := μ g) hsub (by unfold μ; exact measure_ball_lt_top.ne)
    rw [measureReal_iUnion_fintype hd (fun _ => measurableSet_ball) ht,
      ball_scale _ _ (by positivity)] at le
    simp only [V, ball_scale _ r hr, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at le
    exact le_of_mul_le_mul_right le (unit_pos g)
  · have : IsEmpty I := not_nonempty_iff.mp h
    rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
    rw [pow_mul]
    positivity

set_option maxHeartbeats 1500000 in
private lemma net_count {I : Type} [Fintype I] (f : I → E g) (r : ℝ)
    (hr : 0 < r) (h : ball (0 : E g) 1 ⊆ ⋃ i, ball (f i) r) :
    1 ≤ (Fintype.card I : ℝ) * r ^ (2*g) := by
  have ht : μ g (⋃ i, ball (f i) r) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_iUnion_le _) ?_)
    rw [tsum_fintype]
    exact lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr
      fun _ _ => by unfold μ; exact measure_ball_lt_top.ne)
  have le := (measureReal_mono (μ := μ g) h ht).trans
    (measureReal_iUnion_fintype_le (fun i => ball (f i) r))
  simp only [ball_scale _ r hr, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at le
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact le) (unit_pos g)

variable {G : Type} [AddCommGroup G]

private def cover (F : Finset G) (U : Set G) : Prop :=
  ∀ x : G, ∃ a ∈ F, x - a ∈ U

private def sep (F : Finset G) (U : Set G) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x - y ∈ U → x = y


set_option maxHeartbeats 1500000 in
private lemma upper (B : ℝ → Set G) (U : Set G) (φ : G → E g)
    (F : Finset G) (r C : ℝ) (hr : 0 < r) (hC : 0 < C) (hF : cover F U)
    (hb : ∀ x ∈ U, ‖φ x‖ ≤ C)
    (hs : ∀ x ∈ U, ∀ y ∈ U, ∀ t : ℝ, 0 < t → t ≤ r →
      ‖φ x - φ y‖ < t → x - y ∈ B (C*t)) :
    ∃ r' M : ℝ, 0 < r' ∧ ∀ t : ℝ, 0 < t → t ≤ r' →
      ∀ S : Finset G, sep S (B t) → (S.card : ℝ) * t ^ (2*g) ≤ M := by
  classical
  refine ⟨min C (C*r), (F.card:ℝ)*(C+1)^(2*g) * (2*C)^(2*g), by positivity, ?_⟩
  intro t ht ht' S hS
  let ρ := t / (2*C)
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨htC, htr⟩ := le_min_iff.mp ht'
  have hρ' : ρ ≤ 1 := by
    unfold ρ
    rw [div_le_iff₀ (by positivity)]
    linarith
  have e : C * (2*ρ) = t := by unfold ρ; field_simp
  have hρr : 2*ρ ≤ r := le_of_mul_le_mul_left (e.le.trans htr) hC
  let T (a : G) := S.filter fun x => x-a ∈ U
  have heach (a : G) : ((T a).card : ℝ) * ρ^(2*g) ≤ (C+1)^(2*g) := by
    let f : ↥(T a) → E g := fun x => φ (x.val-a)
    have hh (x : ↥(T a)) : x.val ∈ S ∧ x.val-a ∈ U := mem_filter.mp x.property
    rw [← Fintype.card_coe]
    refine pack_count f C ρ hρ hρ' (fun i => hb _ (hh i).2) ?_
    intro i j h
    rw [dist_eq_norm] at h
    have hz := hs _ (hh i).2 _ (hh j).2 (2*ρ) (by positivity) hρr h
    rw [e, sub_sub_sub_cancel_right] at hz
    exact Subtype.ext (hS _ (hh i).1 _ (hh j).1 hz)
  have hcard : (S.card : ℝ) ≤ ∑ a ∈ F, ((T a).card : ℝ) := by
    suffices S.card ≤ ∑ a ∈ F, (T a).card by exact_mod_cast this
    refine le_trans (card_le_card (show S ⊆ F.biUnion T from ?_)) card_biUnion_le
    intro x hx
    obtain ⟨a,ha,h⟩ := hF x
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hx,h⟩⟩
  have hmul := mul_le_mul_of_nonneg_right hcard (pow_nonneg hρ.le (2*g))
  rw [sum_mul] at hmul
  have hfin := hmul.trans (sum_le_sum fun a _ => heach a)
  rw [sum_const, nsmul_eq_mul] at hfin
  have H := mul_le_mul_of_nonneg_right hfin (pow_nonneg (by positivity : 0 ≤ 2*C) (2*g))
  rw [mul_assoc (S.card:ℝ), ← mul_pow,
    show ρ * (2*C) = t from div_mul_cancel₀ _ (by positivity)] at H
  exact H

set_option maxHeartbeats 1500000 in
private lemma lower (B : ℝ → Set G) (V : Set G) (ψ : G → E g)
    (r C : ℝ) (hr : 0 < r) (hC : 0 < C)
    (hv : ∀ w : E g, ‖w‖ ≤ 1 → ∃ v ∈ V, ψ v = w)
    (hs : ∀ x ∈ V, ∀ y ∈ V, ∀ t : ℝ, 0 < t → t ≤ r → x - y ∈ B t → ‖ψ x - ψ y‖ ≤ C*t)
    (hsub : ∃ r' D : ℝ, 0 < r' ∧ 0 < D ∧
      ∀ t : ℝ, 0 < t → t ≤ r' → ∀ x ∈ B t, ∀ y ∈ B t, x - y ∈ B (D*t)) :
    ∃ r' M : ℝ, 0 < r' ∧ 0 < M ∧ ∀ t : ℝ, 0 < t → t ≤ r' →
      ∀ S : Finset G, cover S (B t) → M ≤ (S.card : ℝ) * t ^ (2*g) := by
  classical
  obtain ⟨r',D,hr',hD,hd⟩ := hsub
  refine ⟨min r' (r/D), 1 / (2*C*D)^(2*g), by positivity, by positivity, ?_⟩
  intro t ht ht' S hS
  obtain ⟨htr,htr'⟩ := le_min_iff.mp ht'
  have hDt : D*t ≤ r := by rw [mul_comm]; exact (le_div_iff₀ hD).mp htr'
  have hex (a : G) : ∃ v : G, (∃ x ∈ V, x-a ∈ B t) → v ∈ V ∧ v-a ∈ B t := by
    by_cases h : ∃ x ∈ V, x-a ∈ B t
    · obtain ⟨x,hx,hx'⟩ := h
      exact ⟨x,fun _ => ⟨hx,hx'⟩⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose v h using hex
  let f : ↥S → E g := fun a => ψ (v a.val)
  have hc : ball (0:E g) 1 ⊆ ⋃ i, ball (f i) (2*C*D*t) := by
    intro w hw
    rw [mem_ball,dist_zero_right] at hw
    obtain ⟨x,hx,rfl⟩ := hv w hw.le
    obtain ⟨a,ha,hxa⟩ := hS x
    obtain ⟨hva,hva'⟩ := h a ⟨x,hx,hxa⟩
    have hdiff := hd t ht htr _ hxa _ hva'
    rw [sub_sub_sub_cancel_right] at hdiff
    refine Set.mem_iUnion.mpr ⟨⟨a,ha⟩, ?_⟩
    rw [mem_ball,dist_eq_norm]
    refine lt_of_le_of_lt (hs _ hx _ hva _ (by positivity) hDt hdiff) ?_
    linarith [show 0 < C*D*t by positivity]
  have hnet := net_count f _ (by positivity) hc
  rw [Fintype.card_coe, mul_pow (2*C*D), mul_comm ((2*C*D)^(2*g)), ← mul_assoc] at hnet
  exact (div_le_iff₀ (by positivity)).mpr hnet


set_option maxHeartbeats 1500000 in
private lemma kernels (p : ℕ) (hfin : Finite {x : G // p • x = 0})
    (hs : Function.Surjective (fun x : G => p • x)) (m : ℕ) :
    ∃ S : Finset G, (∀ x, x ∈ S ↔ p^m • x = 0) ∧
      S.card = (Nat.card {x : G // p • x = 0})^m := by
  classical
  let T := {x : G // p • x = 0}
  let _ : Fintype T := Fintype.ofFinite _
  let K := univ.image (fun z : T => z.val)
  have hK (x : G) : x ∈ K ↔ p • x = 0 := by
    constructor
    · intro h
      obtain ⟨z,_,rfl⟩ := mem_image.mp h
      exact z.property
    · intro h
      exact mem_image.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩
  have hcard : K.card = Nat.card T := by
    unfold K
    rw [card_image_of_injective _ Subtype.val_injective, card_univ, Nat.card_eq_fintype_card]
  choose σ hσ using hs
  change ∀ a : G, p • σ a = a at hσ
  induction m with
  | zero => exact ⟨{0}, by simp⟩
  | succ m ih =>
    obtain ⟨S,hS,hn⟩ := ih
    let f (z : G × G) := σ z.1 + z.2
    have hf (z : G × G) (hz : z ∈ S ×ˢ K) : p • f z = z.1 := by
      rw [show f z = σ z.1 + z.2 from rfl, smul_add, hσ, (hK _).mp (mem_product.mp hz).2]
      simp
    refine ⟨(S ×ˢ K).image f, ?_, ?_⟩
    · intro x
      rw [pow_succ, mul_smul]
      constructor
      · intro hx
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        rw [hf z hz]
        exact (hS _).mp (mem_product.mp hz).1
      · intro hx
        refine mem_image.mpr ⟨(p • x, x - σ (p • x)), mem_product.mpr
          ⟨(hS _).mpr hx,(hK _).mpr ?_⟩, ?_⟩
        · rw [smul_sub,hσ,sub_self]
        · change σ (p • x) + (x - σ (p • x)) = x
          abel
    · have inj : Set.InjOn f ↑(S ×ˢ K) := by
        intro x hx y hy he
        have hxy : x.1 = y.1 := by rw [← hf x hx, ← hf y hy, he]
        unfold f at he
        rw [hxy] at he
        exact Prod.ext hxy (add_left_cancel he)
      rw [card_image_of_injOn inj, card_product, hn, hcard, pow_succ]

set_option maxHeartbeats 1500000 in
private lemma zero_only (B : ℝ → Set G) (hmono : Monotone B)
    (p : ℕ) (a r : ℝ) (ha : 1 ≤ a) (hr : 0 < r)
    (hiso : ∀ x ∈ B r, p • x = 0 → x = 0)
    (hf : ∀ t : ℝ, 0 < t → t ≤ r → ∀ x ∈ B t, p • x ∈ B (a*t))
    (m : ℕ) (x : G) (hx : x ∈ B (r/a^m)) (hz : p^m • x = 0) : x = 0 := by
  have ha' : 0 < a := lt_of_lt_of_le one_pos ha
  induction m generalizing x with
  | zero => simpa using hz
  | succ m ih =>
    have hle : r / a^(m+1) ≤ r := div_le_self hr.le (one_le_pow₀ ha)
    have h := hf _ (by positivity) hle x hx
    rw [show a * (r / a^(m+1)) = r / a^m by rw [pow_succ]; field_simp] at h
    rw [pow_succ, mul_smul] at hz
    exact hiso _ (hmono hle hx) (ih _ h hz)

set_option maxHeartbeats 1500000 in
private lemma pull_small (B : ℝ → Set G) (p : ℕ)
    (hs : Function.Surjective (fun x : G => p • x))
    (b r : ℝ) (hb : 1 ≤ b) (hr : 0 < r)
    (hback : ∀ t : ℝ, 0 < t → t ≤ r → ∀ x : G, p • x ∈ B t →
       ∃ y : G, p • y = 0 ∧ x-y ∈ B (t/b))
    (m : ℕ) (x : G) (hx : p^m • x ∈ B r) :
    ∃ y : G, p^m • y = 0 ∧ x-y ∈ B (r/b^m) := by
  have hb' : 0 < b := lt_of_lt_of_le one_pos hb
  induction m generalizing x with
  | zero => exact ⟨0,by simp,by simpa using hx⟩
  | succ m ih =>
    rw [pow_succ, mul_smul] at hx
    obtain ⟨y,hy,he⟩ := ih _ hx
    obtain ⟨z,hz⟩ := hs y
    change p • z = y at hz
    have hsmall : p • (x-z) ∈ B (r/b^m) := by rw [smul_sub,hz]; exact he
    obtain ⟨w,hw,hw'⟩ := hback _ (by positivity)
      (div_le_self hr.le (one_le_pow₀ hb)) _ hsmall
    refine ⟨z+w, ?_, ?_⟩
    · rw [pow_succ,mul_smul,smul_add,hz,hw,add_zero,hy]
    · rw [show r / b^(m+1) = (r / b^m) / b by rw [pow_succ]; field_simp,
        ← sub_sub]
      exact hw'

set_option maxHeartbeats 1500000 in
private lemma smul_surj (p : ℕ) (hs : Function.Surjective (fun x : G => p • x)) (m : ℕ) :
    Function.Surjective (fun x : G => p^m • x) := by
  induction m with
  | zero => exact fun x => ⟨x,by simp⟩
  | succ m ih =>
    intro x
    obtain ⟨y,hy⟩ := ih x
    obtain ⟨z,hz⟩ := hs y
    change p • z = y at hz
    change p^m • y = x at hy
    refine ⟨z,?_⟩
    change p^(m+1) • z = x
    rw [pow_succ,mul_smul,hz,hy]

set_option maxHeartbeats 1500000 in
private lemma le_powers {x y : ℝ} (hy : 0 < y) (c : ℝ)
    (h : ∀ n : ℕ, x^n ≤ c*y^n) : x ≤ y := by
  by_contra! he
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt c ((one_lt_div hy).mpr he)
  rw [div_pow] at hn
  exact hn.not_ge ((div_le_iff₀ (pow_pos hy n)).mpr (h n))


set_option maxHeartbeats 1500000 in
private lemma upper_rate (B : ℝ → Set G) (hmono : Monotone B) (p e : ℕ)
    (hfin : Finite {x : G // p • x = 0})
    (hsur : Function.Surjective (fun x : G => p • x))
    (a r M : ℝ) (ha : 1 ≤ a) (hr : 0 < r)
    (hiso : ∀ x ∈ B r, p • x = 0 → x = 0)
    (hf : ∀ t : ℝ, 0 < t → t ≤ r → ∀ x ∈ B t, p • x ∈ B (a*t))
    (hup : ∀ t : ℝ, 0 < t → t ≤ r →
      ∀ S : Finset G, sep S (B t) → (S.card:ℝ) * t ^ e ≤ M) :
    (Nat.card {x : G // p • x = 0}:ℝ) ≤ a ^ e := by
  have ha' : 0 < a := lt_of_lt_of_le one_pos ha
  refine le_powers (pow_pos ha' e) (M / r^e) ?_
  intro m
  obtain ⟨S,hS,hn⟩ := kernels p hfin hsur m
  have hsep : sep S (B (r/a^m)) := by
    intro x hx y hy h
    apply sub_eq_zero.mp
    refine zero_only B hmono p a r ha hr hiso hf m (x-y) h ?_
    rw [smul_sub,(hS x).mp hx,(hS y).mp hy,sub_self]
  have hu := hup _ (by positivity) (div_le_self hr.le (one_le_pow₀ ha)) S hsep
  rw [hn, Nat.cast_pow, div_pow, ← pow_mul, Nat.mul_comm m e, pow_mul,
    ← mul_div_assoc, div_le_iff₀ (by positivity)] at hu
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact hu

set_option maxHeartbeats 1500000 in
private lemma lower_rate (B : ℝ → Set G) (p e : ℕ)
    (hfin : Finite {x : G // p • x = 0})
    (hsur : Function.Surjective (fun x : G => p • x))
    (b r M : ℝ) (hb : 1 ≤ b) (hr : 0 < r) (hM : 0 < M)
    (hback : ∀ t : ℝ, 0 < t → t ≤ r → ∀ x : G, p • x ∈ B t →
      ∃ y : G, p • y = 0 ∧ x-y ∈ B (t/b))
    (hcov : ∃ F : Finset G, cover F (B r))
    (hlo : ∀ t : ℝ, 0 < t → t ≤ r →
      ∀ S : Finset G, cover S (B t) → M ≤ (S.card:ℝ) * t ^ e) :
    b ^ e ≤ (Nat.card {x : G // p • x = 0}:ℝ) := by
  classical
  have hb' : 0 < b := lt_of_lt_of_le one_pos hb
  have hnz : Nonempty {x : G // p • x = 0} := ⟨0,smul_zero p⟩
  have hpos : 0 < (Nat.card {x : G // p • x = 0}:ℝ) := by exact_mod_cast Nat.card_pos
  obtain ⟨F,hF⟩ := hcov
  refine le_powers hpos ((F.card:ℝ)*r^e / M) ?_
  intro m
  obtain ⟨S,hS,hn⟩ := kernels p hfin hsur m
  choose σ hσ using smul_surj p hsur m
  change ∀ a : G, p^m • σ a = a at hσ
  let T := (F ×ˢ S).image fun z => σ z.1 + z.2
  have hT : cover T (B (r/b^m)) := by
    intro x
    obtain ⟨a,ha,h⟩ := hF (p^m • x)
    have hx : p^m • (x-σ a) ∈ B r := by rw [smul_sub,hσ]; exact h
    obtain ⟨y,hy,he⟩ := pull_small B p hsur b r hb hr hback m _ hx
    exact ⟨σ a+y,mem_image.mpr ⟨(a,y),mem_product.mpr ⟨ha,(hS _).mpr hy⟩,rfl⟩,
      by rw [← sub_sub]; exact he⟩
  have hd : T.card ≤ F.card * S.card :=
    card_image_le.trans (card_product F S).le
  have hl := (hlo _ (by positivity) (div_le_self hr.le (one_le_pow₀ hb)) T hT).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity))
  rw [hn, Nat.cast_mul, Nat.cast_pow, div_pow, ← pow_mul, Nat.mul_comm m e, pow_mul,
    ← mul_div_assoc, le_div_iff₀ (by positivity)] at hl
  rw [div_mul_eq_mul_div, le_div_iff₀ hM, mul_comm _ M, mul_right_comm (F.card:ℝ)]
  exact hl


set_option maxHeartbeats 1500000 in
theorem packing {G : Type} [AddCommGroup G] (g p : ℕ) (hp : 2 ≤ p)
    (hfin : Finite {x : G // p • x = 0})
    (hsur : Function.Surjective (fun x : G => p • x))
    (B : ℝ → Set G) (hmono : Monotone B)
    (hcover : ∀ t : ℝ, 0 < t → ∃ F : Finset G, ∀ x : G, ∃ a ∈ F, x - a ∈ B t)
    (hupper : ∃ (U : Set G) (φ : G → Fin g → ℂ) (F : Finset G) (r C : ℝ),
      0 < r ∧ 0 < C ∧ (∀ x : G, ∃ a ∈ F, x - a ∈ U) ∧ (∀ x ∈ U, ‖φ x‖ ≤ C) ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ t : ℝ, 0 < t → t ≤ r → ‖φ x - φ y‖ < t → x - y ∈ B (C*t))
    (hlower : ∃ (V : Set G) (ψ : G → Fin g → ℂ) (r C : ℝ),
      0 < r ∧ 0 < C ∧ (∀ w : Fin g → ℂ, ‖w‖ ≤ 1 → ∃ v ∈ V, ψ v = w) ∧
      ∀ x ∈ V, ∀ y ∈ V, ∀ t : ℝ, 0 < t → t ≤ r → x - y ∈ B t → ‖ψ x - ψ y‖ ≤ C*t)
    (hsub : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ t : ℝ, 0 < t → t ≤ r → ∀ x ∈ B t, ∀ y ∈ B t, x - y ∈ B (C*t))
    (hisol : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ B r, p • x = 0 → x = 0)
    (hexp : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ r : ℝ, 0 < r ∧
      ∀ t : ℝ, 0 < t → t ≤ r → ∀ x : G,
        (x ∈ B t → p • x ∈ B (((p:ℝ)+ε)*t)) ∧
        (p • x ∈ B t → ∃ y : G, p • y = 0 ∧ x-y ∈ B (t/((p:ℝ)-ε)))) :
    Nat.card {x : G // p • x = 0} = p ^ (2*g) := by
  obtain ⟨U,φ,F,r₁,C₁,hr₁,hC₁,hF,hb,hφ⟩ := hupper
  obtain ⟨V,ψ,r₂,C₂,hr₂,hC₂,hV,hψ⟩ := hlower
  obtain ⟨s₁,A,hs₁,hA⟩ := upper B U φ F r₁ C₁ hr₁ hC₁ hF hb hφ
  obtain ⟨s₂,D,hs₂,hD,hD'⟩ := lower B V ψ r₂ C₂ hr₂ hC₂ hV hψ hsub
  obtain ⟨s₃,hs₃,hiso⟩ := hisol
  let k := Nat.card {x : G // p • x = 0}
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hu : ∀ᶠ ε : ℝ in 𝓝[>] 0, ((p:ℝ)-ε)^(2*g) ≤ k ∧
      (k:ℝ) ≤ ((p:ℝ)+ε)^(2*g) := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε'
    have hε0 : 0 < ε := hε
    obtain ⟨r,hr,h⟩ := hexp ε hε0 hε'
    let R := min (min s₁ s₂) (min s₃ r)
    have hR : 0 < R := by unfold R; positivity
    have h₁ : R ≤ s₁ := (min_le_left ..).trans (min_le_left ..)
    have h₂ : R ≤ s₂ := (min_le_left ..).trans (min_le_right ..)
    have h₃ : R ≤ s₃ := (min_le_right ..).trans (min_le_left ..)
    have h₄ : R ≤ r := (min_le_right ..).trans (min_le_right ..)
    constructor
    · exact lower_rate B p (2*g) hfin hsur ((p:ℝ)-ε) R D (by linarith) hR hD
        (fun t ht ht' x => (h t ht (ht'.trans h₄) x).2) (hcover R hR)
        (fun t ht ht' => hD' t ht (ht'.trans h₂))
    · exact upper_rate B hmono p (2*g) hfin hsur ((p:ℝ)+ε) R A (by linarith) hR
        (fun x hx => hiso x (hmono h₃ hx))
        (fun t ht ht' x => (h t ht (ht'.trans h₄) x).1)
        (fun t ht ht' => hA t ht (ht'.trans h₁))
  have hti : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have htc : Tendsto (fun _ : ℝ => (p:ℝ)) (𝓝[>] 0) (𝓝 (p:ℝ)) := tendsto_const_nhds
  have hlo := le_of_tendsto ((htc.sub hti).pow (2*g)) (hu.mono fun _ h => h.1)
  have hhi := ge_of_tendsto ((htc.add hti).pow (2*g)) (hu.mono fun _ h => h.2)
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  exact_mod_cast le_antisymm hhi hlo

end

end MGTLocalPacking
