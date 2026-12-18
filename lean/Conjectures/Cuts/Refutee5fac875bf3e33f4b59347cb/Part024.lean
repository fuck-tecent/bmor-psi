import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part023

section
open Finset
variable {I ι : Type*} [Fintype ι] {T S : Finset I} {w : I → ι → ℤ}
    {z : I → ℤ} {B H E γ s : ℝ} {f P : ℕ}

lemma SqTgThin_sum (h : SqTgThin T S f) (g : I → ℝ) (hg : ∀ i, g i ≤ 1) :
    ∑ i ∈ T, g i ≤ (∑ i ∈ S, g i) + (f:ℝ) := by
  classical
  have hc : (T \ S).card ≤ f := by
    rw [card_sdiff_of_subset h.1]
    have := h.2
    omega
  have he : ∑ i ∈ T \ S, g i ≤ (f:ℝ) := by
    refine le_trans (sum_le_sum (fun i _ => hg i)) ?_
    simpa using Nat.cast_le (α := ℝ) |>.mpr hc
  rw [← sum_sdiff h.1,add_comm]
  exact add_le_add_right he _

lemma SqTgCoarse_thin (h : SqTgThin T S f)
    (hc : SqAnCoarse w z T B H (E+f) P) : SqAnCoarse w z S B H E P := by
  apply SqAnCoarse_use hc (fun x : {x : SqAnPhase ι // SqAnLevel w z S x ≤ E} => x.val)
  intro x
  have hg (i : I) : ‖SqAnValue (w i) (z i) x.val‖^2 ≤ 1 := by
    nlinarith [SqAnHalf (SqAnValue (w i) (z i) x.val),
      norm_nonneg (SqAnValue (w i) (z i) x.val)]
  exact (SqTgThin_sum h _ hg).trans (add_le_add_left x.prop _)

lemma SqTgScalar_thin (h : SqTgThin T S f)
    (hc : SqAnScalarCover z T (s+f) γ P) : SqAnScalarCover z S s γ P := by
  refine SqAnCover_pull hc (fun x : SqAnFrequencies z S s => ⟨x.val,?_⟩)
  exact (SqTgThin_sum h _ (fun i => SqAnInd_le _)).trans (add_le_add_left x.prop _)

variable {α a₀ : ℝ} {t a d C D k : ℕ} {κ : ℝ} {b : SqTgParams}

lemma SqTgScale_early (h : SqTgScaleInput b t a d C)
    (hb : b.budget ≤ SqTgQ α t) (hα : α ≤ 1/4) (ha : Real.sqrt t ≤ a₀) :
    100*((b.exceptions:ℝ)+b.budget) < a₀ := by
  have h1 := h.order
  have h2 := h.scale
  have ht : 1 ≤ t := by omega
  have he := SqTgScale_exception_lt h
  have hp := (SqTgStride_min (show 1 ≤ a by omega) d).trans (show SqTgStride a d ≤ _ from h.budget)
  have hq : (10000:ℝ) ≤ SqTgQ α t := by exact_mod_cast (show 10000 ≤ SqTgQ α t by omega)
  have hq' := SqTgQ_fourth hα ht
  have hx : (b.exceptions:ℝ)+b.budget ≤ 2*(SqTgQ α t:ℝ) := by
    exact_mod_cast (show b.exceptions+b.budget ≤ 2*SqTgQ α t by omega)
  have h4 : (SqTgQ α t:ℝ)^2 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (sq_nonneg _) (Nat.cast_nonneg _),← pow_mul]
    exact hq'
  exact lt_of_lt_of_le (by nlinarith : 100*((b.exceptions:ℝ)+b.budget) <
    (SqTgQ α t:ℝ)^2) (h4.trans ha)

lemma SqTgDefault_early (h : SqTgScaleInput (SqTgDefault t (SqTgQ α t) D k C κ)
    t (SqTgScale α d t) d C) (hα : α ≤ 1/4) (ha : Real.sqrt t ≤ a₀) :
    100*((⌊(SqTgQ α t:ℝ)^(1/60:ℝ)⌋₊:ℝ)+SqTgBudget (SqTgQ α t)) < a₀ := by
  have hh := h.scale
  have hq : 1 ≤ SqTgQ α t :=
    (one_le_pow₀ (le_trans (by decide : 1 ≤ 10000) hh)).trans (SqTgScale_bounds hh).1
  have he := SqTgScale_early h (SqTgBudget_le hq) hα ha
  simpa only [SqTgDefault] using he

end




section
open Finset
variable {ι κ I D Γ : Type*} [Fintype ι] [Fintype D] [AddCommGroup Γ]
    {R : κ → ι → ℤ} {l : κ → ℤ} {r : ι → ℝ}
    {t a d j B Q Z C P N k n : ℕ} {K H E₀ γ L s H₀ K₀ M ρ : ℝ} {b : SqTgParams}
    {W : I → D → SqMdDraw ι B} {z : I → ℤ} {T : Finset I}
    {v : ι → Γ} {e g : Γ}
    {A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}

theorem SqTgInputs_coarse
    (h : SqTgScaleInput b t a d C)
    (hd : SqTgDilation b t a d j (Fintype.card D) (Fintype.card ι) B Q Z K H E₀ γ L)
    (htiny : b.tiny = 1/(t:ℝ)^100) (hsmall : b.small = 1/(t:ℝ)^20)
    (hmodel : SqAnModel R ((Q:ℝ) • r) v e g A (s/B) L)
    (hrel : SqAnRelations R l Q v e) (hgen : SqAnGenerate v e g)
    (hr : ∀ i, SqAnDot (R i) r = (l i:ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (hL : 0 < L) (hs : 0 < s) (hn : (Fintype.card D:ℝ)*s^2 = Fintype.card ι)
    (hz : ∀ i ∈ T, |(z i:ℝ)+SqAnDot (SqAnWord (W i)) ((Q:ℝ) • r)| ≤ 3*L)
    (hrob : SqAnRobust R Z K) (hlen : ∀ i, SqAnLength (R i) ≤ SqTgStride a d)
    (hc : SqAnCoarse (SqAnWord ∘ W) z T B H (E₀+b.budget) P)
    (hp : SqAnScalarCover z T ((b.exceptions:ℝ)+b.budget) γ N)
    (hN : P^(j+1)*(t^101*t^101)*N ≤ b.colors)
    (hl : SqPrLocal (SqPrLetters W) (SqPrCoeffs SqPrDifference W) b.budget 2)
    (hcost : 3*(2*Fintype.card ι : ℝ) + 27*b.budget ≤ b.localBound)
    (hU : SqPrU (SqPrLetters W) (SqPrCoeffs SqPrDifference W) s ρ K₀ H₀ n (k+1))
    (hM : K₀*K ≤ M^2) (hH : M^2 ≤ H₀) (hρ : 0 < ρ)
    (hZ : ((k+1:ℕ):ℝ)*(s^2*M^2) ≤ Z*ρ^2)
    (ht : n+b.budget ≤ T.card) (hcut : M^2*b.cutoff ≤ 10*n)
    (hk : k+2 ≤ b.loss) :
    SqTgInputs b A (SqAnRows v e g (SqAnWord ∘ W) z) T := by
  have hq := (SqTgDilation_stride h hd).2.2.2
  have hD : 1 ≤ Fintype.card ι := by
    have hh : (0:ℝ) < Fintype.card ι := by rw [← hn]; positivity
    exact_mod_cast hh
  have h₀ : 0 ≤ b.tiny := le_trans (by positivity) h.tiny
  have h₁ : 0 ≤ b.large := le_trans (by positivity) h.large
  refine SqAnModel_inputs b hmodel hrel hgen hd.digit hL hs hn hz hU (SqAnRobust_real hrob)
    (zero_lt_one.trans_le hd.robust) hM hH hρ hZ ht hcut hk hl hcost h₀ h.small h₁ ?_
  intro S hS
  exact SqTgAngles_of_coarse h hd htiny hsmall hD hs hn hrob hr hb hlen
    (SqTgCoarse_thin hS hc) (SqTgScalar_thin hS hp) hl hN

end




section
open Finset
variable {t a d C : ℕ} {α a₀ L β : ℝ} {b : SqTgParams}

noncomputable def SqTgPrefixRate (α : ℝ) (t : ℕ) : ℝ :=
  (t:ℝ)^(1-1/10-(α/1000)/10:ℝ)

lemma SqTgPrefixRate_lower (hα : α ≤ 1/4) (ht : 1 ≤ t) :
    Real.sqrt t ≤ SqTgPrefixRate α t := by
  rw [Real.sqrt_eq_rpow,SqTgPrefixRate]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht) (by linarith)

noncomputable def SqTgScalarMesh (t : ℕ) (L : ℝ) : ℝ := 1/(L*(t:ℝ)^100)

lemma SqTgScalarMesh_bounds (ht : 2 < (t:ℝ)) (hL : 0 < L)
    {p : ℕ} (hβ : β*L ≤ (t:ℝ)^p) :
    0 < SqTgScalarMesh t L ∧ L*SqTgScalarMesh t L = 1/(t:ℝ)^100 ∧
    2*β < ((t^(p+101):ℕ):ℝ)*SqTgScalarMesh t L := by
  have ht0 : (0:ℝ) < t := by linarith
  unfold SqTgScalarMesh
  refine ⟨by positivity,by field_simp,?_⟩
  rw [Nat.cast_pow,pow_add,pow_succ (t:ℝ) 100]
  have hh := mul_lt_mul_of_pos_right ht (show 0 < (t:ℝ)^p by positivity)
  field_simp
  linarith only [hβ,hh]

lemma SqTgScalarMesh_count {P R p r k m : ℕ} (hP : P ≤ t^p) (hR : R ≤ t^r) :
    (P*R)^k*t^(m+101) ≤ t^((p+r)*k+(m+101)) := by
  rw [pow_add _ ((p+r)*k),pow_mul _ (p+r),pow_add _ p r]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul hP hR) _)

variable {I Ω : Type*} [Fintype Ω] {T : Finset I} {V M P R K k : ℕ}
    {Q n : ℕ → ℕ} {r : ℕ → ℝ} {ρ D γ : ℝ}
    {z : Ω → ℤ} {mask : ℕ → Ω → Prop} {x : I → Ω}

theorem SqTgEarly (h : SqTgScaleInput b t a d C)
    (hb : b.budget ≤ SqTgQ α t) (hα : α ≤ 1/4) (ha : Real.sqrt t ≤ a₀)
    (hev : SqAnChainEvent z mask Q n r V M P ρ x)
    (hp : ∀ j, j < V → SqAnProgBound z (mask j) (Q j) (r j) D ρ)
    (ht : SqAnPrefix T (fun j => mask j ∘ x) V a₀)
    (hn : ∀ j : ℕ, j < V → 2*(n j:ℝ) ≤ ((j:ℝ)+1)*a₀)
    (hr : ∀ i, i ≤ V → 0 < r i) (hV : 1/2 ≤ r V)
    (hD : 0 ≤ D) (hR : 4*D < R) (hP : 0 < P) (hM : 1 ≤ M)
    (hdepth : V+1 ≤ M^k) (hu : 0 < γ) (hQ : Q 0 = 1) (hK : 2*r 0 < K*γ) :
    SqAnScalarCover (z ∘ x) T ((b.exceptions:ℝ)+b.budget) γ ((P*R)^k*K) := by
  have hh := SqTgScale_early h hb hα ha
  have ha0 : 0 < a₀ := lt_of_le_of_lt (by positivity) hh
  exact SqAnScalarCover_early hev hp ht hn hr hV hD hR hP hM ha0 hdepth hu hQ hh hK

omit [Fintype Ω] in
theorem SqTgPrefix_from_prune {level : I → ℕ} {J l : ℕ}
    (hp : SqPrPrefix level J l a₀ T) (ha : 0 ≤ a₀)
    (hl : ∀ i ∈ T, level i < J) (hm : V*a₀ ≤ (T.card:ℝ))
    (hmask : ∀ j < V, ∀ i ∈ T, level i < l+j+1 → mask j (x i)) :
    SqAnPrefix T (fun j => mask j ∘ x) V a₀ :=
  SqPrPrefix_extend hp ha hl hm (fun j => mask j ∘ x) hmask

end




section
variable {α K H E₀ L s R σ : ℝ} {a d t C j q D B Q Z k : ℕ} {b : SqTgParams}

lemma SqTgStride_relation (ha : 10000 ≤ SqTgScale α d t) :
    (SqTgQ α t:ℝ)^(1/12:ℝ) ≤ (SqTgStride (SqTgScale α d t) d:ℝ) := by
  let M := SqTgStride (SqTgScale α d t) d
  have hm := SqTgStride_min (show 1 ≤ SqTgScale α d t by omega) d
  have hp : 0 < M := by unfold M; omega
  have hq : SqTgQ α t ≤ M^11 := by
    exact (Nat.cast_le (α := ℝ)).mp (by
      rw [Nat.cast_pow]
      exact (SqTgScale_bounds ha).2.1.trans (SqTgStride_range ha).2)
  have he := SqTgRoot_upper (a:=M) (k:=12) (j:=1) (q:=SqTgQ α t) (by decide)
    (hq.trans (Nat.pow_le_pow_right hp (by decide)))
  norm_num only [one_div,Nat.cast_ofNat,pow_one] at he ⊢
  exact he

lemma SqTgStride_third (ha : 10000 ≤ SqTgScale α d t) :
    (SqTgQ α t:ℝ)^(1/3:ℝ) ≤ (SqTgStride (SqTgScale α d t) d:ℝ)^4 := by
  have he := pow_le_pow_left₀ (by positivity) (SqTgStride_relation ha) 4
  rwa [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show (1/12:ℝ)*((4:ℕ):ℝ) = 1/3 by norm_num] at he

lemma SqTgStride_erase (ha : 10000 ≤ SqTgScale α d t)
    (hD : (t:ℝ) ≤ SqTgScale α d t*D)
    (hZ : (D:ℝ) ≤ Z*(SqTgQ α t:ℝ)^(1/3:ℝ)) :
    (t:ℝ) ≤ Z*(SqTgStride (SqTgScale α d t) d:ℝ)^5 := by
  have hu := hZ.trans (mul_le_mul_of_nonneg_left (SqTgStride_third ha) (Nat.cast_nonneg _))
  have hm := SqTgStride_min (show 1 ≤ SqTgScale α d t by omega) d
  refine hD.trans (le_trans (mul_le_mul (Nat.cast_le.mpr hm) hu
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_)
  exact le_of_eq (by ring)

lemma SqTgStride_spectral (ha : 10000 ≤ SqTgScale α d t)
    (hZ : (D:ℝ) ≤ Z*(SqTgQ α t:ℝ)^(1/3:ℝ))
    (hk : k+1 ≤ SqTgStride (SqTgScale α d t) d)
    (hR : R^2 ≤ SqTgStride (SqTgScale α d t) d)
    (hσ : 1 ≤ SqTgStride (SqTgScale α d t) d*σ) (hn : (SqTgQ α t:ℝ)*s^2 = D) :
    ((k+1:ℕ):ℝ)*(s^2*R^2) ≤ Z*σ^2 := by
  let M := (SqTgStride (SqTgScale α d t) d:ℝ)
  let q := (SqTgQ α t:ℝ)
  have hm : (SqTgScale α d t:ℝ) ≤ M :=
    Nat.cast_le.mpr (SqTgStride_min (by omega) d)
  have hm1 : 1 ≤ M := (show (1:ℝ) ≤ SqTgScale α d t by
    exact_mod_cast (show 1 ≤ _ by omega)).trans hm
  have hq : M^10 ≤ q := by
    unfold M q
    exact_mod_cast (SqTgStride_range ha).1
  have hh : 0 < q := zero_lt_one.trans_le ((one_le_pow₀ hm1).trans hq)
  have hs : q*s^2 ≤ Z*M^4 := hn.le.trans
    (hZ.trans (mul_le_mul_of_nonneg_left (SqTgStride_third ha) (Nat.cast_nonneg _)))
  have he : 1 ≤ M^2*σ^2 := by
    have hu := (one_le_pow₀ hσ (n:=2))
    rw [mul_pow] at hu
    exact hu
  have hm0 := zero_le_one.trans hm1
  refine le_trans (mul_le_mul (Nat.cast_le.mpr hk)
    (mul_le_mul_of_nonneg_left hR (sq_nonneg s)) (by positivity) hm0) ?_
  apply le_of_mul_le_mul_left _ hh
  have h1 := mul_le_mul_of_nonneg_right hs (sq_nonneg M)
  have h2 := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (Z:ℝ)*M^6 by positivity)
  have h3 := mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ hm1 (by decide : 8 ≤ 10)).trans hq)
      (by positivity : 0 ≤ (Z:ℝ)*σ^2)
  linarith only [h1,h2,h3]

lemma SqTgDilation_level (h : SqTgScaleInput b t a d C)
    (hq : a^(10000*(d+1)) ≤ q) (hqt : q ≤ t) (hE : (t:ℝ) ≤ a*E₀) :
    b.large ≤ E₀ := by
  have ha := h.scale
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le ha1)
  refine (mul_le_mul_of_nonneg_left h.largeUpper (Nat.cast_nonneg _)).trans (le_trans ?_ hE)
  rw [← pow_succ']
  refine (pow_le_pow_right₀ ha1 (show 140*(d+1)+1 ≤ 10000*(d+1) by omega)).trans ?_
  exact_mod_cast hq.trans hqt

theorem SqTgDilation_make (h : SqTgScaleInput b t (SqTgScale α d t) d C)
    (hα : α ≤ 1) (hj : (1111:ℝ) ≤ α*j) (hB : 0 < (B:ℝ)) (hBt : B ≤ t)
    (hd : D ≤ t) (hD : (t:ℝ) ≤ SqTgScale α d t*D)
    (hZ : (D:ℝ) ≤ Z*(SqTgQ α t:ℝ)^(1/3:ℝ))
    (hE : (t:ℝ) ≤ SqTgScale α d t*E₀) (hE' : E₀ ≤ t)
    (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hG : 160*K*H*(SqTgQ α t:ℝ) ≤ SqTgScale α d t*E₀)
    (hQ : (Q:ℝ) ≤ L) (hL : 0 < L) :
    SqTgDilation b t (SqTgScale α d t) d j (SqTgQ α t) D B Q Z K H E₀
      (SqTgScalarMesh t L) L := by
  have ha := h.scale
  have hat := h.order
  have ht : 1 ≤ t := by omega
  have hq := (SqTgScale_bounds ha).1
  have hqt := SqTgQ_le hα ht
  refine ⟨hq,hqt,hd,hBt,hB,SqTgStride_depth ha ht hj,SqTgDilation_level h hq hqt hE,
    hE',hH,hK,hG,hE'.trans (SqTgStride_erase ha hD hZ),hQ,?_,?_⟩
  · unfold SqTgScalarMesh
    positivity
  · unfold SqTgScalarMesh
    exact le_of_eq (by field_simp)

end




section
open Real
variable {α K : ℝ} {d t k Z q D : ℕ} {c : SqPrSizes}

noncomputable def SqTgErase (q D : ℕ) : ℕ := ⌊(D:ℝ)/(q:ℝ)^(1/4:ℝ)⌋₊

lemma SqTgErase_root (q D : ℕ) :
    SqTgErase q D = ⌊(D:ℝ)/((q:ℝ)^(1/600:ℝ))^150⌋₊ := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show (1/600:ℝ)*((150:ℕ):ℝ) = 1/4 by norm_num]
  rfl

lemma SqTgSized_budget (h : SqPrSized c) : SqTgBudget c.q = c.sample.r := by
  unfold SqTgBudget
  rw [h.rpow,show (1000:ℝ)*(1/10) = 100 by norm_num]
  rfl

lemma SqTgSized_dim (h : SqPrSized c) : c.q ≤ c.d := by
  have hh := pow_le_pow_right₀ h.q1 (show 1 ≤ 7 by decide)
  rw [pow_one] at hh
  exact Nat.cast_le.mp (hh.trans h.minimum)

lemma SqTgSized_erase (h : SqPrSized c) :
    (c.d:ℝ) ≤ SqTgErase c.q c.d*(c.q:ℝ)^(1/3:ℝ) := by
  have hq := h.q1
  have hq' := zero_lt_one.trans_le hq
  have h1 : (c.q:ℝ)^(1/4:ℝ) ≤ c.d :=
    (Real.rpow_le_rpow_of_exponent_le hq (by norm_num : (1/4:ℝ) ≤ 1)).trans
      (by rw [Real.rpow_one]; exact Nat.cast_le.mpr (SqTgSized_dim h))
  have hpos : 0 < (c.q:ℝ)^(1/4:ℝ) := by positivity
  have h2 : (2:ℝ)*(c.q:ℝ)^(1/4:ℝ) ≤ (c.q:ℝ)^(1/3:ℝ) := by
    have hh : (2:ℝ) ≤ (c.q:ℝ)^(1/12:ℝ) := by
      rw [h.rpow]
      refine le_trans (by linarith [h.X] : (2:ℝ) ≤ exp c.x) ?_
      exact exp_le_exp.mpr (by linarith [h.x0])
    refine (mul_le_mul_of_nonneg_right hh hpos.le).trans ?_
    rw [← Real.rpow_add hq',show (1/12:ℝ)+1/4 = 1/3 by norm_num]
  have h3 : 1 ≤ SqTgErase c.q c.d :=
    Nat.le_floor (by rw [Nat.cast_one,le_div_iff₀ hpos,one_mul]; exact h1)
  have h4 : (1:ℝ) ≤ SqTgErase c.q c.d := by exact_mod_cast h3
  have h5 : (c.d:ℝ)/(c.q:ℝ)^(1/4:ℝ) < (SqTgErase c.q c.d:ℝ)+1 :=
    Nat.lt_floor_add_one _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  rw [← mul_assoc,← div_le_iff₀ hpos]
  linarith only [h4,h5]

lemma SqTgSized_stride (h : SqPrSized c) (hq : c.q = SqTgQ α t)
    (ha : 10000 ≤ SqTgScale α d t) :
    exp (2*c.x) ≤ (SqTgStride (SqTgScale α d t) d:ℝ) := by
  refine le_trans ?_ (SqTgStride_relation ha)
  rw [← hq,h.rpow,exp_le_exp]
  linarith [h.x0]

lemma SqTgSized_spectral (h : SqPrSized c) (hq : c.q = SqTgQ α t)
    (ha : 10000 ≤ SqTgScale α d t) (hk : k+1 = c.L)
    (hM : 10000000*K ≤ c.M) (hK : 1 ≤ K)
    (hZ : SqTgErase c.q c.d ≤ Z) :
    ((k+1:ℕ):ℝ)*(c.s^2*(Real.sqrt (10000000*K))^2) ≤ Z*c.plan.r^2 := by
  have hh := SqTgSized_stride h hq ha
  have hx : exp c.x ≤ (SqTgStride (SqTgScale α d t) d:ℝ) :=
    (exp_le_exp.mpr (by linarith [h.x0] : c.x ≤ 2*c.x)).trans hh
  have hl : k+1 ≤ SqTgStride (SqTgScale α d t) d := by
    rw [hk]
    exact Nat.cast_le.mp (h.L.trans hx)
  have hr : Real.sqrt (10000000*K)^2 ≤ (SqTgStride (SqTgScale α d t) d:ℝ) := by
    rw [Real.sq_sqrt (by linarith)]
    exact hM.trans (h.small.trans hx)
  have hs : 1 ≤ (SqTgStride (SqTgScale α d t) d:ℝ)*c.plan.r := by
    change 1 ≤ _ * exp (-2*c.x)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (exp_pos _).le)
    rw [← Real.exp_add,show 2*c.x + -2*c.x = 0 by ring,Real.exp_zero]
  have hz : (c.d:ℝ) ≤ Z*(SqTgQ α t:ℝ)^(1/3:ℝ) := by
    rw [← hq]
    exact (SqTgSized_erase h).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hZ)
      (by positivity))
  exact SqTgStride_spectral ha hz hl hr hs (by rw [← hq]; exact h.scale)

end




section
open Finset
variable {ι π I D Γ : Type*} [Fintype ι] [Fintype D] [AddCommGroup Γ]
    {R : π → ι → ℤ} {l : π → ℤ} {r : ι → ℝ}
    {t d j B Q C P N : ℕ} {K H E₀ γ L κ α : ℝ} {c : SqPrSizes}
    {W : I → D → SqMdDraw ι B} {z : I → ℤ} {T : Finset I}
    {v : ι → Γ} {e g : Γ}
    {A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}

noncomputable abbrev SqTgList (c : SqPrSizes) (t C : ℕ) (κ : ℝ) :=
  SqTgDefault t c.q c.d (c.L-1) C κ

theorem SqTgPruned_inputs
    (hs : SqPrSized c) (hD : Fintype.card ι = c.d) (hq : Fintype.card D = c.q)
    (hα : c.q = SqTgQ α t)
    (h : SqTgScaleInput (SqTgList c t C κ) t (SqTgScale α d t) d C)
    (hd : SqTgDilation (SqTgList c t C κ) t (SqTgScale α d t) d j c.q c.d B Q
      (SqTgErase c.q c.d) K H E₀ γ L)
    (hmodel : SqAnModel R ((Q:ℝ) • r) v e g A (c.s/B) L)
    (hrel : SqAnRelations R l Q v e) (hgen : SqAnGenerate v e g)
    (hr : ∀ i, SqAnDot (R i) r = (l i:ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (hL : 0 < L) (hQ : (c.q:ℝ)*B*Q ≤ L) (hz : ∀ i ∈ T, |(z i:ℝ)| ≤ 2*L)
    (hrob : SqAnRobust R (SqTgErase c.q c.d) K)
    (hlen : ∀ i, SqAnLength (R i) ≤ (c.q:ℝ)^(1/12:ℝ))
    (hc : SqAnCoarse (SqAnWord ∘ W) z T B H (E₀+c.sample.r) P)
    (hp : SqAnScalarCover z T ((⌊(c.q:ℝ)^(1/60:ℝ)⌋₊:ℝ)+c.sample.r) γ N)
    (hN : P^(j+1)*(t^101*t^101)*N ≤ t^C)
    (hg : SqPrGood c.plan c.sample SqPrDifference W)
    (hM : 10000000*K ≤ c.M) (ht : c.n+c.sample.r ≤ T.card)
    (hcut : 10000000*K*(κ*t) ≤ 10*c.n) :
    SqTgInputs (SqTgList c t C κ) A (SqAnRows v e g (SqAnWord ∘ W) z) T := by
  let b := SqTgList c t C κ
  have he : b.budget = c.sample.r := SqTgSized_budget hs
  have hk : c.L-1+1 = c.L := by have := hs.length; omega
  have hU : SqPrU (SqPrLetters W) (SqPrCoeffs SqPrDifference W)
      c.s c.plan.r 10000000 c.H c.n (c.L-1+1) := by
    rw [hk]
    exact hg.1.2.2.2
  have hK := hd.robust
  have hm : Real.sqrt (10000000*K)^2 = 10000000*K := Real.sq_sqrt (by linarith)
  have hspec := SqTgSized_spectral hs hα h.scale hk hM hK le_rfl
  have hd' : SqTgDilation b t (SqTgScale α d t) d j (Fintype.card D)
      (Fintype.card ι) B Q (SqTgErase c.q c.d) K H E₀ γ L := by
    rw [hq,hD]
    exact hd
  refine SqTgInputs_coarse h hd' rfl rfl hmodel hrel hgen hr hb hL hs.norm
    (by rw [hq,hD]; exact hs.scale) ?_ hrob ?_ ?_ ?_ hN ?_ ?_ hU hm.ge
    (by rw [hm]; linarith only [hM,hs.half,hs.positive]) (Real.exp_pos _) hspec ?_ ?_ le_rfl
  · intro i hi
    exact SqAnScalar_size _ (SqTgScalar_multiple _ hb) (hz i hi) (by rwa [hq])
  · intro i
    exact (hlen i).trans (by rw [hα]; exact SqTgStride_relation h.scale)
  · rwa [he]
  · rwa [he]
  · rw [he]
    exact hg.2
  · rw [hD]
    exact le_rfl
  · rwa [he]
  · rw [hm]
    exact hcut

theorem SqTgPruned_select
    (hs : SqPrSized c) (ht : c.n+c.sample.r ≤ T.card)
    (h : SqTgScaleInput (SqTgList c t C κ) t (SqTgScale α d t) d C)
    {u : I → Γ} (hi : SqTgInputs (SqTgList c t C κ) A u T) :
    ∃ (r : ℕ) (S : Finset I) (n : Fin r → I → ℤ) (y : Fin r → SqAnSpace R),
      SqTgChosen (SqTgList c t C κ) (SqTgSchedule (SqTgList c t C κ)
        t (SqTgScale α d t) d C) A u T S n y ∧
      c.n ≤ S.card ∧ T.card ≤ S.card + c.sample.r ∧
      (SqTgList c t C κ).budget ≤ c.sample.r ∧ r < d := by
  have he : (SqTgList c t C κ).budget = c.sample.r := SqTgSized_budget hs
  have hv := SqTgSchedule_valid h
  obtain ⟨r,S,n,y,hq⟩ := SqTgSelect hv hi
  have hh := (SqTgThin_mono hq.thin (hv.total.trans he.le)).2
  exact ⟨r,S,n,y,hq,Nat.le_of_add_le_add_right (ht.trans hh),hh,he.le,hq.few⟩

end




section
open Filter

structure SqRdCalibration (c : SqPrSizes) (t a K B : ℕ) (κ Λ u ε C G F D δ : ℝ) : Prop where
  sized : SqPrSized c
  size : SqRdSize t c.n c.d c.q 0 (SqRdRoot c.q)
  range : 2 ≤ B
  rangeUpper : B ≤ c.q
  entropy : 64*(c.d:ℝ)*Real.log c.q ≤ c.n
  threshold : Real.exp (-c.x) ≤ δ
  width : 1 ≤ D
  robust : D*SqRdK ≤ SqRdRoot c.q
  cutoff : (c.d:ℝ) ≤ κ*t
  mass : D*SqRdK ≤ 40*c.M
  stable : (c.n:ℝ)/2 + 2*(c.d:ℝ)*c.M ≤ c.n
  flat : 2*SqRdFlatK ≤ F
  cap : 10*SqRdFlatK ≤ G
  cross : 40*SqRdCrossConstant ≤ C
  high : 50000*(27*ε) ≤ 1
  loss : 2700*D*Λ ≤ (Real.log t)^2
  limits : ∀ (m N Q : ℕ) (Y : ℝ), c.n ≤ m → m ≤ t^2 → N < K →
    1 ≤ Y → (c.q:ℝ)^2*Q ≤ Y → Real.log (1000*Y) ≤ c.n →
      SqRdLimits t m c.d c.q N Q B a (SqRdRoot c.q) Y Λ u ε C G F D δ 64

variable {c : SqPrSizes} {t a K B m Q : ℕ} {κ J Λ u ε C G F D δ α M μ Y : ℝ}

theorem SqRdCalibration.stability (h : SqRdCalibration c t a K B κ Λ u ε C G F D δ)
    (hn : c.n ≤ m) (hm : (m:ℝ) ≤ μ) :
    (c.d:ℝ) ≤ μ ∧ (m:ℝ)/2 + 2*(c.d:ℝ)*c.M ≤ μ := by
  have hh : (c.n:ℝ) ≤ m := Nat.cast_le.mpr hn
  constructor
  · linarith only [h.sized.n,Nat.cast_nonneg (α := ℝ) c.d,hh,hm]
  · linarith only [hh,hm,h.stable]

theorem SqRdCalibration.scalar (h : SqRdCalibration c t a K B κ Λ u ε C G F D δ)
    (hr : (c.q:ℝ)^2*Q*t^2 ≤ Y) : (c.q:ℝ)^2*Q ≤ Y ∧ (c.q:ℝ)*B*Q ≤ Y := by
  have hh := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.size.one)).trans hr
  refine ⟨hh,le_trans ?_ hh⟩
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.rangeUpper) (by positivity)) (by positivity)

theorem SqRdCalibration.widths (h : SqRdCalibration c t a K B κ Λ u ε C G F D δ) :
    (c.q:ℝ)^(1/12:ℝ) ≤ SqRdRoot c.q^60 ∧ SqRdRoot c.q^60 ≤ (c.q:ℝ)^2 := by
  rw [SqRd_root_rpow]
  refine ⟨Real.rpow_le_rpow_of_exponent_le h.sized.q1 (by norm_num),?_⟩
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h.sized.q1 (by norm_num)

theorem SqRdCalibration.arity (h : SqRdCalibration c t a K B κ Λ u ε C G F D δ) :
    c.q^2 ≤ c.d ∧ 4 ≤ c.n ∧ c.d ≤ t^3 := by
  have hq := (pow_le_pow_right₀ h.sized.q1 (by decide : 2 ≤ 7)).trans h.sized.minimum
  have hn : (4:ℝ) ≤ c.n := by linarith only [h.sized.n,h.sized.d1]
  have hd : (c.d:ℝ) ≤ c.n := by linarith only [h.sized.n,h.sized.d1]
  have ht := Nat.cast_pos (α := ℝ) |>.mp h.size.time
  exact ⟨by exact_mod_cast hq,by exact_mod_cast hn,
    (Nat.cast_le.mp hd).trans (h.size.upper.trans (Nat.pow_le_pow_right ht (by decide)))⟩

theorem SqRd_cut_eventual (hα : 0 < α) (hδ : 0 < δ) :
    ∀ᶠ t : ℕ in atTop, ∀ c : SqPrSizes, SqPrSized c → c.q = SqTgQ α t →
      Real.exp (-c.x) ≤ δ := by
  filter_upwards [SqRd_q_dom hα (Real.exp (-1000*Real.log δ)) 0] with t ht
  intro c hc hq
  rw [pow_zero,mul_one,← hq,hc.draws,Real.exp_le_exp] at ht
  exact (Real.exp_le_exp.mpr (by linarith : -c.x ≤ Real.log δ)).trans_eq (Real.exp_log hδ)

theorem SqRd_rank_cutoff (hκ : 0 < κ) (J : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ d : ℕ, (d:ℝ)*Real.log t ≤ J*t → (d:ℝ) ≤ κ*t := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max 1 (J/κ))] with t ht
  change max 1 (J/κ) ≤ Real.log t at ht
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  intro d hd
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le h₁)
  linarith only [hd,mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ).mp h₂) (Nat.cast_nonneg (α := ℝ) t)]

end




section
open Filter

variable {a : ℕ} {κ J Λ u ε C G F D δ α M : ℝ}

theorem SqRdFixed.calibrate (h : SqRdFixed J Λ u ε C G F δ a α)
    (hc : 40*SqRdCrossConstant ≤ C) (hκ : 0 < κ)
    (hd : 1 ≤ D) (hm : D*SqRdK ≤ 40*M) (K : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ (c : SqPrSizes) (B : ℕ),
      SqPrSized c → c.M = M → c.q = SqTgQ α t → (c.d:ℝ)*Real.log t ≤ J*t →
      (t:ℝ) ≤ 16*(a:ℝ)*c.n → c.n ≤ t^2 → 2 ≤ B → B ≤ c.q →
      SqRdCalibration c t a K B κ Λ u ε C G F D δ := by
  have hd' := zero_lt_one.trans_le hd
  have hm' : 0 ≤ M := by linarith only [hm,mul_nonneg hd'.le SqRdK_pos.le]
  filter_upwards [h.size,h.limits hd'.le (by norm_num : (0:ℝ) ≤ 64),
    h.stability hm' D,SqRd_cut_eventual h.exponent h.threshold,SqRd_rank_cutoff hκ J,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (K:ℝ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2700*D*Λ),
    eventually_ge_atTop (1:ℕ)] with t hs hl hst hδ hcut hK hlog ht
  change (K:ℝ) ≤ Real.log t at hK
  change 2700*D*Λ ≤ Real.log t at hlog
  intro c B hsize hM hq hr hn hu hb hb'
  have ht' : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast ht)
  have he := h.log_cost ht hr hn
  have hq' := SqTgSized_dim hsize
  rw [← hq] at hs hl hst he
  have hh := hs c.n c.d 0 hn hu hq' (by rwa [Nat.cast_zero])
  have hs' := hst.2 c.d c.n hr hn
  rw [← hM] at hm hs'
  refine ⟨hsize,hh,hb,hb',he,hδ c hsize hq,hd,hst.1,hcut c.d hr,hm,hs',h.flatLower,h.cap,
    hc,h.angle,hlog.trans (by simpa using pow_le_pow_right₀ hh.logOne (by decide : 1 ≤ 2)),?_⟩
  intro m N Q Y hn' hu' hk hy hratio hprice
  have hm' : (t:ℝ) ≤ 16*(a:ℝ)*m :=
    hn.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn') (by positivity))
  exact hl m c.d N Q B Y ⟨hm',hu',hq',hr,(Nat.cast_le.mpr hk.le).trans hK,hb,hb',hy,hratio,
    hprice.trans (Nat.cast_le.mpr hn')⟩

end




section
open Finset

universe uι uΓ
variable {ι : Type uι} {Γ : Type uΓ} {T A π : Type*} [Fintype T] [Fintype A]
  [AddCommGroup Γ] {c : SqPrSizes} {t a K B Q N P col j : ℕ} {S U : Finset ι}
  {κ Λ u ε C G F D δ Y μ α : ℝ} {x : ι → T → SqMdDraw A B}
  {R : π → A → ℤ} {b : π → ℤ} {r : A → ℝ} {z : ι → ℤ}
  {v : A → Γ} {e g : Γ} {W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}

structure SqRdModel (c : SqPrSizes) (t B Q : ℕ) (D Y : ℝ) (R : π → A → ℤ)
    (b : π → ℤ) (r : A → ℝ) (z : ι → ℤ) (U : Finset ι)
    (v : A → Γ) (e g : Γ) (W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)) : Prop where
  model : SqAnModel R ((Q:ℝ) • r) v e g W (c.s/B) Y
  relations : SqAnRelations R b Q v e
  generate : SqAnGenerate v e g
  phase : ∀ i, SqAnDot (R i) r = (b i:ℝ)
  bound : ∀ i, |r i| ≤ 1
  scalar : 1 ≤ Y
  ratio : (c.q:ℝ)^2*Q*t^2 ≤ Y
  price : Real.log (1000*Y) ≤ c.n
  rows : ∀ i ∈ U, |(z i:ℝ)| ≤ 2*Y
  robust : SqAnRobust R (SqTgErase c.q c.d) D
  length : ∀ i, SqAnLength (R i) ≤ (c.q:ℝ)^(1/12:ℝ)

omit [Fintype T] in
theorem SqRdModel.deletion (h : SqRdModel c t B Q D Y R b r z U v e g W)
    (hd : Fintype.card A = c.d) :
    SqAnRobust R ⌊(Fintype.card A:ℝ)/SqRdRoot c.q^150⌋₊ D := by
  rw [hd,SqRdRoot,← SqTgErase_root]
  exact h.robust

theorem SqRdModel.limits (h : SqRdModel c t B Q D Y R b r z U v e g W)
    (hc : SqRdCalibration c t a K B κ Λ u ε C G F D δ)
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q)
    (hn : c.n ≤ S.card) (hu : S.card ≤ t^2) (hk : N < K) :
    SqRdLimits t S.card (Fintype.card A) (Fintype.card T) N Q B a
      (SqRdRoot c.q) Y Λ u ε C G F D δ 64 := by
  rw [hd,hq]
  exact hc.limits _ _ _ _ hn hu hk h.scalar (hc.scalar h.ratio).1 h.price

variable [Fintype ι]

theorem SqRdModel.angles (h : SqRdModel c t B Q D Y R b r z U v e g W)
    (hc : SqRdCalibration c t a K B κ Λ u ε C G F D δ)
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q)
    (hl : SqRdLimits t S.card (Fintype.card A) (Fintype.card T) N Q B a
      (SqRdRoot c.q) Y Λ u ε C G F D δ 64)
    (ho : SqRdDrawn t c.n (SqRdRoot c.q) x) (hs : S ⊆ U)
    (hco : SqAnCoarse (SqRdWords x) z S B (SqRdBandH t c.d c.q) (SqRdBandE S.card) P)
    (hp : P ≤ t^110) (hsc : SqRdBandScalar z S t Y G F) :
    SqRdAnglesOn (SqRdSchedule t S.card (Fintype.card A) (Fintype.card T)
      (SqRdRoot c.q) Λ ε C G) R b Q r (SqRdWords x) z S B := by
  have hf := SqRd_flat_of_all hl.size hl.ready.scale hc.flat hc.cap ho.1
  have hz := SqRd_scalar_word x h.bound hl.rangeUpper hl.scalarRatio (fun i hi => h.rows i (hs hi))
  rw [← hd,← hq] at hco
  exact SqRd_band_build (hl.band hc.width hc.high hc.loss) hl.cost hl.flat C
    (h.deletion hd) h.phase h.bound (fun i => (h.length i).trans hc.widths.1)
    hz hco hp (SqAnFlat_sub hf (subset_univ S)) hsc

end




section
open Finset
universe uι uΓ
variable {ι : Type uι} {Γ : Type uΓ} {T A π : Type*} [Fintype T] [Fintype A]
  [AddCommGroup Γ] {c : SqPrSizes} {t a K B Q N P col j : ℕ} {S U : Finset ι}
  {κ Λ u ε C G F D δ Y μ α : ℝ} {x : ι → T → SqMdDraw A B}
  {R : π → A → ℤ} {b : π → ℤ} {r : A → ℝ} {z : ι → ℤ}
  {v : A → Γ} {e g : Γ} {W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
  {Z : Type*} [Fintype Z] {O : ι → Z → ℝ}
  [Fintype ι] [DecidableEq ι] [Nonempty A] [IsAddTorsionFree Γ]

noncomputable abbrev SqRdTagPlan (c : SqPrSizes) (t K col : ℕ) (κ α : ℝ) :=
  SqTgSchedule (SqTgList c t col κ) t (SqTgScale α K t) K col

structure SqRdTagFit (c : SqPrSizes) (t K col : ℕ) (κ α Λ u D : ℝ) : Prop where
  draws : c.q = SqTgQ α t
  scale : SqTgScaleInput (SqTgList c t col κ) t (SqTgScale α K t) K col
  low : SqTgLowBudget (SqTgList c t col κ) (SqRdTagPlan c t K col κ α) ((Real.log t)^10) Λ u
  cutoff : 10000000*D*(κ*t) ≤ 10*c.n

def SqRdPrepared (c : SqPrSizes) (t : ℕ) (δ : ℝ) (x : ι → T → SqMdDraw A B) : Prop :=
  SqPrGood c.plan c.sample SqPrDifference x ∧ SqRdObserved t c.n c.sample.r (SqRdRoot c.q) δ 64 x

omit [Fintype Z] [IsAddTorsionFree Γ] [AddCommGroup Γ] [Nonempty A] [DecidableEq ι] [Fintype ι] in
theorem SqRd_prepared (hc : SqRdCalibration c t a K B κ Λ u ε C G F D δ)
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q)
    (hg : SqPrGood c.plan c.sample SqPrDifference x) (ho : SqRdDrawn t c.n (SqRdRoot c.q) x) :
    SqRdPrepared c t δ x :=
  ⟨hg,SqRd_observed hc.sized hd hq hc.threshold hg ho⟩

theorem SqRdModel.bounds {tags : Fin N → ι → ℤ} {y : Fin N → SqAnSpace R}
    (h : SqRdModel c t B Q D Y R b r z U v e g W)
    (hc : SqRdCalibration c t a K B κ Λ u ε C G F D δ)
    (hf : SqRdTagFit c t K col κ α Λ u D)
    (hcurve : SqRdCurve.{uι,uΓ} Λ u a)
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q)
    (ho : SqRdPrepared c t δ x) (hu : U.card ≤ t^2)
    (hm : (U.card:ℝ) ≤ μ) (hμ : μ ≤ 2*(κ*t)*c.M)
    (hp : SqPrCross (SqPrLetters x) (SqPrCoeffs SqPrDifference x) O
      c.s c.M c.plan.u c.plan.ρ c.plan.δ μ c.plan.cross U)
    (hoff : SqTgOffsets O U z Y)
    (hi : SqTgInputs (SqTgList c t col κ) W (SqRdBaseRows v e g x z) U)
    (ht : SqTgChosen (SqTgList c t col κ) (SqRdTagPlan c t K col κ α)
      W (SqRdBaseRows v e g x z) U S tags y)
    (hn : c.n ≤ S.card)
    (hco : SqAnCoarse (SqRdWords x) z S B (SqRdBandH t c.d c.q) (SqRdBandE S.card) P)
    (hprice : P ≤ t^110) (hsc : SqRdBandScalar z S t Y G F) :
    SqCvFull (SqRdTaggedRows v e g x z tags S) (SqTgAdj W y) ∧
      SqCvGroupRound (SqRdTaggedRows v e g x z tags S) a ∧
      SqRdCellBounds (SqCvGroupSpace (SqRdTaggedRows v e g x z tags S)) Λ u a t := by
  have hs := ht.thin.1
  have hs' := card_le_card hs
  have hl := h.limits hc hd hq hn (hs'.trans hu) ht.few
  have ha := h.angles hc hd hq hl ho.2.1 hs hco hprice hsc
  have hm' := (Nat.cast_le.mpr hs').trans hm
  obtain ⟨hd',he⟩ := hc.stability hn hm'
  have hw (i : π) : SqAnLength (R i) ≤ (Fintype.card T:ℝ)^2 := by
    rw [hq]
    exact (h.length i).trans (hc.widths.1.trans hc.widths.2)
  have he' : (SqTgList c t col κ).budget ≤ c.sample.r := (SqTgSized_budget hc.sized).le
  exact SqRd_chosen_bounds hl hcurve ho.2 hc.flat hc.cap hc.robust
    (by rw [hq,hd]; exact hc.sized.scale) (by rw [hd]; exact hc.cutoff)
    (by rw [hq,hd]; exact hc.arity.1) (by rwa [hd]) hm' hμ hc.mass (by rwa [hd])
    hc.cross hu (SqRd_prune_cross hc.sized hp) hoff h.rows (by rw [hq]; exact h.ratio)
    h.bound h.model hf.scale hf.low hi ht hn he' h.phase h.relations hw (h.deletion hd) ha

theorem SqRdModel.round {tags : Fin N → ι → ℤ} {y : Fin N → SqAnSpace R}
    (h : SqRdModel c t B Q D Y R b r z U v e g W)
    (hc : SqRdCalibration c t a K B κ Λ u ε C G F D δ)
    (hf : SqRdTagFit c t K col κ α Λ u D)
    (hcurve : SqRdCurve.{uι,uΓ} Λ u a)
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q)
    (ho : SqRdPrepared c t δ x) (hu : U.card ≤ t^2)
    (hm : (U.card:ℝ) ≤ μ) (hμ : μ ≤ 2*(κ*t)*c.M)
    (hp : SqPrCross (SqPrLetters x) (SqPrCoeffs SqPrDifference x) O
      c.s c.M c.plan.u c.plan.ρ c.plan.δ μ c.plan.cross U)
    (hoff : SqTgOffsets O U z Y)
    (hi : SqTgInputs (SqTgList c t col κ) W (SqRdBaseRows v e g x z) U)
    (ht : SqTgChosen (SqTgList c t col κ) (SqRdTagPlan c t K col κ α)
      W (SqRdBaseRows v e g x z) U S tags y)
    (hn : c.n ≤ S.card)
    (hco : SqAnCoarse (SqRdWords x) z S B (SqRdBandH t c.d c.q) (SqRdBandE S.card) P)
    (hprice : P ≤ t^110) (hsc : SqRdBandScalar z S t Y G F) :
    SqCvFull (SqRdTaggedRows v e g x z tags S) (SqTgAdj W y) ∧
      SqCvGroupRound (SqRdTaggedRows v e g x z tags S) a := by
  obtain ⟨hfull,hround,_⟩ := h.bounds hc hf hcurve hd hq ho hu hm hμ hp hoff hi ht hn hco hprice hsc
  exact ⟨hfull,hround⟩

end



section
open Finset
universe uι uΓ
variable {ι : Type uι} {Γ : Type uΓ} {T A π : Type*} [Fintype T] [Fintype A]
  [AddCommGroup Γ] {c : SqPrSizes} {t a K B Q N P col j : ℕ} {S U : Finset ι}
  {κ Λ u ε C G F D δ Y μ α : ℝ} {x : ι → T → SqMdDraw A B}
  {R : π → A → ℤ} {b : π → ℤ} {r : A → ℝ} {z : ι → ℤ}
  {v : A → Γ} {e g : Γ} {W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
  {Z : Type*} [Fintype Z] {O : ι → Z → ℝ}
  [Fintype ι] [DecidableEq ι] [Nonempty A] [IsAddTorsionFree Γ]

def SqRdRounded (c : SqPrSizes) (t a K col : ℕ) (κ α : ℝ)
    (x : ι → T → SqMdDraw A B) (z : ι → ℤ) (U S : Finset ι)
    (v : A → Γ) (e g : Γ) (W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)) : Prop :=
  ∃ (N : ℕ) (tags : Fin N → ι → ℤ) (y : Fin N → SqAnSpace R),
    SqTgChosen (SqTgList c t col κ) (SqRdTagPlan c t K col κ α)
      W (SqRdBaseRows v e g x z) U S tags y ∧
    N < K ∧ SqCvFull (SqRdTaggedRows v e g x z tags S) (SqTgAdj W y) ∧
      SqCvGroupRound (SqRdTaggedRows v e g x z tags S) a

theorem SqRdModel.select
    (h : SqRdModel c t B Q D Y R b r z U v e g W)
    (hc : SqRdCalibration c t a K B κ Λ u ε C G F D δ)
    (hf : SqRdTagFit c t K col κ α Λ u D)
    (hcurve : SqRdCurve.{uι,uΓ} Λ u a)
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q)
    (ho : SqRdPrepared c t δ x) (hu : U.card ≤ t^2)
    (hm : (U.card:ℝ) ≤ μ) (hμ : μ ≤ 2*(κ*t)*c.M)
    (hp : SqPrCross (SqPrLetters x) (SqPrCoeffs SqPrDifference x) O
      c.s c.M c.plan.u c.plan.ρ c.plan.δ μ c.plan.cross U)
    (hoff : SqTgOffsets O U z Y)
    (hi : SqTgInputs (SqTgList c t col κ) W (SqRdBaseRows v e g x z) U)
    (hn : c.n+c.sample.r ≤ U.card)
    (hco : ∀ S ⊆ U, c.n ≤ S.card → (U \ S).card ≤ c.sample.r →
      SqAnCoarse (SqRdWords x) z S B (SqRdBandH t c.d c.q) (SqRdBandE S.card) P)
    (hprice : P ≤ t^110)
    (hsc : ∀ S ⊆ U, c.n ≤ S.card → (U \ S).card ≤ c.sample.r → SqRdBandScalar z S t Y G F) :
    ∃ S ⊆ U, c.n ≤ S.card ∧ (U \ S).card ≤ c.sample.r ∧
      SqRdRounded c t a K col κ α x z U S v e g W := by
  obtain ⟨N,S,n,y,ht,hn',hs,_,hN⟩ := SqTgPruned_select hc.sized hn hf.scale hi
  have hsub := ht.thin.1
  have hthin : (U \ S).card ≤ c.sample.r := by
    rw [card_sdiff_of_subset hsub]
    omega
  exact ⟨S,hsub,hn',hthin,N,n,y,ht,hN,
    h.round hc hf hcurve hd hq ho hu hm hμ hp hoff hi ht hn' (hco S hsub hn' hthin)
      hprice (hsc S hsub hn' hthin)⟩

end




section
open Finset
variable {ι : Type*} {S : Finset ι} {z : ι → ℤ}
  {t q j k : ℕ} {Y R L H a₀ s G F E : ℝ}

def SqRdPatch (z : ι → ℤ) (S : Finset ι) (t : ℕ) (Y L H a₀ : ℝ) : Prop :=
  ∀ s, 0 ≤ s → ∃ J : ℕ, (J:ℝ) ≤ Real.exp (L*Real.log t + H*⌊100*s/a₀⌋₊) ∧
    SqAnScalarCover z S s (SqRdBandGamma t Y) J

theorem SqRdPatch.band (h : SqRdPatch z S t Y L H a₀)
    (ht : 1 ≤ Real.log t) (ha : 0 < a₀) (hH : 0 ≤ H) (hG : 0 ≤ G) (hF : 0 ≤ F)
    (hl : 16*L ≤ (Real.log t)^9)
    (he : 1600*H*100000000*(F+G)*(Real.log t)^4 ≤ a₀) :
    SqRdBandScalar z S t Y G F := by
  intro E hE
  have hh := zero_lt_one.trans_le ht
  have hpos := zero_lt_one.trans_le ((one_le_pow₀ ht).trans hE)
  have hs : 0 ≤ SqRdBandStrip t G F E := by unfold SqRdBandStrip; positivity
  obtain ⟨J,hJ,hc⟩ := h _ hs
  refine ⟨J,hJ.trans (Real.exp_le_exp.mpr ?_),hc⟩
  have h₁ : L*Real.log t ≤ E/16 := by
    linarith only [hE,mul_le_mul_of_nonneg_right hl hh.le]
  have h₂ : H*(⌊100*SqRdBandStrip t G F E/a₀⌋₊:ℝ) ≤ E/16 := by
    apply (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hH).trans
    rw [← mul_div_assoc,div_le_iff₀ ha]
    unfold SqRdBandStrip
    linarith only [mul_le_mul_of_nonneg_right he hpos.le]
  linarith only [h₁,h₂]

set_option maxRecDepth 16384 in
theorem SqRd_patch_grid (ht : 100 ≤ (t:ℝ)) (hy : 0 < Y) (hq : 0 < q)
    (hr : 0 < R) (hq' : (q:ℝ) ≤ Real.exp (H*j)) (hr' : R*Y ≤ Real.exp (H*j)) :
    ∃ K : ℕ, 2*R < K*(q*SqRdBandGamma t Y) ∧
      (q:ℝ)*K ≤ Real.exp (201*Real.log t + H*j) := by
  have ht' : 0 < (t:ℝ) := by linarith
  let γ := SqRdBandGamma t Y
  have hg : 0 < γ := by unfold γ SqRdBandGamma; positivity
  let x := 2*R/(q*γ)
  have hx : 0 ≤ x := by unfold x; positivity
  refine ⟨⌈x⌉₊+1,?_,?_⟩
  · rw [← div_lt_iff₀ (by change 0 < (q:ℝ)*γ; positivity)]
    change x < ((⌈x⌉₊+1:ℕ):ℝ)
    push_cast
    linarith only [Nat.le_ceil x]
  have hh : ((⌈x⌉₊+1:ℕ):ℝ) ≤ x+2 := by
    push_cast
    linarith only [Nat.ceil_lt_add_one hx]
  have he : Real.exp (201*Real.log t) = (t:ℝ)^201 := by
    simpa only [Nat.cast_ofNat,Nat.cast_pow] using SqRd_exp_pow ht' 201
  rw [Real.exp_add,he]
  have hl : 1 ≤ (t:ℝ)^200 := one_le_pow₀ (by linarith)
  calc
    _ ≤ q*(x+2) := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
    _ = 2*(R*Y)*(t:ℝ)^200 + 2*q := by unfold x γ SqRdBandGamma; field_simp
    _ ≤ 2*Real.exp (H*j)*(t:ℝ)^200 + 2*Real.exp (H*j) := by gcongr
    _ ≤ 4*((t:ℝ)^200)*Real.exp (H*j) := by
      linarith only [mul_le_mul_of_nonneg_right hl (Real.exp_pos (H*j)).le]
    _ ≤ _ := by
      rw [pow_succ' (t:ℝ) 200]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (Real.exp_pos _).le

theorem SqRd_patch_cost {A B : ℕ} (hA : (A:ℝ) ≤ Real.exp (L*Real.log t))
    (hB : (B:ℝ) ≤ Real.exp (201*Real.log t + H*j)) (hj : j ≤ k) (hH : 0 ≤ H) :
    ((A*B:ℕ):ℝ) ≤ Real.exp ((L+201)*Real.log t+H*k) := by
  rw [Nat.cast_mul]
  refine (mul_le_mul hA hB (Nat.cast_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hH]

end




section
open Finset Filter

variable {ι Ω : Type*} [Fintype Ω] {S : Finset ι}
    {t V M P C k : ℕ} {n Q : ℕ → ℕ} {r : ℕ → ℝ}
    {ρ D a₀ H Y L G F ζ η : ℝ} {z : Ω → ℤ} {mask : ℕ → Ω → Prop} {x : ι → Ω}

set_option maxRecDepth 16384 in
theorem SqRd_patch_chain
    (hev : SqAnChainEvent z mask Q n r V M P ρ x)
    (hp : ∀ j, j < V → SqAnProgBound z (mask j) (Q j) (r j) D ρ)
    (hs : SqAnPrefix S (fun j => mask j ∘ x) V a₀)
    (hn : ∀ j : ℕ, j < V → 2*(n j:ℝ) ≤ ((j:ℝ)+1)*a₀)
    (hr : ∀ i, i ≤ V → 0 < r i) (hV : 1/2 ≤ r V)
    (hD : 0 ≤ D) (hC : 4*D < C) (hP : 0 < P) (hM : 1 ≤ M)
    (ha : 0 < a₀) (hdepth : V+1 ≤ M^k)
    (hQ : ∀ j, j ≤ V → 0 < Q j)
    (ht : 100 ≤ (t:ℝ)) (hy : 0 < Y) (hH : 0 ≤ H)
    (hQ' : ∀ j, j ≤ V → (Q j:ℝ) ≤ Real.exp (H*j))
    (hr' : ∀ j, j ≤ V → r j*Y ≤ Real.exp (H*j))
    (hcost : (((P*C)^k:ℕ):ℝ) ≤ Real.exp (L*Real.log t)) :
    SqRdPatch (z ∘ x) S t Y (L+201) H a₀ := by
  intro s _
  let j := min V ⌊100*s/a₀⌋₊
  have hj : j ≤ V := min_le_left _ _
  have ht' : 0 < (t:ℝ) := by linarith
  obtain ⟨K,hK,hk⟩ := SqRd_patch_grid ht hy (hQ j hj) (hr j hj) (hQ' j hj) (hr' j hj)
  have hg : 0 < SqRdBandGamma t Y := by unfold SqRdBandGamma; positivity
  have hh := SqAnScalarCover_chain (s := s) hev hp hs hn hr hV hD hC hP hM ha hdepth hg
    (hQ j hj) hK
  rw [← Nat.cast_mul] at hk
  exact ⟨_,SqRd_patch_cost hcost hk (min_le_right _ _) hH,hh⟩

omit [Fintype Ω] in
theorem SqRd_patch_gap (hη : 0 < η) (L F G ζ : ℝ) :
    ∀ᶠ t : ℕ in atTop, 16*L ≤ (Real.log t)^9 ∧
      1600*(2*(t:ℝ)^(1-ζ-η/3))*100000000*(F+G)*(Real.log t)^4 ≤ (t:ℝ)^(1-ζ-η/10) := by
  have he : 0 < η/3-η/10 := by linarith
  filter_upwards [SqRd_polylog he (1600*2*100000000*(F+G)) 4,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 1 (16*L)),
    eventually_ge_atTop (1:ℕ)] with t hs ht hn
  change max 1 (16*L) ≤ Real.log t at ht
  obtain ⟨hl,hh⟩ := max_le_iff.mp ht
  have ht' : 0 < (t:ℝ) := by positivity
  refine ⟨hh.trans (by simpa using pow_le_pow_right₀ hl (by decide : 1 ≤ 9)),?_⟩
  have heq : (t:ℝ)^(1-ζ-η/10) = (t:ℝ)^(η/3-η/10)*(t:ℝ)^(1-ζ-η/3) := by
    rw [← Real.rpow_add ht']
    congr 1
    ring
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (t:ℝ)^(1-ζ-η/3))]

omit [Fintype Ω] in
theorem SqRd_band_scalar_eventually {α : ℝ} (hα : 0 < α) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (L ζ : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ {ι : Type*} (z : ι → ℤ) (S : Finset ι) (Y : ℝ),
      SqRdPatch z S t Y L (2*(t:ℝ)^(1-ζ-(α/1000)/3)) ((t:ℝ)^(1-ζ-(α/1000)/10)) →
        SqRdBandScalar z S t Y G F := by
  filter_upwards [SqRd_patch_gap (by positivity : 0 < α/1000) L F G ζ,
    eventually_ge_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with t hs ht hl
  intro ι z S Y hp
  exact hp.band hl (by positivity) (by positivity) hG hF hs.1 hs.2

end





section
open Filter
variable {α J κ ε K Λ w L : ℝ} {a d t C j Q B D : ℕ} {c : SqPrSizes}

noncomputable def SqTgCoarseHeight (t : ℕ) (c : SqPrSizes) : ℝ :=
  1600*Real.log t*c.d/c.q

lemma SqTgSized_reserve (h : SqPrSized c) : c.sample.r ≤ c.n := by
  have hh : c.d ≤ c.n := by
    have hu := mul_le_mul_of_nonneg_left (show 1 ≤ 1000*c.x+3 by linarith [h.x0])
      (Nat.cast_nonneg (α := ℝ) c.d)
    exact (Nat.cast_le (α := ℝ)).mp (by linarith [h.entropy,Nat.cast_nonneg (α := ℝ) c.n])
  rw [← SqTgSized_budget h]
  exact (SqTgBudget_le (by exact_mod_cast h.q1)).trans ((SqTgSized_dim h).trans hh)

lemma SqTgSized_height (h : SqPrSized c) (ht : 1 ≤ Real.log t) :
    1 ≤ SqTgCoarseHeight t c := by
  have hq : (0:ℝ) < c.q := zero_lt_one.trans_le h.q1
  rw [SqTgCoarseHeight,le_div_iff₀ hq,one_mul]
  have hd : (c.q:ℝ) ≤ c.d := Nat.cast_le.mpr (SqTgSized_dim h)
  exact hd.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))

lemma SqTgSized_height_cost (h : SqPrSized c) (hK : 1 ≤ K) (hε : 0 < ε)
    (hD : (c.d:ℝ)*Real.log t ≤ J*t) (ha : 256000*K*J/ε ≤ a) :
    160*K*SqTgCoarseHeight t c*c.q ≤ a*(ε*t) := by
  have hq : (0:ℝ) < c.q := zero_lt_one.trans_le h.q1
  rw [SqTgCoarseHeight,mul_assoc (160*K),div_mul_cancel₀ _ hq.ne']
  have hh := mul_le_mul_of_nonneg_left hD (show 0 ≤ K by linarith)
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp ha)
    (Nat.cast_nonneg (α := ℝ) t)
  linarith only [hh,he]

lemma SqTgSize_bounds (hJ : 0 < J) (hκ : 0 < κ)
    (hD : (D:ℝ)*Real.log t ≤ J*t) (hD' : (t:ℝ) ≤ J*D*Real.log t)
    (hl : 12000*J/κ ≤ Real.log t) (ha : J*Real.log t ≤ a) :
    12000*D ≤ κ*t ∧ (t:ℝ) ≤ a*D := by
  constructor
  · have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀' hκ).mp hl)
      (Nat.cast_nonneg (α := ℝ) D)
    apply le_of_mul_le_mul_left _ hJ
    linarith only [hh,mul_le_mul_of_nonneg_left hD hκ.le]
  · linarith only [hD',mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) D)]

lemma SqTgSized_extra (h : SqPrSized c) (hq : c.q = SqTgQ α t)
    (hα : α ≤ 1/4) (ht : 1 ≤ t) (ha : 10000 ≤ SqTgScale α d t)
    (hε : 0 < ε) (hg : 1/ε ≤ (SqTgScale α d t:ℝ)) :
    (c.sample.r:ℝ) ≤ ε*t ∧ (t:ℝ) ≤ SqTgScale α d t*(ε*t) := by
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hg)
    (Nat.cast_nonneg (α := ℝ) t)
  have hh : (t:ℝ) ≤ SqTgScale α d t*(ε*t) := by linarith only [he]
  refine ⟨?_,hh⟩
  rw [← SqTgSized_budget h,hq]
  have hp : (0:ℝ) < SqTgScale α d t := by exact_mod_cast (show 0 < _ by omega)
  exact le_of_mul_le_mul_left ((SqTgBudget_scaled hα ht ha).trans hh) hp

structure SqTgCalibrated (t d j C B Q : ℕ) (c : SqPrSizes) (κ α K ε L Λ w : ℝ) : Prop where
  scale : SqTgScaleInput (SqTgList c t C κ) t (SqTgScale α d t) d C
  low : SqTgLowBudget (SqTgList c t C κ)
    (SqTgSchedule (SqTgList c t C κ) t (SqTgScale α d t) d C) ((Real.log t)^10) Λ w
  dilation : SqTgDilation (SqTgList c t C κ) t (SqTgScale α d t) d j c.q c.d B Q
    (SqTgErase c.q c.d) K (SqTgCoarseHeight t c) (ε*t) (SqTgScalarMesh t L) L
  cutoff : (c.d:ℝ) ≤ (SqTgList c t C κ).cutoff
  reserve : (c.sample.r:ℝ) ≤ ε*t
  tags : (d:ℝ) ≤ Real.log t

theorem SqTgCalibrate (hα : 0 < α) (hα' : α ≤ 1/4) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hJ : 1 ≤ J) (hK : 1 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hΛ : 0 < Λ) (hw : 0 < w) (hj : (1111:ℝ) ≤ α*j) (C : ℕ) :
    ∃ d : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (c : SqPrSizes) (B Q : ℕ) (L : ℝ),
      SqPrSized c → c.q = SqTgQ α t → (c.L:ℝ) ≤ J*Real.log t →
      (c.d:ℝ)*Real.log t ≤ J*t → (t:ℝ) ≤ J*c.d*Real.log t →
      0 < (B:ℝ) → B ≤ c.q → (Q:ℝ) ≤ L → 0 < L →
      SqTgCalibrated t d j C B Q c κ α K ε L Λ w := by
  obtain ⟨d,hd⟩ := SqTgDefault_eventually hα hα' hκ hκ' (zero_le_one.trans hJ) hΛ hw C
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := SqTgScale_real hα d
  refine ⟨d,?_⟩
  filter_upwards [hd,hl.eventually_ge_atTop (12000*J/κ),hl.eventually_ge_atTop 1,
    hl.eventually_ge_atTop d,hs.eventually_ge_atTop (256000*K*J/ε),
    hs.eventually_ge_atTop (1/ε),SqTgScale_polylog hα d J 1,eventually_ge_atTop (1:ℕ)]
    with t ht hlog hlog' htags hc he hpow ht1
  intro c B Q L h hq hk hD hD' hB hB' hQ hL
  rw [pow_one] at hpow
  obtain ⟨hsmall,hmain⟩ := SqTgSize_bounds (zero_lt_one.trans_le hJ) hκ hD hD' hlog hpow
  have hk' : ((c.L-1:ℕ):ℝ) ≤ J*Real.log t :=
    (Nat.cast_le.mpr (Nat.sub_le c.L 1)).trans hk
  obtain ⟨hscale,hlow,_,_,hdim,_,hqt,_⟩ := ht _ _ hsmall hk'
  rw [← hq] at hscale hlow hqt
  obtain ⟨hres,hcoarse⟩ := SqTgSized_extra h hq hα' ht1 hscale.scale hε he
  refine ⟨hscale,hlow,?_,?_,hres,htags⟩
  · have hh := SqTgDilation_make (Z:=SqTgErase c.q c.d) hscale (by linarith)
      hj hB (hB'.trans hqt) hdim hmain (by rw [← hq]; exact SqTgSized_erase h)
      hcoarse (mul_le_of_le_one_left (Nat.cast_nonneg _) hε')
      (SqTgSized_height h hlog') hK (by rw [← hq]; exact SqTgSized_height_cost h hK hε hD hc)
      hQ hL
    rw [← hq] at hh
    exact hh
  · change (c.d:ℝ) ≤ κ*t
    linarith [Nat.cast_nonneg (α := ℝ) c.d]

end




section
open Finset
variable {ι I D Ω : Type*} [Fintype ι] [Fintype D] [Fintype Ω]
    {t h k j d C V M B n : ℕ} {a₀ α κ U ε : ℝ} {c : SqPrSizes}
    {Q : ℕ → ℕ} {R : ℕ → ℝ} {z : Ω → ℤ} {mask : ℕ → Ω → Prop}
    {x : I → Ω} {T : Finset I}

def SqTgPrice (j k : ℕ) := 110*(j+1)+202+(250*k+103)

lemma SqTgExp_price {e : ℝ} (ht : 1 ≤ t) (hN : (n:ℝ) ≤ Real.exp e)
    (he : e ≤ k*Real.log t) : n ≤ t^k := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  have h := hN.trans (Real.exp_le_exp.mpr he)
  rw [Real.exp_nat_mul,Real.exp_log ht0] at h
  exact_mod_cast h

lemma SqTgTest_price (ht : 1 ≤ t) (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ 10*Real.log t) :
    SqAnTestCount h ≤ t^110 := by
  apply SqTgExp_price ht (SqAnTestCount_upper h hh)
  push_cast
  linarith

lemma SqTgScalar_price (hs : SqAnStagger Q R V U)
    (hc : SqAnChainGood z mask Q R V M h a₀ x)
    (hp : SqAnProgressions z mask Q R V h)
    (hpfx : SqAnPrefix T (fun j => mask j ∘ x) V a₀)
    (ht : 1 ≤ t) (hl : 1 ≤ Real.log t) (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ 10*Real.log t)
    (hm : 1 ≤ M) (ha : 0 < a₀) (hk : V+1 ≤ M^k)
    {s : ℝ} (he : 100*s < a₀) :
    SqAnScalarCover (z ∘ x) T s (SqTgScalarMesh t (R 0)) (t^(250*k+103)) := by
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ) < t := zero_lt_one.trans_le ht1
  have hu : 1/(t:ℝ)^100 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ ht1)
  have he' : 1/(1/(t:ℝ)^100) ≤ Real.exp (((100:ℕ):ℝ)*Real.log t) := by
    rw [Real.exp_nat_mul,Real.exp_log ht0,one_div,one_div,inv_inv]
  obtain ⟨N,hn,hN⟩ := SqAnScalar_price hs hc hp hpfx hh hm ha hk
    (by positivity) hu he' s
  rw [Nat.floor_eq_zero.mpr ((div_lt_one ha).mpr he),Nat.cast_zero,mul_zero,add_zero] at hN
  have hbound : N ≤ t^(250*k+103) := by
    apply SqTgExp_price ht hN
    push_cast
    linarith only [hl,mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (α := ℝ) k)]
  rw [SqTgScalarMesh,mul_comm (R 0),← div_div]
  exact SqAnCover_mono hn hbound (fun _ _ h => h)

lemma SqTgScalar_priced (hs : SqPrSized c) (hq : c.q = SqTgQ α t)
    (hf : SqTgScaleInput (SqTgList c t C κ) t (SqTgScale α d t) d C)
    (hα : α ≤ 1/4) (ha : Real.sqrt t ≤ a₀)
    (hst : SqAnStagger Q R V U)
    (hc : SqAnChainGood z mask Q R V M h a₀ x)
    (hp : SqAnProgressions z mask Q R V h)
    (hpfx : SqAnPrefix T (fun j => mask j ∘ x) V a₀)
    (hl : 1 ≤ Real.log t) (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ 10*Real.log t)
    (hm : 1 ≤ M) (hk : V+1 ≤ M^k) :
    SqAnScalarCover (z ∘ x) T ((⌊(c.q:ℝ)^(1/60:ℝ)⌋₊:ℝ)+c.sample.r)
      (SqTgScalarMesh t (R 0)) (t^(250*k+103)) := by
  have ht : 1 ≤ t := by have := hf.order; have := hf.scale; omega
  have ha' := lt_of_lt_of_le (Real.sqrt_pos.mpr (show 0 < (t:ℝ) by exact_mod_cast ht)) ha
  have hb : (SqTgList c t C κ).budget ≤ SqTgQ α t := by
    rw [← hq]
    exact SqTgBudget_le (by exact_mod_cast hs.q1)
  have he := SqTgScale_early hf hb hα ha
  rw [show (SqTgList c t C κ).budget = c.sample.r from SqTgSized_budget hs] at he
  exact SqTgScalar_price hst hc hp hpfx ht hl hh hh' hm ha' hk he

omit [Fintype Ω] in
lemma SqTgCoarse_priced {W : I → D → SqMdDraw ι B} {w : I → ℤ}
    (hD : Fintype.card ι = c.d) (hq : Fintype.card D = c.q)
    (ht : 1 ≤ t) (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ 10*Real.log t)
    (he : SqAnCoarse (SqAnWord ∘ W) w T B
      (SqAnCoarseH (Fintype.card ι) (Fintype.card D) h) (ε*t+c.sample.r) (SqAnTestCount h)) :
    SqAnCoarse (SqAnWord ∘ W) w T B (SqTgCoarseHeight t c) (ε*t+c.sample.r) (t^110) := by
  apply SqAnCover_mono he (SqTgTest_price ht hh hh')
  intro _ _ hcap
  apply hcap.trans
  rw [hD,hq,SqAnCoarseH,SqTgCoarseHeight,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (α := ℝ) c.d)]

end




section
open Real Finset
open scoped Classical

section

variable {W A D Z : Type*} [Fintype A] [Fintype D] [Fintype Z]
  [DecidableEq W] {i : W → D → A} {b : W → D → ℝ} {S T U : Finset W}
  {c : SqPrSizes} {J V k : ℕ} {a ε m : ℝ} {level : W → ℕ}



structure SqPrSlack (c : SqPrSizes) (J V : ℕ) (a ε m : ℝ) : Prop where
  pos : 0 < a
  fraction : ε ≤ 1/4
  later : (c.sample.r:ℝ) ≤ a
  prefixBudget : 16*(((J:ℝ)+V)*a) ≤ ε*m
  letters : 4*c.d ≤ ε*m
  energy : m/2 + 2*c.d*c.M ≤ m



structure SqPrSurvive (c : SqPrSizes) (i : W → D → A) (b : W → D → ℝ)
    (level : W → ℕ) (J V k : ℕ) (a ε : ℝ) (U S : Finset W) (Z : Type*) [Fintype Z] : Prop where
  sub : S ⊆ U
  mass : (U.card:ℝ) ≤ S.card + ε*U.card
  tests : c.n + c.sample.r ≤ S.card
  first : ∃ w ∈ S, level w = k
  prefixes : SqPrPrefix level J k a S
  virtual : ∀ mask : ℕ → W → Prop, (∀ j < V, ∀ w ∈ S, level w < k+j+1 → mask j w) →
    ∀ j < V, ((j:ℝ)+1)*a ≤ (S.filter (mask j)).card
  cross : SqPrCross i b (0 : W → Z → ℝ) c.s c.M c.plan.u c.plan.ρ c.plan.δ
    (U.card/2) c.plan.cross S

lemma SqPrSized.r_le (h : SqPrSized c) : (c.sample.r:ℝ) ≤ c.d := by
  rw [h.local_size]
  refine (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (le_trans ?_ h.minimum)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h.q1 (by norm_num)

lemma SqPrSized.rate_loss (h : SqPrSized c) :
    c.d * (c.q:ℝ)^(-(11/10:ℝ)) ≤ c.d :=
  mul_le_of_le_one_right (Nat.cast_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos h.q1 (by norm_num))

omit [Fintype A] [Fintype D] [Fintype Z] [DecidableEq W] in
lemma SqPrSlack.budgets (h : SqPrSlack c J V a ε m) (hm : 0 ≤ m) :
    16*(J*a) ≤ m ∧ 2*(V*a) ≤ m ∧ 2*(J*a) + 2*c.d ≤ ε*m := by
  have ha := h.pos
  have he := mul_le_mul_of_nonneg_right h.fraction hm
  have h1 : 0 ≤ J*a := by positivity
  have h2 : 0 ≤ V*a := by positivity
  constructor
  · linarith only [h1,h2,he,h.prefixBudget,hm]
  constructor
  · linarith only [h1,h2,he,h.prefixBudget,hm]
  · linarith only [h1,h2,h.prefixBudget,h.letters]

omit [Fintype A] [Fintype D] [Fintype Z] in
lemma SqPrSlack.mass (h : SqPrSlack c J V a ε U.card) (hc : SqPrSized c)
    (hn : 2*c.n ≤ U.card)
    (hT : (U.card:ℝ) ≤ T.card + 2*(J*a) + c.d*(c.q:ℝ)^(-(11/10:ℝ)))
    (hs : S ⊆ T) (hcut : (T \ S).card ≤ c.sample.r) :
    (U.card:ℝ) ≤ S.card + ε*U.card ∧ c.n+c.sample.r ≤ S.card ∧ V*a ≤ (S.card:ℝ) := by
  obtain ⟨_,h1,h2⟩ := h.budgets (Nat.cast_nonneg _)
  have he := mul_le_mul_of_nonneg_right h.fraction (Nat.cast_nonneg U.card)
  have hc' := SqPr_cut_size T S
  rw [inter_eq_right.mpr hs] at hc'
  have hu : 2*(c.n:ℝ) ≤ U.card := by exact_mod_cast hn
  have hf : ((T \ S).card:ℝ) ≤ c.sample.r := Nat.cast_le.mpr hcut
  have h3 : (U.card:ℝ) ≤ S.card + ε*U.card := by
    linarith only [hT,hc.rate_loss,hc',hf,hc.r_le,h2]
  have h4 : 0 ≤ (U.card:ℝ) := Nat.cast_nonneg _
  refine ⟨h3,?_,by linarith only [h1,he,h3,h4]⟩
  have h5 : (c.n:ℝ)+c.sample.r ≤ S.card := by
    linarith only [hc.n,hc.r_le,hu,h3,he,h4]
  exact_mod_cast h5

theorem SqPr_survive (h : SqPrSized c)
    (hd : Fintype.card A = c.d) (hq : Fintype.card D = c.q)
    (hl : SqPrLocal i b c.sample.r 2) {O : W → Z → ℝ}
    (hn : 2*c.n ≤ U.card) (hle : ∀ w ∈ U, level w < J)
    (hs : SqPrSlack c J V a ε U.card)
    (ht : T ⊆ U) (hp : SqPrPrefix level J k (2*a) T)
    (hm : (U.card:ℝ) ≤ T.card + 2*(J*a) + c.d*(c.q:ℝ)^(-(11/10:ℝ)))
    (hc : SqPrCross i b O c.s c.M c.plan.u c.plan.ρ c.plan.δ U.card c.plan.cross T)
    (hsub : S ⊆ T) (hcut : (T \ S).card ≤ c.sample.r) :
    SqPrSurvive c i b level J V k a ε U S Z := by
  obtain ⟨h1,h2,h3⟩ := hs.mass h hn hm hsub hcut
  have hp' := SqPrPrefix_stable_half hp hsub ((Nat.cast_le.mpr hcut).trans hs.later)
  have hn' := h.n0
  have hne : S.Nonempty := card_pos.mp (by omega)
  have hh : ∀ w ∈ S, level w < J := fun w hw => hle w (ht (hsub hw))
  refine ⟨hsub.trans ht,h1,h2,(SqPrPrefix_first hp' hs.pos hne hh).2,hp',
    SqPrPrefix_extend hp' hs.pos.le hh h3,?_⟩
  exact SqPrCross_main_stable hc hl (by rw [hq,hd]; exact h.scale)
    hsub hcut (by rw [hd]; exact hs.energy)

variable [Fintype W]



theorem SqPr_select (h : SqPrSized c)
    (hd : Fintype.card A = c.d) (hq : Fintype.card D = c.q) (ha : Fintype.card Z = c.a)
    (hr : SqPrReady c.plan i b) (hl : SqPrLocal i b c.sample.r 2)
    (O : W → Z → ℝ) (hn : 2*c.n ≤ U.card) (hle : ∀ w ∈ U, level w < J)
    (hs : SqPrSlack c J V a ε U.card) :
    ∃ T ⊆ U, ∃ k < J, SqPrPrefix level J k (2*a) T ∧
      (U.card:ℝ) ≤ T.card + 2*(J*a) + c.d*(c.q:ℝ)^(-(11/10:ℝ)) ∧
      SqPrCross i b O c.s c.M c.plan.u c.plan.ρ c.plan.δ U.card c.plan.cross T ∧
      ∀ S ⊆ T, (T \ S).card ≤ c.sample.r → SqPrSurvive c i b level J V k a ε U S Z := by
  obtain ⟨T,ht,k,hk,_,hp,_,hm,hc⟩ := h.trim hd hq ha hr O hn level hs.pos hle
    (hs.budgets (Nat.cast_nonneg _)).1
  exact ⟨T,ht,k,hk,hp,hm,hc,fun _ => SqPr_survive h hd hq hl hn hle hs ht hp hm hc⟩

end
end





section
open Finset
open scoped Classical

section

variable {I J A : Type*} [Fintype A] {l : ℕ}

omit [Fintype A] in
lemma SqPr_fixed_choice [Fintype I] (P : I → Finset J → Prop)
    (hm : ∀ i F G, F ⊆ G → P i G → P i F)
    (hp : ∀ F, ∃ i, P i F) : ∃ i, ∀ F, P i F := by
  by_contra! h
  choose F hF using h
  obtain ⟨i,hi⟩ := hp (univ.biUnion F)
  exact hF i (hm _ _ _ (subset_biUnion_of_mem F (mem_univ i)) hi)

def SqPrFit (G : Finset A) (v : J → A → ℝ) (M B P E : ℝ) (j : J) :
    Set ((Fin l → A → ℝ) × (J → Fin l → ℝ)) :=
  {z | (∀ k, SqPrSq (z.1 k) ≤ M) ∧ (∀ k a, z.1 k a ^ 2 ≤ B) ∧
    (∀ k, z.2 j k ^ 2 ≤ P) ∧ SqPrError G (v j) z.1 (z.2 j) ≤ E}

lemma SqPrFit_closed (G : Finset A) (v : J → A → ℝ) (M B P E : ℝ) (j : J) :
    IsClosed (SqPrFit (l := l) G v M B P E j) := by
  simp only [SqPrFit,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun k => isClosed_le ?_ continuous_const)
    (IsClosed.inter (isClosed_iInter fun k => isClosed_iInter fun a =>
      isClosed_le ?_ continuous_const) (IsClosed.inter
      (isClosed_iInter fun k => isClosed_le ?_ continuous_const)
      (isClosed_le ?_ continuous_const)))
  · unfold SqPrSq
    fun_prop
  · fun_prop
  · fun_prop
  · unfold SqPrError SqPrSubSq SqPrLinear
    fun_prop

omit [Fintype A] in
lemma SqPr_sq_interval {x B : ℝ} (h : x^2 ≤ B) : -(B+1) ≤ x ∧ x ≤ B+1 := by
  constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)]



theorem SqPrFit_compact [Nonempty J] (G : Finset A) (v : J → A → ℝ)
    {M B P E : ℝ}
    (h : ∀ F : Finset J, ∃ (u : Fin l → A → ℝ) (a : J → Fin l → ℝ),
      (∀ k, SqPrSq (u k) ≤ M) ∧ (∀ k x, (u k x)^2 ≤ B) ∧
      (∀ j k, a j k ^ 2 ≤ P) ∧ (∀ j ∈ F, SqPrError G (v j) u (a j) ≤ E)) :
    ∃ (u : Fin l → A → ℝ) (a : J → Fin l → ℝ), (∀ k, SqPrSq (u k) ≤ M) ∧
      (∀ k x, (u k x)^2 ≤ B) ∧ (∀ j k, a j k ^ 2 ≤ P) ∧
      (∀ j, SqPrError G (v j) u (a j) ≤ E) := by
  let bot : (Fin l → A → ℝ) × (J → Fin l → ℝ) :=
    (fun _ _ => -(B+1),fun _ _ => -(P+1))
  let top : (Fin l → A → ℝ) × (J → Fin l → ℝ) :=
    (fun _ _ => B+1,fun _ _ => P+1)
  have hc : IsCompact (Set.Icc bot top) := isCompact_Icc
  have hn : (Set.Icc bot top ∩ ⋂ j, SqPrFit G v M B P E j).Nonempty := by
    refine hc.inter_iInter_nonempty _ (SqPrFit_closed G v M B P E) ?_
    intro F
    obtain ⟨u,a,hu,hu',ha,he⟩ := h F
    refine ⟨(u,a),⟨⟨fun k x => (SqPr_sq_interval (hu' k x)).1,
      fun j k => (SqPr_sq_interval (ha j k)).1⟩,
      ⟨fun k x => (SqPr_sq_interval (hu' k x)).2,
      fun j k => (SqPr_sq_interval (ha j k)).2⟩⟩,?_⟩
    exact Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun hj => ⟨hu,hu',ha j,he j hj⟩
  obtain ⟨⟨u,a⟩,_,hall⟩ := hn
  have hf := Set.mem_iInter.mp hall
  obtain ⟨j⟩ := ‹Nonempty J›
  exact ⟨u,a,(hf j).1,(hf j).2.1,fun j => (hf j).2.2.1,fun j => (hf j).2.2.2⟩

end
end





section
open Finset
open scoped Classical

section

variable {W A J D Z : Type*} [Fintype A] {v : J → A → ℝ} {M B η P E : ℝ} {R N : ℕ}

theorem SqPrLocalized_compact (hM : 0 ≤ M)
    (h : ∀ F : Finset J, F.Nonempty →
      SqPrLocalized (fun j : ↥F => v j.val) M B η P E R N) :
    SqPrLocalized v M B η P E R N := by
  rcases isEmpty_or_nonempty J with hem | hn
  · refine ⟨univ,0,Fin.elim0,fun _ => 0,?_,Nat.zero_le _,fun k => Fin.elim0 k,
      fun k => Fin.elim0 k,fun j => isEmptyElim j,fun j => isEmptyElim j⟩
    simpa using hM
  let Q (i : Finset A × Fin (N+1)) (F : Finset J) : Prop :=
    ((univ \ i.1).card:ℝ) * η * B ≤ M ∧
    ∃ (u : Fin i.2.val → A → ℝ) (a : J → Fin i.2.val → ℝ),
      (∀ k, SqPrSq (u k) ≤ R*M) ∧ (∀ k x, (u k x)^2 ≤ R*B) ∧
      (∀ j k, a j k ^ 2 ≤ P*R) ∧ (∀ j ∈ F, SqPrError i.1 (v j) u (a j) ≤ E)
  have hm : ∀ i F G, F ⊆ G → Q i G → Q i F := by
    rintro i F G hFG ⟨h0,u,a,h1,h2,h3,h4⟩
    exact ⟨h0,u,a,h1,h2,h3,fun j hj => h4 j (hFG hj)⟩
  have hp : ∀ F, ∃ i, Q i F := by
    intro F
    obtain ⟨j₀⟩ := hn
    let F' := insert j₀ F
    obtain ⟨G,l,u,b,hG,hl,hu,hu',hb,he⟩ := h F' (insert_nonempty _ _)
    let r : J → ↥F' := fun j =>
      if hj : j ∈ F' then ⟨j,hj⟩ else ⟨j₀,mem_insert_self _ _⟩
    refine ⟨(G,⟨l,by omega⟩),hG,u,fun j => b (r j),hu,hu',fun j => hb (r j),?_⟩
    intro j hj
    have hh : j ∈ F' := mem_insert_of_mem hj
    have hr : r j = ⟨j,hh⟩ := by simp [r,hh]
    simpa only [hr] using he (r j)
  obtain ⟨⟨G,k⟩,hh⟩ := SqPr_fixed_choice Q hm hp
  obtain ⟨u,a,hu,hu',ha,he⟩ := SqPrFit_compact (l := k.val) G v
    (M := R*M) (B := R*B) (P := P*R) (E := E) (fun F => (hh F).2)
  exact ⟨G,k.val,u,a,(hh ∅).1,Nat.le_of_lt_succ k.isLt,hu,hu',ha,he⟩

theorem SqPrLocalized_subspace (h : SqPrLocalized v M B η P E R N) :
    ∃ (G : Finset A) (V : Submodule ℝ (A → ℝ)), ((univ \ G).card:ℝ)*η*B ≤ M ∧
    Module.finrank ℝ V ≤ N ∧
    (∀ j, ∃ y ∈ V, SqPrSq (fun x => (if x ∈ G then v j x else 0) - y x) ≤ E) := by
  obtain ⟨G,l,u,a,hG,hl,_,_,_,he⟩ := h
  let U (k : Fin l) (x : A) := if x ∈ G then u k x else 0
  let V := Submodule.span ℝ (Set.range U)
  have hn : Module.finrank ℝ V ≤ l := by
    simpa only [Fintype.card_fin,V,Set.finrank] using (finrank_range_le_card (R := ℝ) U)
  refine ⟨G,V,hG,hn.trans hl,?_⟩
  intro j
  let y : A → ℝ := ∑ k, a j k • U k
  have hy : y ∈ V := Submodule.sum_mem _ (fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k)))
  refine ⟨y,hy,le_trans (le_of_eq ?_) (he j)⟩
  unfold SqPrSq SqPrError SqPrSubSq
  rw [← sum_subset (subset_univ G) (f := fun x => ((if x ∈ G then v j x else 0)-y x)^2)
    (by intro x _ hx; simp [hx,y,Finset.sum_apply,U])]
  exact sum_congr rfl fun x hx => by
    simp [hx,y,Finset.sum_apply,U,SqPrLinear]

variable [Fintype D] [Fintype Z]

theorem SqPr_localize_all {i : W → D → A} {c : W → D → ℝ}
    {s r K H t : ℝ} (hb : SqPrSignBudget (Fintype.card A) s r K H t B)
    {n L : ℕ} (hu : SqPrU i c s r K H n L)
    {T : Finset W} (hne : T.Nonempty) (hn : n ≤ T.card) (hm : M ≤ H/2)
    (hv : ∀ j, SqPrSq (v j) ≤ M) {O : W → Z → ℝ} {a : J → Z → ℝ}
    (hy : ∀ j, SqPrSubSq T (SqPrTestEval i c s O (v j) (a j)) ≤ 2*T.card)
    (hR : 0 < R) (hL : Fintype.card Z + L ≤ R)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hη : η^2*M ≤ 1)
    (hN : (4*K+2) * R * (R*M) < N) :
    SqPrLocalized v M B η (4*K+2) (4*(4*K+2)+6) R N := by
  refine SqPrLocalized_compact (v := v) (η := η) (N := N) (R := R) (B := B) hM ?_
  intro F hF
  have : Nonempty ↥F := hF.to_subtype
  exact SqPr_localize (v := fun j : ↥F => v j.val) (O := O) (a := fun j : ↥F => a j.val) hb hu hne hn hm
    (fun j => hv j.val) (fun j => hy j.val) hR hL hM hB hη hN

end
end





section
open Real Finset
open scoped Classical

section

noncomputable def SqPrRadius (L : ℕ) : ℝ := (100*(L:ℝ))⁻¹

noncomputable def SqPrCap (s : ℝ) (L : ℕ) : ℝ := (40000*s^2*(L:ℝ)^3)⁻¹

lemma SqPr_log_sign {s H : ℝ} {d L : ℕ} (hs : 0 < s) (hH : 0 < H)
    (hL : 12 ≤ (L:ℝ)) (hd : (d:ℝ) ≤ exp L) :
    SqPrSignBudget d s (SqPrRadius L) 10000000 H (400*s*(L:ℝ)^2) (SqPrCap s L) := by
  have hl : 0 < (L:ℝ) := by linarith
  refine ⟨hs,by unfold SqPrRadius; positivity,hH,by norm_num,by positivity,?_⟩
  have he : (400*s*(L:ℝ)^2)^2 * SqPrCap s L / 2 -
      400*s*(L:ℝ)^2*(SqPrRadius L/s) = -2*(L:ℝ) := by
    unfold SqPrCap SqPrRadius
    field_simp
    ring
  have h2 : (2:ℝ)^12 ≤ exp ((12:ℕ)*(1:ℝ)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
  norm_num at h2
  have h3 := h2.trans (exp_le_exp.mpr hL)
  rw [he]
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
  rw [mul_left_comm,← exp_add,show (L:ℝ) + -2*L = -(L:ℝ) by ring,exp_neg,← div_eq_mul_inv]
  exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [h3])

lemma SqPr_log_omit {s M z d q : ℝ} {L : ℕ} (hs : 0 < s) (hm : 0 ≤ M)
    (hL : 0 < (L:ℝ)) (hq : 0 < q) (hn : q*s^2 = d)
    (hz : z*(1+M)⁻¹*SqPrCap s L ≤ M) :
    z ≤ 40000 * M * (1+M) * (L:ℝ)^3 * d/q := by
  have he : 0 < 1+M := by linarith
  have h' : z ≤ M * (40000*s^2*(L:ℝ)^3) * (1+M) := by
    unfold SqPrCap at hz
    rw [← div_eq_mul_inv,← div_eq_mul_inv] at hz
    exact (div_le_iff₀ he).mp ((div_le_iff₀ (by positivity)).mp hz)
  refine h'.trans (le_of_eq ?_)
  rw [← hn]
  field_simp

lemma SqPr_log_eta {M : ℝ} (h : 0 ≤ M) : ((1+M)⁻¹)^2*M ≤ 1 := by
  rw [inv_pow]
  exact (inv_mul_le_iff₀ (by positivity)).mpr (by nlinarith)

variable {W A J D Z : Type*} [Fintype A] [Fintype D] [Fintype Z]




theorem SqPr_polylog {i : W → D → A} {b : W → D → ℝ} {s M H : ℝ} {n L : ℕ}
    (hu : SqPrU i b s (SqPrRadius L) 10000000 H n L)
    (hs : 0 < s) (hscale : (Fintype.card D:ℝ)*s^2 = Fintype.card A)
    (hq : 0 < (Fintype.card D:ℝ)) (hL : 12 ≤ (L:ℝ))
    (hd : (Fintype.card A:ℝ) ≤ exp L) (hH : 0 < H)
    {T : Finset W} (hne : T.Nonempty) (hn : n ≤ T.card) (hM : 0 ≤ M) (hm : M ≤ H/2)
    {v : J → A → ℝ} (hv : ∀ j, SqPrSq (v j) ≤ M)
    {O : W → Z → ℝ} {a : J → Z → ℝ}
    (hy : ∀ j, SqPrSubSq T (SqPrTestEval i b s O (v j) (a j)) ≤ 2*T.card) :
    ∃ (G : Finset A) (V : Submodule ℝ (A → ℝ)),
      ((univ \ G).card:ℝ) ≤ 40000 * M * (1+M) * (L:ℝ)^3 * Fintype.card A/Fintype.card D ∧
      (Module.finrank ℝ V:ℝ) ≤ 40000002 * ((Fintype.card Z:ℝ)+L)^2 * M + 1 ∧
      ∀ j, ∃ y ∈ V, SqPrSq (fun x => (if x ∈ G then v j x else 0)-y x) ≤ 160000014 := by
  let R := Fintype.card Z + L
  let X := (4*10000000+2:ℝ) * R * (R*M)
  let N := ⌊X⌋₊+1
  have hl : 0 < (L:ℝ) := by linarith
  have hR : 0 < R := Nat.add_pos_right _ (Nat.cast_pos.mp hl)
  have hN : X < N := by simpa only [N,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one X
  have hB : 0 ≤ SqPrCap s L := by unfold SqPrCap; positivity
  have hb := SqPr_log_sign hs hH hL hd
  have hh := SqPr_localize_all (O := O) (a := a) (v := v) hb hu hne hn hm hv hy hR
    le_rfl hM hB (SqPr_log_eta hM) hN
  obtain ⟨G,V,hG,hv',hy'⟩ := SqPrLocalized_subspace hh
  refine ⟨G,V,SqPr_log_omit hs hM hl hq hscale hG,?_,?_⟩
  · have hn' : (N:ℝ) ≤ X+1 := by
      simp only [N,Nat.cast_add,Nat.cast_one]
      exact add_le_add (Nat.floor_le (by unfold X; positivity)) le_rfl
    refine (Nat.cast_le.mpr hv').trans (hn'.trans (le_of_eq ?_))
    simp only [X,R,Nat.cast_add]
    ring
  · norm_num at hy'
    exact hy'

end
end





section
open Real Finset
open scoped Classical

section

variable {W A D : Type*} [Fintype A] [Fintype D]
  {c : SqPrSizes} {B : ℕ} {i : W → D → A} {b : W → D → ℝ}

lemma SqPrU_mono {s r r' K K' H H' : ℝ} {n n' L : ℕ}
    (hu : SqPrU i b s r K H n L) (hr : r' ≤ r) (hk : K ≤ K')
    (hh : H' ≤ H) (hn : n ≤ n') : SqPrU i b s r' K' H' n' L := by
  intro T ht G v hg hf hH he
  refine hu T (hn.trans ht) G v ?_ (fun a ha j => (hf a ha j).trans hr)
    (fun j => (hH j).trans hh) he
  exact fun u => (mul_le_mul_of_nonneg_right hk (SqPrSq_nonneg _)).trans (hg u)

lemma SqPrSized.width (h : SqPrSized c) : c.plan.r ≤ SqPrRadius c.L := by
  have hl : 0 < (c.L:ℝ) := Nat.cast_pos.mpr h.length
  simp only [SqPrSizes.plan,SqPrRadius,neg_mul,exp_neg]
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact (mul_le_mul (by linarith only [h.X] : 100 ≤ exp c.x) h.L hl.le (exp_pos _).le).trans
    (by rw [← exp_add,two_mul])

lemma SqPrSized.width_cost (h : SqPrSized c) : c.L * SqPrRadius c.L ≤ 100 := by
  have hl : 0 < (c.L:ℝ) := Nat.cast_pos.mpr h.length
  rw [SqPrRadius,← div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

noncomputable def SqPrSizes.wide (c : SqPrSizes) : SqPrPlan :=
  { c.plan with r := SqPrRadius c.L }

lemma SqPrSized.wide_sampling (h : SqPrSized c) : SqPrSampling c.wide c.sample c.d c.q c.N :=
  { h.sampling with flat := h.width_cost }

variable [DecidableEq W]

def SqPrComplete (c : SqPrSizes) (g : W → D → A × Fin B × Fin B) : Prop :=
  SqPrGood c.plan c.sample SqPrDifference g ∧
  SqPrU (SqPrLetters g) (SqPrCoeffs SqPrDifference g) c.s (SqPrRadius c.L)
    10000000 c.H c.n c.L ∧ SqPrP c.q c.d c.n c.a c.M g

variable [Fintype W]

theorem SqPrSized.complete (h : SqPrSized c)
    (hd : Fintype.card A = c.d) (hq : Fintype.card D = c.q)
    {g : W → D → A × Fin B × Fin B} (hg : SqPrGood c.wide c.sample SqPrDifference g) :
    SqPrComplete c g := by
  have h' : SqPrGood c.plan c.sample SqPrDifference g :=
    ⟨⟨hg.1.1,hg.1.2.1,hg.1.2.2.1,SqPrU_mono hg.1.2.2.2 h.width le_rfl le_rfl le_rfl⟩,hg.2⟩
  exact ⟨h',hg.1.2.2.2,h.main hd hq h'⟩

variable [Nonempty A] [Nonempty D] [DecidableEq A] [DecidableEq D]

theorem SqPr_complete_probability (h : SqPrSized c)
    (hd : Fintype.card A = c.d) (hq : Fintype.card D = c.q)
    (hN : Fintype.card W = c.N) (hb : 2 ≤ B) :
    SqPrProb (fun g : W → D → A × Fin B × Fin B => ¬ SqPrComplete c g) ≤ 3/c.d := by
  have hs : SqPrSampling c.wide c.sample (Fintype.card A) (Fintype.card D)
      (Fintype.card W) := by
    rw [hd,hq,hN]
    exact h.wide_sampling
  refine (SqPrProb_mono fun _ hf hg => hf (h.complete hd hq hg)).trans
    ((SqPr_smooth_probability hs hb).trans ?_)
  rw [hd,hq,hN]
  exact h.failure

end
end





section
open Real Filter

section

noncomputable def SqPrAt (t α b M : ℝ) (d N a : ℕ) : SqPrSizes where
  x := log (⌊t^α⌋₊:ℝ) / 1000
  s := sqrt (d/(⌊t^α⌋₊:ℝ))
  M := M
  H := (log t)^8
  d := d
  q := ⌊t^α⌋₊
  N := N
  a := a
  n := ⌊b*t/2⌋₊
  L := ⌈20*log t⌉₊

noncomputable def SqPrBase (q : ℕ) : ℕ := ⌈(q:ℝ)^(1/100:ℝ)⌉₊

structure SqPrLarge (t α b M C : ℝ) (a : ℕ) : Prop where
  pos : 0 < t
  logs : (a:ℝ)+1 ≤ log t
  limit : C ≤ log t
  power : 60000 ≤ α*log t
  words : 10 ≤ b*t
  rank : 22*log t ≤ exp (α/2000*log t)
  mass : 2*M ≤ log t
  cap : (log t)^8 ≤ exp (α/2*log t)
  stable : 4*C*M ≤ b*log t



structure SqPrEnvelope (t C : ℝ) (d N : ℕ) : Prop where
  min : exp (4/5*log t) ≤ d
  max : (d:ℝ)*log t ≤ C*t
  count : (N:ℝ) ≤ exp (12/5*log t)

theorem SqPr_log_small {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, log t ≤ c * exp (r*log t) := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound hc,
    eventually_gt_atTop (1:ℝ)] with t h ht
  have ht' : 0 < t := zero_lt_one.trans ht
  rw [Real.norm_of_nonneg (Real.log_pos ht).le,Real.norm_of_nonneg
    (Real.rpow_pos_of_pos ht' r).le,Real.rpow_def_of_pos ht',mul_comm (log t)] at h
  exact h

theorem SqPr_log_eighth {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t : ℝ in atTop, (log t)^8 ≤ exp (r*log t) := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 8 hr).bound
    (show (0:ℝ) < 1 by norm_num),eventually_gt_atTop (1:ℝ)] with t h ht
  have ht' : 0 < t := zero_lt_one.trans ht
  have hl := log_pos ht
  have he : log t ^ (8:ℝ) = log t ^ (8:ℕ) := by norm_cast
  rw [he,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg
    (Real.rpow_pos_of_pos ht' r).le,Real.rpow_def_of_pos ht',mul_comm (log t) r,one_mul] at h
  exact h

variable {α b C M t : ℝ} {a d N : ℕ}

theorem SqPr_large_eventually (ha : 0 < α) (hb : 0 < b) (M C : ℝ) (a : ℕ) :
    ∀ᶠ t : ℝ in atTop, SqPrLarge t α b M C a := by
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually_ge_atTop ((a:ℝ)+1),
    tendsto_log_atTop.eventually_ge_atTop C,tendsto_log_atTop.eventually_ge_atTop (60000/α),
    eventually_ge_atTop (10/b),SqPr_log_small (r := α/2000) (c := 1/22) (by positivity)
    (by norm_num),tendsto_log_atTop.eventually_ge_atTop (2*M),
    SqPr_log_eighth (r := α/2) (by positivity),
    tendsto_log_atTop.eventually_ge_atTop (4*C*M/b)] with t ht h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨ht,h1,h2,?_,?_,?_,h6,h7,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ ha).mp h3
  · rw [mul_comm]
    exact (div_le_iff₀ hb).mp h4
  · linarith only [h5]
  · rw [mul_comm b]
    exact (div_le_iff₀ hb).mp h8

lemma SqPrLarge.log1 (h : SqPrLarge t α b M C a) : 1 ≤ log t :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans h.logs

lemma SqPrLarge.log0 (h : SqPrLarge t α b M C a) : 0 < log t := zero_lt_one.trans_le h.log1

lemma SqPrLarge.power_low (h : SqPrLarge t α b M C a) :
    exp (α/2*log t) ≤ (⌊t^α⌋₊:ℝ) := by
  have h1 : 2 ≤ exp (α/2*log t) :=
    exp_one_gt_two.le.trans (exp_le_exp.mpr (by linarith only [h.power]))
  have h2 : exp (α/2*log t)^2 = t^α := by
    rw [SqPr_exp_sq,rpow_def_of_pos h.pos]
    congr 1
    ring
  nlinarith only [h1,h2,Nat.lt_floor_add_one (t^α)]

lemma SqPrLarge.q (h : SqPrLarge t α b M C a) : 0 < (⌊t^α⌋₊:ℝ) :=
  (exp_pos _).trans_le h.power_low

lemma SqPrLarge.log_low (h : SqPrLarge t α b M C a) :
    α/2*log t ≤ log (⌊t^α⌋₊:ℝ) := by
  simpa only [log_exp] using Real.log_le_log (exp_pos _) h.power_low

lemma SqPrLarge.log_high (h : SqPrLarge t α b M C a) :
    log (⌊t^α⌋₊:ℝ) ≤ α*log t := by
  rw [← log_rpow h.pos]
  exact Real.log_le_log h.q (Nat.floor_le (rpow_pos_of_pos h.pos _).le)

lemma SqPrLarge.X (h : SqPrLarge t α b M C a) :
    22*log t ≤ exp (log (⌊t^α⌋₊:ℝ)/1000) :=
  h.rank.trans (exp_le_exp.mpr (by linarith only [h.log_low]))

lemma SqPrLarge.base (h : SqPrLarge t α b M C a) : 2 ≤ SqPrBase ⌊t^α⌋₊ := by
  have h1 : 1 < (⌊t^α⌋₊:ℝ) :=
    lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by linarith only [h.power])) h.power_low
  have h2 := (one_lt_rpow h1 (by norm_num : (0:ℝ) < 1/100)).trans_le (Nat.le_ceil _)
  exact_mod_cast h2

lemma SqPrLarge.levels (h : SqPrLarge t α b M C a) :
    (a:ℝ) + (⌈20*log t⌉₊:ℝ) ≤ exp (log (⌊t^α⌋₊:ℝ)/1000) := by
  have h0 := h.log0
  have hl := Nat.ceil_lt_add_one (by positivity : 0 ≤ 20*log t)
  linarith only [hl,h.logs,h.X,h0]

lemma SqPrLarge.level_min (h : SqPrLarge t α b M C a) : 12 ≤ (⌈20*log t⌉₊:ℝ) := by
  linarith only [Nat.le_ceil (20*log t),h.log1]

lemma SqPrLarge.n_low (h : SqPrLarge t α b M C a) :
    2/5*(b*t) ≤ (⌊b*t/2⌋₊:ℝ) := by
  linarith only [h.words,Nat.lt_floor_add_one (b*t/2)]

lemma SqPrLarge.n_high (h : SqPrLarge t α b M C a) {m : ℕ} (hm : b*t ≤ m) :
    2*⌊b*t/2⌋₊ ≤ m := by
  have hb : 0 ≤ b*t/2 := by linarith only [h.words]
  have hh : 2*(⌊b*t/2⌋₊:ℝ) ≤ m := by linarith only [hm,Nat.floor_le hb]
  exact_mod_cast hh

end
end




section
open Real Filter

section

variable {α b C M t : ℝ} {a d N : ℕ}

lemma SqPrEnvelope.d0 (e : SqPrEnvelope t C d N) : 0 < (d:ℝ) :=
  (exp_pos _).trans_le e.min

lemma SqPrLarge.letters (h : SqPrLarge t α b M C a) (e : SqPrEnvelope t C d N) :
    (d:ℝ) ≤ t := by
  apply le_of_mul_le_mul_right _ h.log0
  rw [mul_comm t]
  exact e.max.trans (mul_le_mul_of_nonneg_right h.limit h.pos.le)

lemma SqPrLarge.letters_exp (h : SqPrLarge t α b M C a) (e : SqPrEnvelope t C d N) :
    (d:ℝ) ≤ exp (⌈20*log t⌉₊:ℝ) := by
  refine (h.letters e).trans ?_
  exact (exp_log h.pos).symm.trans_le
    (exp_le_exp.mpr (by linarith only [h.log0,Nat.le_ceil (20*log t)]))

lemma SqPrLarge.min (h : SqPrLarge t α b M C a) (e : SqPrEnvelope t C d N)
    (hα : α ≤ 1/10) : (⌊t^α⌋₊:ℝ)^7 ≤ d := by
  refine le_trans ?_ e.min
  have he : (⌊t^α⌋₊:ℝ)^7 = exp (7*log (⌊t^α⌋₊:ℝ)) := by
    rw [show (7:ℝ) = ↑(7:ℕ) by norm_num,exp_nat_mul,exp_log h.q]
  rw [he,exp_le_exp]
  linarith only [h.log_high,mul_le_mul_of_nonneg_right hα h.log0.le,h.log0]

lemma SqPrLarge.maximum (h : SqPrLarge t α b M C a) (e : SqPrEnvelope t C d N) :
    (d:ℝ) ≤ exp (exp (log (⌊t^α⌋₊:ℝ)/1000)) := by
  refine (h.letters e).trans ?_
  exact (exp_log h.pos).symm.trans_le
    (exp_le_exp.mpr (by linarith only [h.log0,h.X]))

lemma SqPrEnvelope.cube (e : SqPrEnvelope t C d N) : (N:ℝ) ≤ (d:ℝ)^3 := by
  refine e.count.trans (le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le e.min 3))
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  linarith

lemma SqPrLarge.list (h : SqPrLarge t α b M C a) (e : SqPrEnvelope t C d N) :
    (N:ℝ) ≤ exp ((⌈20*log t⌉₊:ℝ)/8) :=
  e.count.trans (exp_le_exp.mpr (by linarith only [h.log0,Nat.le_ceil (20*log t)]))

lemma SqPrLarge.entropy (h : SqPrLarge t α b M C a) (e : SqPrEnvelope t C d N)
    (ha : 0 < α) (hα : 48*C*α ≤ b) :
    d * (1000*(log (⌊t^α⌋₊:ℝ)/1000)+3) ≤ (⌊b*t/2⌋₊:ℝ)/16 := by
  have h1 : 1000*(log (⌊t^α⌋₊:ℝ)/1000)+3 ≤ (6/5)*α*log t := by
    linarith only [h.log_high,h.power]
  have h2 := mul_le_mul_of_nonneg_left h1 e.d0.le
  have h3 := mul_le_mul_of_nonneg_right e.max ha.le
  have h4 := mul_le_mul_of_nonneg_right hα h.pos.le
  linarith only [h2,h3,h4,h.n_low]

lemma SqPrLarge.stability (h : SqPrLarge t α b M C a) (e : SqPrEnvelope t C d N)
    (hm : 0 ≤ M) {m : ℝ} (hsize : b*t ≤ m) : m/2 + 2*d*M ≤ m := by
  apply le_of_mul_le_mul_right _ h.log0
  linarith only [mul_le_mul_of_nonneg_right e.max hm,
    mul_le_mul_of_nonneg_right h.stable h.pos.le,
    mul_le_mul_of_nonneg_right hsize h.log0.le]

theorem SqPrLarge.sized (h : SqPrLarge t α b M C a) (e : SqPrEnvelope t C d N)
    (ha : 0 < α) (hα : α ≤ 1/10) (hcost : 48*C*α ≤ b) (hm : 0 ≤ M) :
    SqPrSized (SqPrAt t α b M d N a) := by
  have hd := e.d0
  have hq := h.q
  have hl := h.log0
  constructor
  · simp only [SqPrAt]
    linarith only [h.power,h.log_low]
  · exact Real.sqrt_pos.mpr (div_pos hd hq)
  · simp only [SqPrAt]
    rw [show 1000*(log (⌊t^α⌋₊:ℝ)/1000) = log (⌊t^α⌋₊:ℝ) by ring,exp_log hq]
  · simp only [SqPrAt]
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hq.ne']
  · exact hm
  · simp only [SqPrAt]
    linarith only [h.mass,h.log0,h.X]
  · simp only [SqPrAt]
    have h8 : log t ≤ (log t)^8 := le_self_pow₀ h.log1 (by norm_num)
    linarith only [h8,h.mass]
  · exact pow_pos hl _
  · exact h.cap.trans h.power_low
  · exact h.min e hα
  · exact h.maximum e
  · exact e.cube
  · exact h.list e
  · exact Nat.cast_pos.mp (by linarith only [h.level_min] : 0 < (⌈20*log t⌉₊:ℝ))
  · exact h.levels
  · exact h.entropy e ha hcost



theorem SqPr_envelope_eventually {B : ℝ} (hB : 0 < B) (K : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ (d N : ℕ), (B/2)*t ≤ (d:ℝ)*log t →
      (d:ℝ)*log t ≤ (4/3*B)*t → (N:ℝ) ≤ K*t^2 →
      SqPrEnvelope t (4/3*B) d N := by
  filter_upwards [SqPr_log_small (r := 1/5) (c := B/2) (by norm_num) (by positivity),
    eventually_gt_atTop (1:ℝ), (tendsto_rpow_atTop
      (show (0:ℝ) < 2/5 by norm_num)).eventually_ge_atTop K] with t hl ht hk
  intro d N hd hd' hn
  have ht' : 0 < t := zero_lt_one.trans ht
  refine ⟨?_,hd',hn.trans ?_⟩
  · apply le_of_mul_le_mul_right _ (log_pos ht)
    refine (mul_le_mul_of_nonneg_left hl (exp_pos _).le).trans (le_trans ?_ hd)
    rw [mul_left_comm,← exp_add,show 4/5*log t+1/5*log t = log t by ring,exp_log ht']
  · refine (mul_le_mul_of_nonneg_right hk (sq_nonneg _)).trans ?_
    have he : t^2 = exp (2*log t) := by rw [← SqPr_exp_sq,exp_log ht']
    rw [rpow_def_of_pos ht',he,← exp_add,exp_le_exp]
    linarith

end
end




section
open Real Filter
open scoped Topology Classical

section


noncomputable abbrev SqPrPopulation (t α : ℝ) (d N : ℕ) :=
  Fin N → Fin ⌊t^α⌋₊ → Fin d × Fin (SqPrBase ⌊t^α⌋₊) × Fin (SqPrBase ⌊t^α⌋₊)

noncomputable def SqPrAtFailure (t α b M : ℝ) (d N a : ℕ) : ℝ :=
  SqPrProb (fun g : SqPrPopulation t α d N => ¬ SqPrComplete (SqPrAt t α b M d N a) g)

variable {α b C M t B K : ℝ} {a d N : ℕ}

theorem SqPrLarge.failure (h : SqPrLarge t α b M C a) (e : SqPrEnvelope t C d N)
    (ha : 0 < α) (hα : α ≤ 1/10) (hcost : 48*C*α ≤ b) (hm : 0 ≤ M) :
    SqPrAtFailure t α b M d N a ≤ 3/d := by
  have : NeZero d := ⟨(Nat.cast_pos.mp e.d0).ne'⟩
  have : NeZero ⌊t^α⌋₊ := ⟨(Nat.cast_pos.mp h.q).ne'⟩
  exact SqPr_complete_probability (h.sized e ha hα hcost hm)
    (Fintype.card_fin d) (Fintype.card_fin ⌊t^α⌋₊) (Fintype.card_fin N) h.base




theorem SqPr_eventually (hB : 0 < B) (ha : 0 < α) (hα : α ≤ 1/10)
    (hb : 0 < b) (hcost : 64*B*α ≤ b) (hm : 0 ≤ M) (K : ℝ) (a : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ (d N : ℕ), (B/2)*t ≤ (d:ℝ)*log t →
      (d:ℝ)*log t ≤ (4/3*B)*t → (N:ℝ) ≤ K*t^2 →
      SqPrSized (SqPrAt t α b M d N a) ∧ SqPrAtFailure t α b M d N a ≤ 3/d := by
  filter_upwards [SqPr_large_eventually ha hb M (4/3*B) a,
    SqPr_envelope_eventually hB K] with t hl he
  intro d N hd hd' hn
  have h : 48*(4/3*B)*α ≤ b := by linarith only [hcost]
  exact ⟨hl.sized (he _ _ hd hd' hn) ha hα h hm,hl.failure (he _ _ hd hd' hn) ha hα h hm⟩



theorem SqPr_tendsto {I : Type*} {l : Filter I} {T : I → ℝ} {d N : I → ℕ}
    (ht : Tendsto T l atTop)
    (hd : Tendsto (fun j => (d j:ℝ)*log (T j)/T j) l (𝓝 B))
    (hN : ∀ᶠ j in l, (N j:ℝ) ≤ K*(T j)^2)
    (hB : 0 < B) (ha : 0 < α) (hα : α ≤ 1/10)
    (hb : 0 < b) (hcost : 64*B*α ≤ b) (hm : 0 ≤ M) (a : ℕ) :
    Tendsto (fun j => SqPrAtFailure (T j) α b M (d j) (N j) a) l (𝓝 0) := by
  have he : ∀ᶠ j in l, SqPrAtFailure (T j) α b M (d j) (N j) a ≤
      3 / exp (4/5*log (T j)) := by
    filter_upwards [ht.eventually (SqPr_eventually hB ha hα hb hcost hm K a),
      ht.eventually (SqPr_envelope_eventually hB K),
      hd.eventually_const_lt (show B/2 < B by linarith),
      hd.eventually_lt_const (show B < 4/3*B by linarith),hN,ht.eventually_gt_atTop 0]
      with j h he hmin hmax hn hp
    have h1 := (lt_div_iff₀ hp).mp hmin
    have h2 := (div_lt_iff₀ hp).mp hmax
    exact (h (d j) (N j) h1.le h2.le hn).2.trans
      (div_le_div_of_nonneg_left (by norm_num) (exp_pos _) (he _ _ h1.le h2.le hn).min)
  have he' : Tendsto (fun j => exp (4/5*log (T j))) l atTop :=
    tendsto_exp_atTop.comp ((tendsto_log_atTop.comp ht).const_mul_atTop (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop he') (Eventually.of_forall fun _ => SqPrProb_nonneg _) he

end
end




section
open Real Filter

section

noncomputable def SqPrRate (t α : ℝ) : ℝ := t ^ (1-1/10-(α/1000)/10)

variable {α b C M t ε K m : ℝ} {a d N J V : ℕ}

lemma SqPrLarge.rate (h : SqPrLarge t α b M C a) (hα : α ≤ 1/10) :
    ((SqPrAt t α b M d N a).sample.r:ℝ) ≤ SqPrRate t α := by
  simp only [SqPrAt,SqPrSizes.sample,SqPrRate]
  refine (Nat.floor_le (exp_pos _).le).trans ?_
  rw [rpow_def_of_pos h.pos (1-1/10-(α/1000)/10),exp_le_exp]
  linarith only [h.log_high,mul_le_mul_of_nonneg_right hα h.log0.le,h.log0]

lemma SqPr_rate_cancel (ht : 0 < t) (α : ℝ) :
    t^(α/10000) * (t^(1/10:ℝ) * SqPrRate t α) = t := by
  unfold SqPrRate
  rw [← Real.rpow_add ht,← Real.rpow_add ht]
  rw [show α/10000 + (1/10 + (1-1/10-α/1000/10)) = 1 by ring,Real.rpow_one]

lemma SqPrLarge.slack (h : SqPrLarge t α b M C a) (e : SqPrEnvelope t C d N)
    (hα : α ≤ 1/10) (hm : 0 ≤ M) (he : 0 < ε) (he' : ε ≤ 1/4) (hsize : b*t ≤ m)
    (hlevels : (J:ℝ)+V ≤ K*t^(1/10:ℝ)) (hK : 16*K ≤ ε*b*t^(α/10000))
    (hC : 4*C ≤ ε*b*log t) :
    SqPrSlack (SqPrAt t α b M d N a) J V (SqPrRate t α) ε m := by
  have ht := h.pos
  have hrate : 0 < SqPrRate t α := rpow_pos_of_pos ht _
  refine ⟨hrate,he',h.rate hα,?_,?_,h.stability e hm hsize⟩
  · have h1 := mul_le_mul_of_nonneg_right hlevels hrate.le
    have h2 := mul_le_mul_of_nonneg_right hK
      (show 0 ≤ t^(1/10:ℝ)*SqPrRate t α by positivity)
    have h3 := congrArg (fun x => ε*b*x) (SqPr_rate_cancel ht α)
    linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left hsize he.le]
  · change 4*d ≤ ε*m
    apply le_of_mul_le_mul_right _ h.log0
    linarith only [e.max,mul_le_mul_of_nonneg_right hC ht.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize he.le) h.log0.le]



theorem SqPr_slack_eventually (ha : 0 < α) (hα : α ≤ 1/10) (hb : 0 < b)
    (hm : 0 ≤ M) (he : 0 < ε) (he' : ε ≤ 1/4) (C K : ℝ) (a : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ (d N J V : ℕ) (m : ℝ), SqPrEnvelope t C d N →
      (J:ℝ)+V ≤ K*t^(1/10:ℝ) → b*t ≤ m →
      SqPrSlack (SqPrAt t α b M d N a) J V (SqPrRate t α) ε m := by
  have hs : 0 < ε*b := by positivity
  filter_upwards [SqPr_large_eventually ha hb M C a,
    (tendsto_rpow_atTop (show 0 < α/10000 by positivity)).eventually_ge_atTop (16*K/(ε*b)),
    tendsto_log_atTop.eventually_ge_atTop (4*C/(ε*b))] with t h h1 h2
  intro d N J V m e hlevels hsize
  exact h.slack e hα hm he he' hsize hlevels
    (by rw [mul_comm (ε*b)]; exact (div_le_iff₀ hs).mp h1)
    (by rw [mul_comm (ε*b)]; exact (div_le_iff₀ hs).mp h2)

end
end
