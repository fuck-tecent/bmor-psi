import Conjectures.Erdos.P124.Part29
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPZLocal
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack)

lemma epz_near {s : Finset ℕ} (hw : P.L ≤ W) (hV : 1 ≤ V) (hh : h ≤ V*W)
    (hs : epvSeparated W s) (h₁ : ∀ a ∈ s, b ≤ a ∧ a+h ≤ u)
    (h₂ : b ≤ u) :
    ∑ a ∈ s, epzBill P.A P.G P.R W a (a+h) ≤
      min (3*(V:ℝ)) (P.C * epvIter h) * epnMass P.A b u := by
  let f (a x : ℕ) := if a+W ≤ x ∧ x < a+h then epzF P.A P.G P.R W a x else 0
  have he (a : ℕ) (ha : a ∈ s) :
      epzBill P.A P.G P.R W a (a+h) = ∑ x ∈ Ico b u, f a x := by
    have := h₁ a ha
    unfold f
    rw [← sum_filter]
    unfold epzBill
    congr 1
    ext x; simp; omega
  rw [sum_congr rfl he,sum_comm,← epz_total h₂,mul_sum]
  refine sum_le_sum fun x _ => ?_
  unfold f
  rw [← sum_filter]
  let t := s.filter (fun a => a+W ≤ x ∧ x < a+h)
  have ht := hs.subset (filter_subset (fun a => a+W ≤ x ∧ x < a+h) s)
  have hx (a : ℕ) (ha : a ∈ t) : a ≤ x ∧ x-a ≤ h := by have := (mem_filter.mp ha).2; omega
  rw [min_mul_of_nonneg _ _ (P.inc x)]
  apply le_min
  · have hc : t.card ≤ 3*V := by
      refine evSeparated_count (P.sch.pos.trans hw) ht ?_
      intro a ha b hb
      have := hx a ha
      have := hx b hb
      have : 0 < V*W := Nat.mul_pos hV (P.sch.pos.trans hw)
      rw [mul_assoc]
      omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (t.card:ℝ) ≤ 3*V)
      (P.inc x))
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun a _ => mul_le_of_le_one_left (P.inc x) (pow_le_one₀ P.rpos.le P.rlt.le)
  · rw [← one_mul (P.C * _)]
    exact epz_each P hw ht hx (by norm_num) (fun _ _ =>
      pow_le_one₀ (div_nonneg P.rpos.le P.upos.le) ((div_le_one P.upos).mpr P.sch.slack.le))

lemma epz_cap (hZ : Z ≤ P.R^j * h) (g : ℕ) :
    min Z (P.R^g*h) ≤ (P.R/P.U)^j*h * P.U^g := by
  rw [mul_right_comm _ (h:ℝ)]
  rcases le_total j g with hj|hj
  · refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [← div_le_iff₀ (pow_pos P.upos g),← div_pow]
    exact pow_le_pow_of_le_one (div_nonneg P.rpos.le P.upos.le)
      ((div_le_one P.upos).mpr P.sch.slack.le) hj
  refine (min_le_left _ _).trans (hZ.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  have hp := P.upos
  have hq := P.rpos
  rw [div_pow]
  exact (div_mul_cancel₀ _ (pow_pos hp j).ne').symm.le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le P.sch.lt_one.le hj) (by positivity))

lemma epz_local {s : Finset ℕ} (hw : P.L ≤ W) (hV : 1 ≤ V) (hh : h ≤ V*W)
    (hh' : 1 ≤ h) (hu : h ≤ u-b) (hs : epvSeparated W s)
    (h₁ : ∀ a ∈ s, b ≤ a ∧ a+h ≤ u) (hZ : Z ≤ P.R^j * h)
    (hs' : ∀ a ∈ s, Z ≤ P.R^(P.G W a h) * h + epzBill P.A P.G P.R W a (a+h)) :
    (s.card:ℝ) * Z ≤ 3*(P.R/P.U)^j*P.C*((u-b:ℕ):ℝ) +
      min (3*(V:ℝ)) (P.C * epvIter h) * epnMass P.A b u := by
  have h₀ : b ≤ u := by omega
  have hm : evShare h s (fun a => P.U^(P.G W a h)) P.C :=
    fun t ht hw' => P.sch.fixed _ _ hw t (hs.subset ht) hw'
  have hu' := hm.scale hh' hu s (Subset.refl _) (by
    intro a ha c hc; have := h₁ a ha; have := h₁ c hc; omega)
  rw [← nsmul_eq_mul,← sum_const]
  have hc (a : ℕ) (ha : a ∈ s) :
      Z ≤ (P.R/P.U)^j*h * P.U^(P.G W a h) + epzBill P.A P.G P.R W a (a+h) := by
    refine le_trans ?_ (add_le_add_left (epz_cap P hZ _) _)
    rw [← min_add_add_right]
    exact le_min (le_add_of_nonneg_right (P.bill _ _ _)) (hs' a ha)
  refine (sum_le_sum hc).trans ?_
  rw [sum_add_distrib,← mul_sum]
  refine add_le_add ?_ (epz_near P hw hV hh hs h₁ h₀)
  have hp := P.upos
  have hq := P.rpos
  refine (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ (P.R/P.U)^j*h)).trans_eq ?_
  have h' : (0:ℝ) < h := by positivity
  field_simp

end EPZLocal

section EPZGrid
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}

noncomputable def epzStarts (b W N : ℕ) := (range N).image (fun i => b+i*W)

lemma epz_start {N : ℕ} : a ∈ epzStarts b W N ↔ ∃ i < N, b+i*W = a := by
  simp [epzStarts]

lemma epz_grid {N : ℕ} (h : a ∈ epzStarts b W N) : b ≤ a ∧ a+W ≤ b+N*W := by
  obtain ⟨i,hi,rfl⟩ := epz_start.mp h
  have he := Nat.mul_le_mul_right W hi
  rw [Nat.succ_mul] at he
  omega

lemma epz_cells (A : ℕ → ℝ) (b : ℕ) (hw : 1 ≤ W) (N : ℕ) :
    ∑ a ∈ epzStarts b W N, epnMass A a (a+W) = epnMass A b (b+N*W) := by
  rw [epzStarts,sum_image]
  · simpa only [add_mul,one_mul,add_assoc] using epn_cells A b W N
  intro i _ j _ he
  exact Nat.eq_of_mul_eq_mul_right hw (Nat.add_left_cancel he)

lemma epz_spread (b W N : ℕ) : epvSeparated W (epzStarts b W N) := by
  intro a ha c hc hh
  obtain ⟨i,hi,rfl⟩ := epz_start.mp ha
  obtain ⟨j,hj,rfl⟩ := epz_start.mp hc
  have hi : i < j := lt_of_not_ge (fun h => by have := Nat.mul_le_mul_right W h; omega)
  have := Nat.mul_le_mul_right W hi
  rw [Nat.succ_mul] at this
  omega

lemma epz_card_interval {s : Finset ℕ} (hs : epvWindow h s) : s.card ≤ h+1 := by
  rcases s.eq_empty_or_nonempty with he|he
  · simp [he]
  let a := s.min' he
  have h : s ⊆ Ico a (a+h+1) := by
    intro x hx
    refine mem_Ico.mpr ⟨min'_le _ _ hx,?_⟩
    have := hs a (min'_mem _ _) x hx
    omega
  exact (card_le_card h).trans (by rw [Nat.card_Ico]; omega)

lemma epz_count_share {s : Finset ℕ} (hs : epvWindow h s) (hv : 1 ≤ V) (hv' : V ≤ h)
    (J : ℕ) (ht : ∀ t ⊆ s, epvWindow V t → t.card ≤ J) :
    s.card * V ≤ 3*h*J := by
  have he : evShare V s (fun _ => 1) J := fun t h hu => by simpa using
    (show (t.card:ℝ) ≤ J by exact_mod_cast ht t h hu)
  have hh := he.scale hv hv' s (Subset.refl _) hs
  rw [sum_const,nsmul_eq_mul,mul_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hh
  exact_mod_cast hh

lemma epz_sum_cap {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ a ∈ s, f a ≤ C) :
    ∑ a ∈ s, f a ≤ s.card*C := by
  simpa using (sum_le_sum h : ∑ a ∈ s, f a ≤ ∑ _ ∈ s, C)

lemma epz_sum_part {s : Finset ℕ} {f : ℕ → ℝ} (p : ℕ → Prop) [DecidablePred p] {X Y : ℝ}
    (h : ∑ a ∈ s.filter p, f a ≤ X) (h' : ∑ a ∈ s.filter (fun a => ¬p a), f a ≤ Y) :
    ∑ a ∈ s, f a ≤ X+Y := by
  rw [← sum_filter_add_sum_filter_not s p]
  exact add_le_add h h'

end EPZGrid

section EPZPin
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}

structure epzPin where
  D : ℕ
  E : ℕ
  Q : ℕ → ℕ → Prop
  hd : 1 ≤ D
  he : 1 ≤ E
  init : ∀ t p, Q t p → p ≤ E*(Nat.log 2 (t+2)+1)
  gap : ∀ t u p q, Q t p → Q u q → E < u-t →
    min p q ≤ E*(Nat.log 2 (u-t+2)+1)

def epzPin.Safe (Y : epzPin) (a n : ℕ) :=
  ∀ t ≥ a, ∀ p : ℕ, Y.Q t p → Y.D*p ≤ Y.D*n^3 + (t-(a+2^n))

def epzSmall (A : ℕ → ℝ) (Y : epzPin) (n : ℕ) (Z : ℝ) :=
  ∀ a : ℕ, Y.Safe a n → epnMass A a (a+2^n) ≤ Z*2^n

def epzInitial (A : ℕ → ℝ) :=
  ∀ Z : ℝ, 0 < Z → ∃ Y : epzPin, ∀ᶠ n in atTop, epzSmall A Y n Z

variable (Y : epzPin)

lemma epz_witness (ha : ¬Y.Safe a j) :
    ∃ t ≥ a, ∃ p : ℕ, Y.Q t p ∧ j^3 < p ∧ t < a+2^j+Y.D*p := by
  unfold epzPin.Safe at ha
  push Not at ha
  obtain ⟨t,ht,p,hp,h⟩ := ha
  exact ⟨t,ht,p,hp,lt_of_not_ge (fun hh => by
    have := Nat.mul_le_mul_left Y.D hh
    omega),by omega⟩

lemma epz_cluster (hx : x ≤ y) {p q : ℕ} (ht : Y.Q x p) (hu : Y.Q y q)
    (hp : j^3 < p) (hq : j^3 < q) (hl : y-x+2 ≤ 2^h)
    (hj : Y.E*(h+1) ≤ j^3) : y ≤ x+Y.E := by
  by_contra! h
  have he := Nat.log_mono_right (b:=2) hl
  rw [Nat.log_pow (by decide)] at he
  have := Nat.mul_le_mul_left Y.E (Nat.add_le_add_right he 1)
  have := Y.gap x y _ _ ht hu (by omega)
  omega

lemma epz_inside (hs : Y.Safe b n) (hb : b ≤ a) (hh : ¬Y.Safe a j) :
    b+2^n < a+2^j+Y.D*n^3 ∨
    ∃ t ≥ a, ∃ p : ℕ, Y.Q t p ∧ j^3 < p ∧ t < a+2^j+Y.D*n^3 := by
  unfold epzPin.Safe at hh
  push Not at hh
  obtain ⟨t,ht,p,hp,h⟩ := hh
  have hr := hs t (hb.trans ht) p hp
  rcases le_total (b+2^n) t with he|he
  · left; omega
  right
  refine ⟨t,ht,p,hp,lt_of_not_ge (fun hh => by have := Nat.mul_le_mul_left Y.D hh; omega),?_⟩
  omega

lemma epz_bad_cell {s : Finset ℕ} (hs : Y.Safe b n)
    (ht : ∀ a ∈ s, b ≤ a ∧ a ≤ b+2^n ∧ ¬Y.Safe a j)
    (hv : epvWindow V s)
    (hl : V + (2^j+Y.D*n^3) + 2 ≤ 2^h) (hj : Y.E*(h+1) ≤ j^3) :
    s.card ≤ 2*(2^j+Y.D*n^3+Y.E+1) := by
  let L := 2^j+Y.D*n^3
  let f (a : ℕ) := b+2^n < a+L
  let A := s.filter f
  let B := s.filter fun a => ¬f a
  have ha : epvWindow (L+Y.E) A := by
    intro a ha c hc
    have he := (mem_filter.mp ha).2
    have he' := (ht a (mem_filter.mp ha).1).2.1
    have hd := (ht c (mem_filter.mp hc).1).2.1
    unfold f at he
    omega
  have hw (a : ℕ) (ha : a ∈ B) :
      ∃ t ≥ a, ∃ p : ℕ, Y.Q t p ∧ j^3 < p ∧ t < a+L := by
    obtain ⟨ha,hf⟩ := mem_filter.mp ha
    obtain ⟨hb,_,hh⟩ := ht a ha
    unfold f L at *
    simpa only [add_assoc] using (epz_inside Y hs hb hh).resolve_left (by simpa only [add_assoc] using hf)
  have hb : epvWindow (L+Y.E) B := by
    intro a ha c hc
    have hh := hv a (mem_filter.mp ha).1 c (mem_filter.mp hc).1
    obtain ⟨t,ht,p,hp,hp',he⟩ := hw a ha
    obtain ⟨u,hu,q,hq,hq',hf⟩ := hw c hc
    rcases le_total u t with hu'|hu'
    · omega
    have hi := epz_cluster Y hu' hp hq hp' hq' (h:=h) (by unfold L at *; omega) hj
    omega
  have hc : A.card + B.card = s.card := card_filter_add_card_filter_not f
  have := epz_card_interval ha
  have := epz_card_interval hb
  unfold L at *
  omega

end EPZPin

section EPZSize
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}

def epzLg (n : ℕ) := Nat.log 2 n + 1
def epzScale (c n : ℕ) := epzLg n + c

lemma epz_lg_tend : Tendsto epzLg atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_succ _) epf_nat_log_tend

lemma epz_lg (n : ℕ) : 1 ≤ epzLg n := by unfold epzLg; omega

lemma epz_lg_hi (n : ℕ) : n+1 ≤ 2^epzLg n :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

lemma epz_lg_lo (hn : 1 ≤ n) : 2^epzLg n ≤ 2*n := by
  rw [epzLg,pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

lemma epz_scale_tend (c : ℕ) : Tendsto (epzScale c) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_right _ c) epz_lg_tend

lemma epz_scale_lt (c : ℕ) : ∀ᶠ n in atTop, epzScale c n < n := by
  filter_upwards [epf_dom_log_nat 1 2,eventually_ge_atTop (2*c+1)] with n h hn
  rw [pow_one] at h
  unfold epzScale epzLg
  omega

lemma epz_width (c : ℕ) (hn : 1 ≤ n) :
    2^c*(n+1) ≤ 2^epzScale c n ∧ 2^epzScale c n ≤ 2^(c+1)*n := by
  unfold epzScale
  rw [add_comm _ c,pow_add,pow_succ,mul_assoc]
  exact ⟨Nat.mul_le_mul_left _ (epz_lg_hi _),Nat.mul_le_mul_left _ (epz_lg_lo hn)⟩

lemma epz_width_sq (c : ℕ) : ∀ᶠ n in atTop, 2^epzScale c n ≤ (n+1)^2 := by
  filter_upwards [eventually_ge_atTop (2^(c+1))] with n hn
  exact (epz_width c ((Nat.two_pow_pos _).trans_le hn)).2.trans
    ((Nat.mul_le_mul_right _ hn).trans (by nlinarith))

lemma epz_lg_pow (K C : ℕ) : ∀ᶠ n in atTop, C * (n+1)^K ≤ 2^((epzLg n)^2) := by
  filter_upwards [eventually_ge_atTop C,epz_lg_tend.eventually (eventually_ge_atTop (1+K))]
    with n hn he
  refine (Nat.mul_le_mul ((hn.trans (Nat.le_succ n)).trans (epz_lg_hi n))
    (Nat.pow_le_pow_left (epz_lg_hi n) K)).trans ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

lemma epz_cube (E : ℕ) : ∀ᶠ j : ℕ in atTop, E*(j^2+1) ≤ j^3 := by
  filter_upwards [eventually_ge_atTop (2*E+1)] with j hj
  calc E*(j^2+1)
    _ ≤ E*(j^2+j^2) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (by nlinarith) _)
    _ = (2*E)*j^2 := by ring
    _ ≤ j*j^2 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

lemma epz_poly_lt (K C : ℕ) : ∀ᶠ n : ℕ in atTop, C*(n+1)^K * 2^(n/10) ≤ 2^n := by
  have ht : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    omega
  filter_upwards [ht.eventually (epf_dom_pow_nat K (C*2^K))] with n hn
  have he : n+1 ≤ 2*(n/2+1) := by omega
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left he K))).trans ?_
  rw [mul_pow,← mul_assoc C]
  exact (Nat.mul_le_mul_right _ hn).trans
    ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))

end EPZSize

section EPZFew
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}

lemma epz_share_z {s t u v w N : ℕ} (ht : 0 < t)
    (hs : s*t ≤ 3*N*u) (hf : 3*u*v*w ≤ t) : s*v*w ≤ N := by
  refine Nat.le_of_mul_le_mul_right ?_ ht
  calc
    _ = s*t*v*w := by ac_rfl
    _ ≤ 3*N*u*v*w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)
    _ = N*(3*u*v*w) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hf

lemma epz_few (Y : epzPin) (c : ℕ) :
    ∀ᶠ n in atTop, let j := epzScale c n
      ∀ b : ℕ, Y.Safe b n → ∀ s : Finset ℕ,
      (∀ a ∈ s, b ≤ a ∧ a ≤ b+2^n ∧ ¬Y.Safe a j) →
      s.card * (65*2^j) * (n+1)^32 ≤ 2^n := by
  let C := 2+Y.D+Y.E+2
  filter_upwards [epz_width_sq c,epz_lg_tend.eventually (epz_cube Y.E),
    epz_lg_pow 40 C,epf_dom_pow_nat 40 1,eventually_ge_atTop (3*(2*C)*65)] with n hw he hl h₀ hn
  let j := epzScale c n
  let t := epzLg n
  have hp : (n+1)^2 ≤ (n+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have he' : Y.E*(t^2+1) ≤ j^3 :=
    he.trans (Nat.pow_le_pow_left (Nat.le_add_right _ c) 3)
  have hc : 2^j + Y.D*n^3 + Y.E + 1 ≤ C * (n+1)^3 := by
    have hu := Nat.mul_le_mul_left Y.D (Nat.pow_le_pow_left (show n ≤ n+1 by omega) 3)
    have hv := Nat.le_mul_of_pos_right Y.E (by positivity : 0 < (n+1)^3)
    have ht : 1 ≤ (n+1)^3 := Nat.one_le_pow _ _ (by omega)
    unfold C
    change 2^j ≤ _ at hw
    linarith
  have ht : (n+1)^40+(2^j + Y.D*n^3)+2 ≤ 2^(t^2) := by
    refine le_trans ?_ hl
    have hv : (n+1)^3 ≤ (n+1)^40 := Nat.pow_le_pow_right (by omega) (by decide)
    have hu := Nat.mul_le_mul_left Y.D (Nat.pow_le_pow_left (show n ≤ n+1 by omega) 3)
    have hv' := Nat.mul_le_mul_left Y.D hv
    have ho : 1 ≤ (n+1)^40 := Nat.one_le_pow _ _ (by omega)
    unfold C
    rw [add_mul,add_mul,add_mul]
    change 2^j ≤ _ at hw
    omega
  intro _ b hb s hs
  have hh : epvWindow (2^n) s := by
    intro a ha y hy
    have := hs a ha; have := hs y hy
    omega
  rw [one_mul] at h₀
  have hd := epz_count_share hh (show 1 ≤ (n+1)^40 from Nat.one_le_pow _ _ (by omega)) h₀
    (2*(2^j+Y.D*n^3+Y.E+1)) (fun S hS hT =>
      epz_bad_cell Y hb (fun a ha => hs a (hS ha)) hT ht he')
  have hz : 3*(2*(2^j+Y.D*n^3+Y.E+1)) * (65*2^j) * (n+1)^32 ≤ (n+1)^40 := by
    calc
      _ ≤ 3*(2*(C*(n+1)^3)) * (65*(n+1)^2) * (n+1)^32 := by gcongr
      _ = (3*(2*C)*65)*(n+1)^37 := by generalize n+1 = m; ring
      _ ≤ (n+1)*(n+1)^37 := Nat.mul_le_mul_right _ (hn.trans (Nat.le_succ _))
      _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by decide)
  exact epz_share_z (Nat.pow_pos (by omega : 0 < n+1)) hd hz

end EPZFew

section EPZBound
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack)

noncomputable def epzErr (n : ℕ) := (2:ℝ)^n / (n+1)^32

lemma epz_scale_sum {s : Finset ℕ} (h : s.card * (65*W) * (n+1)^32 ≤ 2^n) :
    ∑ a ∈ s, epnMass P.A a (a+W) ≤ epzErr n := by
  refine (epz_sum_cap (C:=65*W) (fun a _ => ?_)).trans ?_
  · simpa only [Nat.add_sub_cancel_left] using epn_linear P.ha a (a+W)
  unfold epzErr
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast h

lemma epz_skip_end {s : Finset ℕ} (hs : ∀ a ∈ s, a ≤ u ∧ u < a+h)
    (h₁ : (h+1) * (65*W) * (n+1)^32 ≤ 2^n) :
    ∑ a ∈ s, epnMass P.A a (a+W) ≤ epzErr n := by
  refine epz_scale_sum P (le_trans ?_ h₁)
  have he : epvWindow h s := fun a ha b hb => by have := hs a ha; have := hs b hb; omega
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (epz_card_interval he))

lemma epz_skip_small {s : Finset ℕ} (hs : ∀ a ∈ s, a+W ≤ u ∧ a ≥ b)
    (hu : u = b+2^n) (hw : 1 ≤ W)
    (h : ∀ a ∈ s, epnMass P.A a (a+W) < 1 / (n+1:ℝ)^32) :
    ∑ a ∈ s, epnMass P.A a (a+W) ≤ epzErr n := by
  have hc : s.card ≤ 2^n := by
    refine (card_le_card (t:=Ico b u) ?_).trans (by rw [Nat.card_Ico,hu,Nat.add_sub_cancel_left])
    exact fun a ha => mem_Ico.mpr ⟨(hs a ha).2,by have := hs a ha; omega⟩
  refine (epz_sum_cap (fun a ha => (h a ha).le)).trans ?_
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

lemma epz_local_sum {s : Finset ℕ} (hw : P.L ≤ W) (hV : 1 ≤ V) (hh : h ≤ V*W)
    (hh' : 1 ≤ h) (hu : h ≤ u-b) (hs : epvSeparated W s)
    (h₁ : ∀ a ∈ s, b ≤ a ∧ a+h ≤ u)
    {z δ : ℝ} (hz : 0 < z) (hδ : 0 ≤ δ) (hZ : z*W ≤ P.R^j * h)
    (hs' : ∀ a ∈ s, z*W ≤ P.R^(P.G W a h) * h + epzBill P.A P.G P.R W a (a+h))
    (hf : ∀ a ∈ s, epnMass P.A a (a+W) ≤ δ*W) :
    ∑ a ∈ s, epnMass P.A a (a+W) ≤
      (3*(P.R/P.U)^j*P.C*((u-b:ℕ):ℝ) +
      min (3*(V:ℝ)) (P.C * epvIter h) * epnMass P.A b u) * (δ/z) := by
  refine (epz_sum_cap hf).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (epz_local P hw hV hh hh' hu hs h₁ hZ hs')
    (div_nonneg hδ hz.le))
  exact le_of_eq (by field_simp)

end EPZBound

section EPZStrike
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack)

def epzPunch (n W h : ℕ) (z : ℝ) :=
  ∃ K : ℕ, P.L ≤ W ∧ 8*W ≤ h ∧ K ≤ W ∧
    P.M * epfLL h ≤ K ∧ P.M * (z*W + Real.log (2*(n+1:ℝ)^32)) ≤ K ∧
    epnDense P.B n W K

lemma epz_strike (Y : epzPin) {g : ℕ} {z δ : ℝ} (hz : 0 < z) (hδ : 0 ≤ δ)
    (hj : j ≤ n) (hw : W = 2^j) (hV : 1 ≤ V) (hh : h ≤ V*W) (hh' : h ≤ 2^n)
    (hp : epzPunch P n W h z) (hg : z*W ≤ P.R^g*h)
    (he : (h+1) * (65*W) * (n+1)^32 ≤ 2^n) (hm : 2^(n/10)*(65*W)*(n+1)^32 ≤ 2^n)
    (hu : ∀ s : Finset ℕ, (∀ a ∈ s, b ≤ a ∧ a ≤ b+2^n ∧ ¬Y.Safe a j) →
      s.card * (65*W) * (n+1)^32 ≤ 2^n)
    (hsmall : epzSmall P.A Y j δ) :
    epnMass P.A b (b+2^n) ≤ 4*epzErr n +
      (3*(P.R/P.U)^g*P.C*2^n +
      min (3*(V:ℝ)) (P.C * epvIter h) * epnMass P.A b (b+2^n)) * (δ/z) := by
  obtain ⟨K,hW,hw',hk,hk',hk'',hd⟩ := hp
  have hw₀ := P.sch.pos.trans hW
  let s := epzStarts b W (2^(n-j))
  have hs : ∑ a ∈ s, epnMass P.A a (a+W) = epnMass P.A b (b+2^n) := by
    rw [epz_cells _ _ hw₀ _,hw,←pow_add,Nat.sub_add_cancel hj]
  have hw'₀ (a : ℕ) (ha : a ∈ s) : b ≤ a ∧ a+W ≤ b+2^n := by
    have := epz_grid ha
    rw [hw,←pow_add,Nat.sub_add_cancel hj] at this
    rwa [hw]
  conv_lhs => rw [← hs]
  rw [show (4:ℝ)*epzErr n = epzErr n+(epzErr n+(epzErr n+epzErr n)) by ring]
  simp only [add_assoc]
  refine epz_sum_part (fun a => ¬Y.Safe a j) ?_ ?_
  · refine epz_scale_sum P (hu _ ?_)
    intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    have := hw'₀ a ha
    exact ⟨this.1,by omega,h⟩
  refine epz_sum_part (fun a => b+2^n < a+h) ?_ ?_
  · refine epz_skip_end P (u:=b+2^n) ?_ he
    intro a ha
    have := hw'₀ a (mem_filter.mp (mem_filter.mp ha).1).1
    have := (mem_filter.mp ha).2
    omega
  refine epz_sum_part (epvMiss P.B · W K) ?_ ?_
  · refine epz_scale_sum P (le_trans ?_ hm)
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hd _ ?_ ?_ (fun _ ha => (mem_filter.mp ha).2)))
    · exact (epz_spread b W _).subset fun _ ha =>
        (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
    intro x hx y hy
    have := hw'₀ x (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    have := hw'₀ y (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).1
    omega
  refine epz_sum_part (fun a => epnMass P.A a (a+W) < 1 / (n+1:ℝ)^32) ?_ ?_
  · refine epz_skip_small P (b:=b) ?_ rfl hw₀ (fun _ ha => (mem_filter.mp ha).2)
    intro a ha
    exact (hw'₀ a (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1).1).symm
  have hc : b+2^n-b = 2^n := by omega
  have hx : ((b+2^n-b:ℕ):ℝ) = 2^n := by exact_mod_cast hc
  rw [← hx]
  refine epz_local_sum P hW hV hh (by omega) (by omega) ?_ ?_ hz hδ hg ?_ ?_
  · exact (epz_spread b W _).subset fun _ ha =>
      (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1).1
  · intro a ha
    obtain ⟨⟨⟨⟨hs,_⟩,he⟩,_⟩,_⟩ := (show (((a ∈ s ∧ ¬¬Y.Safe a j) ∧ ¬ b+2^n < a+h) ∧
       ¬epvMiss P.B a W K) ∧ ¬epnMass P.A a (a+W) < 1/(n+1:ℝ)^32 by
       simpa only [mem_filter] using ha)
    exact ⟨(hw'₀ a hs).1,le_of_not_gt he⟩
  · intro a ha
    obtain ⟨ha,h₁⟩ := mem_filter.mp ha
    exact P.lower a _ _ _ _ _ hW hw' hk (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
      hk' hk'' (mem_filter.mp ha).2 (Or.inr (le_of_not_gt h₁))
  intro a ha
  have hg := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1).2
  rw [hw]
  simpa using hsmall a (of_not_not hg)

end EPZStrike

section EPZPunch
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack)

lemma epz_log_bill (n : ℕ) :
    Real.log (2*(n+1:ℝ)^32) ≤ 33*(epzLg n:ℝ) := by
  have he : (n:ℝ)+1 ≤ 2^epzLg n := by exact_mod_cast epz_lg_hi n
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hh
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  have hv : (1:ℝ) ≤ epzLg n := by exact_mod_cast epz_lg n
  norm_num
  nlinarith only [hh,hv,Real.log_two_lt_d9]

lemma epz_punch (c : ℕ) (hc : P.E ≤ 2^c) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ ∀ᶠ n in atTop,
      let W := 2^epzScale c n
      ∀ h : ℕ, 8*W ≤ h → h ≤ 2^n → epzPunch P n W h z := by
  have hp := P.tim.pos
  have he : (1:ℝ) ≤ P.E := by exact_mod_cast hp
  have he' := zero_lt_one.trans_le he
  have hm := P.mpos
  let z := 1/((4*P.E)*(P.M*(2:ℝ)^(c+1)))
  have hz : 0 < z := by unfold z; positivity
  have h₀ : z ≤ 1 := by
    refine (div_le_one (by positivity)).mpr ?_
    exact one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_mul_of_one_le_of_one_le P.unit (one_le_pow₀ (by norm_num)))
  refine ⟨z,hz,h₀,?_⟩
  filter_upwards [P.tim.dense,epz_scale_lt c,epn_log_scale 1,epf_dom_log 1 (4*P.E*(33*P.M)),
    eventually_ge_atTop (P.L+2*P.E)] with n hd ht hl hs hn
  let W := 2^epzScale c n
  have hw := epz_width c (show 1 ≤ n by omega)
  have hl' : n ≤ W := (Nat.le_succ n).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos c)).trans hw.1)
  have hW : W ≤ 2^n := Nat.pow_le_pow_right (by decide) ht.le
  let K := n/P.E
  have hK : 2*P.E*K ≥ n := by
    have hu := Nat.mod_add_div n P.E
    rw [mul_assoc]
    have := Nat.mod_lt n hp
    unfold K
    omega
  have hh₀ : n ≤ 2*(P.E:ℝ)*K := by exact_mod_cast hK
  rw [pow_one] at hs
  have hh₁ : 4*P.E*(33*P.M)*(epzLg n:ℝ) ≤ n := by simpa only [epzLg,Nat.cast_add,Nat.cast_one] using hs
  have hh₂ : 2*(33*P.M)*(epzLg n:ℝ) ≤ K := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(P.E:ℝ))
    exact (le_of_eq (by ring)).trans (hh₁.trans hh₀)
  intro _ h hh hh'
  refine ⟨K,by omega,hh,(Nat.div_le_self _ _).trans hl',?_,?_,hd W K ?_ hW (Nat.mul_div_le _ _)⟩
  · have hl'' : (Nat.log 2 (n+2):ℝ)+2 ≤ 4*(epzLg n:ℝ) := by
      rw [one_mul] at hl
      exact_mod_cast hl
    have ht := epn_loglog hh'
    refine (mul_le_mul_of_nonneg_left (ht.trans hl'') hm.le).trans (le_trans ?_ hh₂)
    nlinarith [show (0:ℝ) ≤ epzLg n by positivity]
  · have he : 2*(P.M*(z*W)) ≤ K := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (show (W:ℝ) ≤ 2^(c+1)*n by exact_mod_cast hw.2) hz.le)
        hm.le) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      unfold z
      field_simp
      linarith
    have h₁ := mul_le_mul_of_nonneg_left (epz_log_bill n) hm.le
    linarith
  exact (Nat.mul_le_mul hc (Nat.le_succ n)).trans hw.1

end EPZPunch

section EPZTest
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack)

lemma epz_h_cap (c J : ℕ) : ∀ᶠ n in atTop, ∀ h ≤ 2^(J*epzLg n)*2^epzScale c n,
    h ≤ (n+1)^(2*J+2) := by
  filter_upwards [epz_width_sq c,eventually_ge_atTop 1] with n hh hn h he
  rw [pow_add,pow_mul]
  rw [mul_comm J,pow_mul] at he
  have ht := epz_lg_lo hn
  exact he.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by nlinarith : 2^epzLg n ≤ (n+1)^2) _) hh)

lemma epz_end_budget (d c : ℕ) : ∀ᶠ n in atTop,
    let W := 2^epzScale c n
    ∀ h ≤ (n+1)^d, h ≤ 2^n ∧
    (h+1) * (65*W) * (n+1)^32 ≤ 2^n ∧ 2^(n/10)*(65*W)*(n+1)^32 ≤ 2^n := by
  filter_upwards [epz_width_sq c,epf_dom_pow_nat d 1,epf_dom_pow_nat (d+2+32) (2*65),
    epz_poly_lt (2+32) 65] with n hw hn hd hp _ h hh
  rw [one_mul] at hn
  refine ⟨hh.trans hn,le_trans ?_ hd,le_trans ?_ hp⟩
  · have hh' : h+1 ≤ 2*(n+1)^d := by
      have := Nat.one_le_pow d (n+1) (by omega)
      omega
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hh' (Nat.mul_le_mul_left 65 hw))) ?_
    suffices ∀ x y z : ℕ, 2*x*(65*y)*z ≤ 2*65*(x*y*z) by
      rw [pow_add,pow_add]
      exact this _ _ _
    intros; exact le_of_eq (by ac_rfl)
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 65 hw))) ?_
  suffices ∀ x y z : ℕ, x*(65*y)*z ≤ 65*(y*z)*x by
    rw [pow_add]
    exact this _ _ _
  intros; exact le_of_eq (by ac_rfl)

def epzTrial (Y : epzPin) (c n : ℕ) (z : ℝ) (N : ℕ) :=
  ∀ g V : ℕ, 8 ≤ V → V ≤ 2^(N*epzLg n) → 1 ≤ P.R^g*V →
    ∀ δ : ℝ, 0 ≤ δ → epzSmall P.A Y (epzScale c n) δ →
    ∀ b : ℕ, Y.Safe b n →
      let X := epnMass P.A b (b+2^n)
      let H := V*2^epzScale c n
      X ≤ 4*epzErr n + (3*(P.R/P.U)^g*P.C*2^n + min (3*(V:ℝ)) (P.C * epvIter H) * X) * (δ/z) ∧
      H ≤ 2^n

lemma epz_trials (c : ℕ) (hc : P.E ≤ 2^c) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ ∀ (Y : epzPin) (N : ℕ), ∀ᶠ n in atTop, epzTrial P Y c n z N := by
  obtain ⟨z,hz,hz',hp⟩ := epz_punch P c hc
  refine ⟨z,hz,hz',fun Y N => ?_⟩
  filter_upwards [epz_h_cap c N,epz_end_budget (2*N+2) c,epz_few Y c,hp,epz_scale_lt c]
    with n hh h₁ hu hw ht g V hv hv' hg δ hδ hs b hb
  let W := 2^epzScale c n
  let H := V*W
  have he : 8*W ≤ H := Nat.mul_le_mul_right _ hv
  obtain ⟨h₂,h₃,h₄⟩ := h₁ H (hh H (Nat.mul_le_mul_right W hv'))
  refine ⟨epz_strike P Y hz hδ ht.le rfl (by omega) le_rfl h₂ (hw H he h₂) ?_ h₃ h₄ (hu b hb) hs,h₂⟩
  rw [Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hz'.trans hg) (by positivity)

end EPZTest

section EPZIter
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}

lemma epz_iter_le (n : ℕ) : 1 ≤ epvIter n ∧ epvIter n ≤ n+1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [epvIter]
    split
    · have h := Nat.log_lt_self 2 (show n ≠ 0 by omega)
      have := ih _ h
      omega
    omega

lemma epz_iter_step (h : 1 < n) :
    epvIter n = epvIter (Nat.log 2 n)+1 := by
  rw [epvIter]; simp [h]

lemma epz_iter_mono : Monotone epvIter := by
  intro m n h
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases hm : 1 < m
    · rw [epz_iter_step hm,epz_iter_step (hm.trans_le h)]
      exact Nat.add_le_add_right
        (ih _ (Nat.log_lt_self 2 (by omega)) (Nat.log_mono_right h)) 1
    rw [epvIter]; simp only [hm,↓reduceDIte]
    exact (epz_iter_le n).1

lemma epz_iter_tend : Tendsto epvIter atTop atTop := by
  apply tendsto_atTop.2
  intro b
  induction b with
  | zero => exact Eventually.of_forall (fun _ => by omega)
  | succ b ih =>
    filter_upwards [epf_nat_log_tend.eventually ih,eventually_gt_atTop 1] with n he hn
    rw [epz_iter_step hn]
    omega

lemma epz_iter_pow (hn : 1 ≤ n) : epvIter (2^n) = epvIter n+1 := by
  rw [epz_iter_step (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : n ≠ 0)),Nat.log_pow (by decide)]

lemma epz_iter_top (hn : 1 < n) : epvIter n ≤ epzLg n + 1 := by
  rw [epz_iter_step hn]
  exact Nat.add_le_add_right (epz_iter_le _).2 1

lemma epz_iter_scale (c : ℕ) (hn : 1 < n) :
    epvIter n ≤ epvIter (epzScale c n)+1 := by
  rw [epz_iter_step hn]
  exact Nat.add_le_add_right (epz_iter_mono (by unfold epzScale epzLg; omega)) 1

lemma epz_exp_iter (c : ℕ) (hn : 1 < n) :
    (2:ℝ)^epvIter n ≤ 2*2^epvIter (epzScale c n) := by
  rw [←pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (epz_iter_scale c hn)

lemma epz_err_le (hn : 1 < n) : epzErr n * 2^epvIter n ≤ 4*2^n := by
  have he : (2:ℕ)^epvIter n ≤ 4*n := by
    refine (Nat.pow_le_pow_right (by decide) (epz_iter_top hn)).trans ?_
    rw [pow_succ]
    have := epz_lg_lo (show 1 ≤ n by omega)
    omega
  have he' : (2:ℝ)^epvIter n ≤ 4*n := by exact_mod_cast he
  unfold epzErr
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hh : (n:ℝ) ≤ (n+1:ℝ)^32 := by
    have := Nat.cast_nonneg (α:=ℝ) n
    exact (show (n:ℝ) ≤ n+1 by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  rw [mul_comm 4 (2^n:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (he'.trans (mul_le_mul_of_nonneg_left hh (by norm_num)))
    (by positivity)

end EPZIter

section EPZCoarse
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack)

lemma epzPack.ratio_lo : 0 < P.R/P.U := div_pos P.rpos P.upos
lemma epzPack.ratio_hi : P.R/P.U < 1 := (div_lt_one P.upos).mpr P.sch.slack

lemma epz_coarse_algebra {X Y E H z c δ : ℝ} (hz : 0 < z)
    (hX : 0 ≤ X) (hE : 0 ≤ E) (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (hc : 8*c ≤ z) (hY : 2*Y*δ ≤ z)
    (h : X ≤ 4*E + (c*H + Y*X)*(δ/z)) :
    X ≤ 8*E + δ*H/4 := by
  rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ hz] at h
  apply le_of_mul_le_mul_left _ hz
  linarith only [h,mul_le_mul_of_nonneg_right hc (mul_nonneg hH hδ),
    mul_le_mul_of_nonneg_right hY hX]

lemma epz_coarse_step {z : ℝ} {c : ℕ} (hz : 0 < z) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ N : ℕ, ∀ Y : epzPin, ∀ᶠ n in atTop, epzTrial P Y c n z N →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → epzSmall P.A Y (epzScale c n) δ →
      ∀ b : ℕ, Y.Safe b n → epnMass P.A b (b+2^n) ≤ 8*epzErr n + δ*2^n/4 := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one P.ratio_lo.le P.ratio_hi).const_mul (24*P.C)
  rw [mul_zero] at ht
  obtain ⟨g,hg⟩ := (ht.eventually (gt_mem_nhds hz)).exists
  have hp := P.rpos
  obtain ⟨v,hv⟩ := exists_nat_gt (1/P.R^g)
  let V := v+8
  have hV : 8 ≤ V := by unfold V; omega
  have hv' : (0:ℝ) < V := by positivity
  have hh : 1 ≤ P.R^g*V := by
    rw [mul_comm,←div_le_iff₀ (by positivity)]
    exact hv.le.trans (by exact_mod_cast Nat.le_add_right v 8)
  refine ⟨z/(6*V),by positivity,1,fun Y => ?_⟩
  filter_upwards [eventually_ge_atTop V] with n hn he δ hδ hδ' hs b hb
  have hu : V ≤ 2^(1*epzLg n) := by
    rw [one_mul]; exact hn.trans ((Nat.le_succ n).trans (epz_lg_hi n))
  have hl := (he g V hV hu hh δ hδ hs b hb).1
  change 24*P.C*(P.R/P.U)^g < z at hg
  refine epz_coarse_algebra hz (epn_positive P.ha (Nat.le_add_right _ _)) (by unfold epzErr; positivity)
    (by positivity) hδ ?_ ?_ hl
  · linarith only [hg]
  rw [le_div_iff₀ (by positivity)] at hδ'
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 2)) hδ)
    (by linarith only [hδ'])

lemma epz_prior {Y : epzPin} {z : ℝ} (h : 65 ≤ z) : epzSmall P.A Y n z := by
  intro b _
  have hh := epn_linear P.ha b (b+2^n)
  rw [Nat.add_sub_cancel_left,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right h (by positivity))

lemma epz_improve {Y : epzPin} {Z Z' : ℝ} (hz : Z ≤ Z') (h : epzSmall P.A Y n Z) :
    epzSmall P.A Y n Z' :=
  fun a ha => (h a ha).trans (mul_le_mul_of_nonneg_right hz (by positivity))

end EPZCoarse

section EPZRun
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack)

lemma epz_iter_calc {δ : ℝ} (hn : 1 < n) (hC : 65 ≤ C)
    (hj : epvIter n ≤ epvIter j + 1)
    (hδ : δ ≤ C/(2:ℝ)^epvIter j) :
    8*epzErr n + δ*2^n/4 ≤ C/(2:ℝ)^epvIter n * 2^n := by
  have hc : 0 ≤ C := by linarith
  have he := epz_err_le hn
  have hd : δ*2^epvIter n ≤ 2*C := by
    refine le_trans (mul_le_mul_of_nonneg_right hδ (by positivity)) ?_
    have he : (2:ℝ)^epvIter n ≤ 2*2^epvIter j := by
      rw [←pow_succ']
      exact pow_le_pow_right₀ (by norm_num) hj
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C/2^epvIter j)).trans_eq (by field_simp)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have he' : (0:ℝ) ≤ 2^n := by positivity
  linarith only [he,mul_le_mul_of_nonneg_right hd he',mul_le_mul_of_nonneg_right hC he',he']

lemma epz_coarse (hi : epzInitial P.A) :
    ∃ (Y : epzPin) (C : ℝ), 65 ≤ C ∧ ∀ n : ℕ, epzSmall P.A Y n (C/2^epvIter n) := by
  let c := P.E
  obtain ⟨z,hz,hz',hp⟩ := epz_trials P c Nat.lt_two_pow_self.le
  obtain ⟨δ,hδ,N,hN⟩ := epz_coarse_step P (c:=c) hz
  obtain ⟨Y,hY⟩ := hi δ hδ
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1
    ((hp Y N).and ((hN Y).and (((epz_scale_tend c).eventually hY).and
      ((epz_scale_lt c).and (eventually_gt_atTop 1)))))
  let C := (65:ℝ) * 2^epvIter n₀
  have hC : 65 ≤ C := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  have hc : 0 < C := by linarith
  refine ⟨Y,C,hC,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_total n n₀ with hn|hn
    · apply epz_prior P
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (epz_iter_mono hn))
        (by norm_num)
    obtain ⟨ht,hh,hy,h₁,h₂⟩ := h₀ n hn
    let j := epzScale c n
    let D := min δ (C/2^epvIter j)
    have hD : 0 ≤ D := le_min hδ.le (by positivity)
    have h₃ : epzSmall P.A Y j D := by
      rcases le_total δ (C/2^epvIter j) with he|he
      · unfold D; rw [min_eq_left he]; exact hy
      unfold D; rw [min_eq_right he]; exact ih j h₁
    exact fun b hb => (hh ht D hD (min_le_left _ _) h₃ b hb).trans
      (epz_iter_calc h₂ hC (epz_iter_scale c h₂) (min_le_right _ _))

lemma epz_absorb (C z : ℝ) (hz : 0 < z) (c : ℕ) :
    ∀ᶠ n in atTop, 2*(P.C*(epvIter n+1:ℝ))*(C/(2:ℝ)^epvIter (epzScale c n)) ≤ z := by
  have ht := epz_iter_tend.eventually (epf_dom_pow 1 (4*P.C*C/z) (by norm_num : (1:ℝ)<2))
  filter_upwards [ht,eventually_gt_atTop 1] with n hh hn
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hz] at hh
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_right (epz_exp_iter c hn) hz.le]

end EPZRun

section EPZRefine
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack)

lemma epz_powers : ∃ T : ℕ, 1 ≤ T ∧ ∀ n : ℕ, ∃ g V : ℕ,
    8 ≤ V ∧ V ≤ 2^(T*epzLg n) ∧ 1 ≤ P.R^g * V ∧
      (P.R/P.U)^g ≤ 1/(n+1:ℝ)^32 := by
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (1/P.R) (by norm_num : (1:ℝ)<2)
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt ((2:ℝ)^32)
    ((one_lt_div P.rpos).mpr P.sch.slack)
  let t := a+3
  let k := b+1
  have ht : 1 ≤ P.R*(2:ℝ)^t := by
    rw [mul_comm,←div_le_iff₀ P.rpos]
    exact ha.le.trans (pow_le_pow_right₀ (by norm_num) (by unfold t; omega))
  have hp : (2:ℝ)^32 ≤ (P.U/P.R)^k := by
    exact hb.le.trans (pow_le_pow_right₀ ((one_lt_div P.rpos).mpr P.sch.slack).le (by unfold k; omega))
  have hk : 1 ≤ k := by unfold k; omega
  have ht' : 3 ≤ t := by unfold t; omega
  refine ⟨t*k,by nlinarith,fun n => ⟨k*epzLg n,2^((t*k)*epzLg n),?_,le_rfl,?_,?_⟩⟩
  · have := Nat.mul_le_mul (Nat.mul_le_mul ht' hk) (epz_lg n)
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) this
  · push_cast
    rw [mul_assoc t,pow_mul (2:ℝ) t,←mul_pow]
    exact one_le_pow₀ ht
  rw [←inv_div P.U P.R,←one_div,div_pow,one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  · rw [pow_mul]
    have he : (n:ℝ)+1 ≤ 2^epzLg n := by exact_mod_cast epz_lg_hi _
    refine (pow_le_pow_left₀ (by positivity) he 32).trans ?_
    rw [← pow_mul,mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hp _

lemma epz_finish {X H L d q r s : ℝ} (hh : 0 ≤ H) (hX : 0 ≤ X)
    (hl : 0 < L) (hd : 0 ≤ d) (hq : 0 < q) (hr : 0 < r)
    (hb : 2*s*d ≤ q) (he : d ≤ C) (hv : 8+6*r*C/q ≤ L^8)
    {t : ℝ} (ht : t ≤ 1/L^32)
    (h : X ≤ 4*(H/L^32) + (3*t*r*H + s*X)*(d/q)) :
    X ≤ 1/L^24 * H := by
  have hu : 6*t*r*H*d ≤ 6*(1/L^32)*r*H*C := by gcongr
  have hw : q*(8+6*r*C/q)*(H/L^32) ≤ q*L^8*(H/L^32) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hq.le) (by positivity)
  have he' : q*(8+6*r*C/q)*(H/L^32) = q*(8*(H/L^32))+6*(1/L^32)*r*H*C := by field_simp
  have hy : q*L^8*(H/L^32) = q*(1/L^24 * H) := by field_simp
  rw [he',hy] at hw
  rw [←mul_div_assoc _ d,←sub_le_iff_le_add',le_div_iff₀ hq] at h
  apply le_of_mul_le_mul_left _ hq
  linarith only [hu,hw,h,mul_le_mul_of_nonneg_right hb hX]

end EPZRefine

section EPZPower
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack)

theorem epz_local_power (hi : epzInitial P.A) :
    ∃ Y : epzPin, ∀ᶠ n in atTop, epzSmall P.A Y n (1/(n+1:ℝ)^24) := by
  obtain ⟨Y,C,hC,hc⟩ := epz_coarse P hi
  have hc' : 0 < C := by linarith
  let c := P.E
  obtain ⟨z,hz,_,hp⟩ := epz_trials P c Nat.lt_two_pow_self.le
  obtain ⟨T,_,ht⟩ := epz_powers P
  refine ⟨Y,?_⟩
  filter_upwards [hp Y T,epz_absorb P C z hz c,eventually_gt_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8+6*P.C*C/z))]
    with n he hh hn hv b hb
  obtain ⟨g,V,hV,hv',hg,ht⟩ := ht n
  let δ := C/(2:ℝ)^epvIter (epzScale c n)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ C := div_le_self hc'.le (one_le_pow₀ (by norm_num))
  obtain ⟨hu₁,hu₂⟩ := he g V hV hv' hg δ hδ (hc _) b hb
  refine epz_finish (by positivity) (epn_positive P.ha (Nat.le_add_right _ _)) (by positivity)
    hδ hz P.cpos ?_ hδ' ?_ ht hu₁
  · have hh' := epz_iter_mono hu₂
    rw [epz_iter_pow (by omega)] at hh'
    have h' : (epvIter (V * 2^epzScale c n):ℝ) ≤ epvIter n + 1 := by exact_mod_cast hh'
    refine le_trans ?_ hh
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left h' P.cpos.le)) (by norm_num)) hδ
  change _ ≤ (n:ℝ) at hv
  have := Nat.cast_nonneg (α:=ℝ) n
  exact (hv.trans (by linarith : (n:ℝ) ≤ n+1)).trans
    (le_self_pow₀ (by linarith) (by decide))

end EPZPower

section EPZLoad
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

noncomputable def epzCum (A : ℕ → ℝ) (n : ℕ) := epnMass A 0 (2^n)

def epzRecord (n : ℕ) :=
  ∀ j : ℕ, epzCum P.A (n+j) ≤ 2^j * epzCum P.A n

noncomputable def epzLoad (s : Finset ℕ) (W V x : ℕ) :=
  ∑ a ∈ s.filter (fun a => a+V ≤ x), epzF P.A P.G P.R W a x

noncomputable def epzPaid (s : Finset ℕ) (W V u : ℕ) :=
  ∑ x ∈ Ico 0 u, epzLoad P s W V x

lemma epz_load_nn (s : Finset ℕ) (W V x : ℕ) : 0 ≤ epzLoad P s W V x :=
  sum_nonneg fun _ _ => P.cost _ _ _

lemma epz_paid_eq (s : Finset ℕ) (W V u : ℕ) :
    epzPaid P s W V u = ∑ a ∈ s, ∑ x ∈ Ico (a+V) u, epzF P.A P.G P.R W a x := by
  unfold epzPaid epzLoad
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter]
  have he : (Ico 0 u).filter (a+V ≤ ·) = Ico (a+V) u := by ext; simp; omega
  rw [he]

lemma epz_paid_mono (s : Finset ℕ) (W V : ℕ) : Monotone (epzPaid P s W V) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) h)
    (fun _ _ _ => epz_load_nn P _ _ _ _)

lemma epz_paid_vary (hw : P.L ≤ W) (hV : 1 ≤ V) (hs : epvSeparated W s)
    (hg : ∀ a ∈ s, g ≤ P.G W a V) (u : ℕ) :
    epzPaid P s W V u ≤ (P.R/P.U)^g * (P.C * epvIter u) * epnMass P.A 0 u := by
  rw [← epz_total (Nat.zero_le u),mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mem_Ico] at hx
  refine epz_each P hw (hs.subset (filter_subset _ _)) ?_
    (pow_nonneg P.ratio_lo.le _) ?_
  · intro a ha
    have := (mem_filter.mp ha).2
    omega
  intro a ha
  obtain ⟨ha,hv⟩ := mem_filter.mp ha
  exact pow_le_pow_of_le_one P.ratio_lo.le P.ratio_hi.le
    ((hg a ha).trans (P.sch.mono W a (by omega)))

lemma epz_far_one (hw : P.L ≤ W) (hs : epvSeparated W s)
    (hb : ∀ a ∈ s, a ≤ H) (hw' : W ≤ H) (hx : 2^(j+1)*H ≤ x) (V : ℕ) :
    epzLoad P s W V x ≤ P.C * P.θ^j * P.C * epzStep P.A x := by
  have hc := P.cpos
  have ht := P.tpos
  have hh : epvWindow H s := fun a _ b hb' => (Nat.sub_le _ _).trans (hb b hb')
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset (fun a => a+V ≤ x) s)
    (fun a _ _ => P.cost W a x)).trans ?_
  simp only [epzF,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (P.inc x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.sch.fixed _ _ hw _ hs hh) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  refine le_trans (pow_le_pow_of_le_one P.rpos.le P.rlt.le (P.sch.mono W a ?_))
    (P.sch.remote W a H j hw hw' (hb a ha))
  have := hb a ha
  have he : H ≤ 2^j*H := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)
  rw [pow_succ',mul_assoc] at hx
  omega

end EPZLoad

section EPZRemote
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

lemma epz_far_step (hw : P.L ≤ W) (hs : epvSeparated W s)
    (hb : ∀ a ∈ s, a ≤ 2^n) (hw' : W ≤ 2^n) (hr : epzRecord P n) (V j : ℕ) :
    epzPaid P s W V (2^(n+(j+2))) ≤ epzPaid P s W V (2^(n+(j+1))) +
      (2*P.θ)^j * (4*P.C^2*epzCum P.A n) := by
  let u := 2^(n+(j+1))
  let v := 2^(n+(j+2))
  have hu : u ≤ v := Nat.pow_le_pow_right (by decide) (by omega)
  have hc := P.cpos
  have ht := P.tpos
  unfold epzPaid
  rw [← sum_Ico_consecutive _ (Nat.zero_le u) hu]
  apply add_le_add_right
  have hx (x : ℕ) (hx : x ∈ Ico u v) : 2^(j+1)*2^n ≤ x := by
    rw [←pow_add,add_comm]
    exact (mem_Ico.mp hx).1
  refine (sum_le_sum (fun x hy => epz_far_one P hw hs hb hw' (hx x hy) V)).trans ?_
  rw [← mul_sum,epz_total hu]
  have he : epnMass P.A u v ≤ 2^(j+2)*epzCum P.A n :=
    (epn_enlarge P.ha (Nat.zero_le u) (le_refl v)).trans (hr (j+2))
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ P.C * P.θ^j*P.C)).trans_eq ?_
  rw [pow_add,mul_pow]
  ring

lemma epz_far_only (hw : P.L ≤ W) (hs : epvSeparated W s)
    (hb : ∀ a ∈ s, a ≤ 2^n) (hw' : W ≤ 2^n) (hr : epzRecord P n) (V q x : ℕ) :
    epzPaid P s W V x ≤ epzPaid P s W V (2^(n+(q+1))) +
      (2*P.θ)^q * (1/(1-2*P.θ)) * (4*P.C^2*epzCum P.A n) := by
  let F (i : ℕ) := epzPaid P s W V (2^(n+(q+i+1)))
  let Z := 4*P.C^2*epzCum P.A n
  have hh (i : ℕ) :
      F i ≤ F 0 + (2*P.θ)^q * (∑ j ∈ range i, (2*P.θ)^j) * Z := by
    induction i with
    | zero => simp
    | succ i ih =>
      have he : F (i+1) ≤ F i + (2*P.θ)^(q+i)*Z := by
        unfold F
        rw [←add_assoc q i]
        exact epz_far_step P hw hs hb hw' hr V (q+i)
      refine he.trans ((add_le_add_left ih _).trans_eq ?_)
      rw [sum_range_succ,pow_add _ q i]
      ring
  have hv : x ≤ 2^(n+(q+x+1)) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ht := P.tpos
  have hz : 0 ≤ epzCum P.A n := epn_positive P.ha (Nat.zero_le _)
  refine ((epz_paid_mono P _ _ _ hv).trans (hh x)).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by unfold Z; positivity))
  exact mul_le_mul_of_nonneg_left (epz_geom (by positivity) (by linarith [P.sch.decay.2]) _) (by positivity)

lemma epz_all_paid (hw : P.L ≤ W) (hs : epvSeparated W s) (hV : 1 ≤ V)
    (hb : ∀ a ∈ s, a ≤ 2^n) (hw' : W ≤ 2^n) (hr : epzRecord P n)
    (hg : ∀ a ∈ s, g ≤ P.G W a V) (q x : ℕ) :
    epzPaid P s W V x ≤
      ((P.R/P.U)^g * (P.C * epvIter (2^(n+(q+1)))) * 2^(q+1) +
        (2*P.θ)^q * (1/(1-2*P.θ)) * (4*P.C^2)) * epzCum P.A n := by
  refine (epz_far_only P hw hs hb hw' hr V q x).trans ?_
  rw [add_mul, mul_assoc ((2*P.θ)^q * _) (4*P.C^2),mul_assoc ((P.R/P.U)^g * _) (2^_)]
  refine add_le_add ((epz_paid_vary P hw hV hs hg _).trans ?_) le_rfl
  have h₀ := P.cpos
  have h₁ := P.ratio_lo
  exact mul_le_mul_of_nonneg_left (hr (q+1)) (by positivity)

end EPZRemote

section EPZRate
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

lemma epz_shrink (hR : 0 < R) (hR' : R < 1) :
    ∃ F : ℕ, 1 ≤ F ∧ 2*R^F < 1 := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hR.le hR').const_mul 2
  rw [mul_zero] at ht
  exact ((eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds zero_lt_one))).exists

lemma epz_vanish (hR : 0 < R) (hR' : R < 1) (hF : 1 ≤ F) (C : ℝ) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^K * R^(n/F) ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => n/F) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b*F)] with n hn
    exact (Nat.le_div_iff_mul_le hF).mpr hn
  filter_upwards [ht.eventually (epf_dom_pow K (|C| * (F:ℝ)^K) (one_lt_inv₀ hR |>.mpr hR'))] with n he
  rw [inv_pow,← one_div,le_div_iff₀ (by positivity)] at he
  have hh : (n:ℝ) ≤ F*((n/F:ℕ)+1:ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ n hF).le
  refine le_trans ?_ he
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) hh _) (by positivity) (abs_nonneg _)

lemma epz_terminal : ∃ L : ℕ, 4 ≤ L ∧ ∀ᶠ n in atTop, ∀ W a : ℕ, P.L ≤ W →
    W ≤ 2^n → a ≤ 2^n → P.R^(P.G W a (2^(L*n))) * (2:ℝ)^(L*n) ≤ 1 := by
  have ht := P.tpos
  have hθ : 2*P.θ < 1 := by linarith [P.sch.decay.2]
  obtain ⟨F,hF,h⟩ := epz_shrink (by positivity) hθ
  let L := F+3
  have he : 2*(2*P.θ)^L < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity : 0 ≤ 2*P.θ) hθ.le (show F ≤ L by unfold L; omega))
    (by norm_num)) h
  have hy := epz_vanish (by positivity : 0 < 2*(2*P.θ)^L) he (by decide : 1 ≤ 1) P.C 0
  refine ⟨L+1,by omega,?_⟩
  filter_upwards [hy] with n hn W a hw hw' ha
  rw [Nat.div_one,pow_zero,mul_one] at hn
  have hh := P.sch.remote W a (2^n) (L*n) hw hw' ha
  rw [←pow_add] at hh
  have hc := P.cpos
  rw [add_mul,one_mul]
  have hu := mul_le_of_le_one_right (by positivity : 0 ≤ P.C * P.θ^(L*n))
    (pow_le_one₀ (n:=P.G W a (2^n)) P.upos.le P.sch.lt_one.le)
  refine (mul_le_mul_of_nonneg_right (hh.trans hu) (by positivity : (0:ℝ) ≤ 2^(L*n+n))).trans
    (le_trans ?_ hn)
  rw [mul_pow (2:ℝ) ((2*P.θ)^L) n,←pow_mul,mul_pow,pow_add]
  exact le_of_eq (by ring)

end EPZRate

section EPZActive
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

def epzOn (A : ℕ → ℝ) (W : ℕ) (D : ℝ) (a : ℕ) :=
  1/D ≤ epnMass A a (a+W)

def epzCounts (A : ℕ → ℝ) (W H : ℕ) (D T : ℝ) :=
  ∀ V, W ≤ V → V ≤ H → ∀ s : Finset ℕ, epvSeparated V s →
    (∀ a ∈ s, a ≤ H ∧ epzOn A V D a) → (s.card:ℝ) ≤ T

structure epzField (n W K u : ℕ) (D z B : ℝ) : Prop where
  pos : 0 < z
  width : 1 ≤ W
  cost : 0 ≤ B ∧ B*z ≤ epzCum P.A n
  sparse : ∀ V : ℕ, W ≤ V → V ≤ 2^n → ∀ s : Finset ℕ, epvSeparated V s →
    (∀ a ∈ s, a ≤ 2^n ∧ epvMiss P.B a V K) → (s.card:ℝ) ≤ B
  cap : ∀ V : ℕ, W ≤ V → V ≤ 2^n → ∀ s : Finset ℕ, epvSeparated V s →
    (∀ a ∈ s, a ≤ 2^n) → epzPaid P s V V u ≤ (epzLg n:ℝ)^2 * epzCum P.A n
  lower : ∀ V a : ℕ, W ≤ V → V ≤ 2^n → a ≤ 2^n →
    epzOn P.A V D a → ¬epvMiss P.B a V K → z ≤ epzBill P.A P.G P.R V a u

lemma epz_cum_pos (ha : epfMeans A) (n : ℕ) : 0 ≤ epzCum A n :=
  epn_positive ha (Nat.zero_le _)

lemma epz_act_sum {B : ℝ} (hf : epzField P n W K u D z B) (hV : W ≤ V)
    (hu : V ≤ 2^n) (hs : epvSeparated V s)
    (hon : ∀ a ∈ s, a ≤ 2^n ∧ epzOn P.A V D a) :
    (s.card:ℝ)*z ≤ B*z+epzPaid P s V V u := by
  let f (a : ℕ) := if epvMiss P.B a V K then z else 0
  have he (a : ℕ) (ha : a ∈ s) :
      z ≤ f a + epzBill P.A P.G P.R V a u := by
    obtain ⟨hb,h₁⟩ := hon a ha
    unfold f
    split
    · exact le_add_of_nonneg_right (P.bill _ _ _)
    next h => rw [zero_add]; exact hf.lower V a hV hu hb h₁ h
  have hh := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at hh
  refine hh.trans (add_le_add ?_ ?_)
  · unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (hf.sparse V hV hu _ (hs.subset (filter_subset _ _))
        (fun a ha => ⟨(hon a (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩)) hf.pos.le
  rw [epz_paid_eq]
  exact le_rfl

lemma epz_counts {B : ℝ} (hf : epzField P n W K u D z B) :
    epzCounts P.A W (2^n) D (2*(epzLg n:ℝ)^2 * epzCum P.A n/z) := by
  intro V hV hV' s hs ho
  have hh := epz_act_sum P hf hV hV' hs ho
  have hv := hf.cap V hV hV' _ hs (fun a ha => (ho a ha).1)
  have he : (1:ℝ) ≤ epzLg n := by exact_mod_cast epz_lg n
  have hl := le_mul_of_one_le_left (epz_cum_pos P.ha n) (one_le_pow₀ (n:=2) he)
  rw [le_div_iff₀ hf.pos]
  linarith only [hf.cost.2,hh,hv,hl]

end EPZActive

section EPZBudget
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

lemma epz_iter_grid (hn : 1 < n) (hq : q ≤ n) :
    epvIter (2^(n+(q+1))) ≤ 6*epzLg n := by
  rw [epz_iter_pow (by omega)]
  have he := epz_lg_hi n
  have hh : n+(q+1) ≤ 2^(epzLg n+1) := by
    rw [pow_succ]; omega
  have hw := epz_iter_mono hh
  rw [epz_iter_pow (by omega)] at hw
  have := (epz_iter_le (epzLg n+1)).2
  have := epz_lg n
  omega

lemma epz_grid_bill : ∀ᶠ n in atTop, epzRecord P n →
    ∀ W : ℕ, P.L ≤ W → W ≤ 2^n → ∀ s : Finset ℕ, epvSeparated W s →
    (∀ a ∈ s, a ≤ 2^n) → ∀ x : ℕ,
    epzPaid P s W W x ≤ (epzLg n:ℝ)^2 * epzCum P.A n := by
  let Z := 1/(1-2*P.θ)*(4*P.C^2)
  have hc := P.cpos
  have hz : 0 ≤ Z := by
    have hh : 0 < 1-2*P.θ := by linarith [P.sch.decay.2]
    unfold Z; positivity
  filter_upwards [eventually_gt_atTop 1,
    epz_lg_tend.eventually (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (12*P.C+Z)))] with n hn ht hr W hw hw' s hs hb x
  refine (epz_all_paid P hw hs (P.sch.pos.trans hw) hb hw' hr (g:=0)
    (fun _ _ => Nat.zero_le _) 0 x).trans (mul_le_mul_of_nonneg_right ?_
    (epn_positive P.ha (Nat.zero_le _)))
  change _ ≤ (epzLg n:ℝ) at ht
  have hh : (epvIter (2^(n+(0+1))):ℝ) ≤ 6*epzLg n := by
    exact_mod_cast epz_iter_grid hn (Nat.zero_le n)
  have h₀ : (1:ℝ) ≤ epzLg n := by exact_mod_cast epz_lg _
  simp only [pow_zero,one_mul]
  rw [show (2:ℝ)^(0+1 : ℕ) = 2 by norm_num]
  change _ + Z ≤ _
  linarith only [mul_le_mul_of_nonneg_left hh hc.le,
    mul_le_mul_of_nonneg_right h₀ hz,mul_le_mul_of_nonneg_right ht (zero_le_one.trans h₀)]

lemma epz_far_coeff (_hF : 1 ≤ F) (hF' : 2*(P.R/P.U)^F < 1)
    (hJ : 1 ≤ J) :
    ∀ᶠ n in atTop, let t := epzLg n; let q := t/J
    (P.R/P.U)^(F*q) * (P.C * epvIter (2^(n+(q+1)))) * 2^(q+1) +
        (2*P.θ)^q * (1/(1-2*P.θ)) * (4*P.C^2) ≤ 1/(t:ℝ)^20 := by
  let Z := 1/(1-2*P.θ)*(4*P.C^2)
  have hc := P.cpos
  have ht := P.tpos
  have h₁ := P.ratio_lo
  filter_upwards [eventually_gt_atTop 1,epz_lg_tend.eventually
    (epz_vanish (by positivity) hF' hJ (24*P.C) 21),epz_lg_tend.eventually
    (epz_vanish (by positivity) (show 2*P.θ < 1 by linarith [P.sch.decay.2]) hJ (2*Z) 20),
    epz_scale_lt 0] with n hn he he' h₀
  let t := epzLg n
  let q := t/J
  have ht₀ := epz_lg n
  have hq : q ≤ n := (Nat.div_le_self _ _).trans (by unfold epzScale at h₀; unfold t; omega)
  have hu : (epvIter (2^(n+(q+1))):ℝ) ≤ 6*t := by exact_mod_cast epz_iter_grid hn hq
  have hp : (0:ℝ) < t := by unfold t; positivity
  have hs : (P.R/P.U)^(F*q) * (P.C * epvIter (2^(n+(q+1)))) * 2^(q+1) ≤
      (P.R/P.U)^(F*q) * (P.C * (6*t)) * 2^(q+1) := by gcongr
  change _ + _ ≤ 1/(t:ℝ)^20
  refine (add_le_add_left hs _).trans ?_
  rw [le_div_iff₀ (by positivity)]
  change 24*P.C * (t:ℝ)^21 * (2*(P.R/P.U)^F)^q ≤ 1 at he
  change 2*Z * (t:ℝ)^20 * (2*P.θ)^q ≤ 1 at he'
  rw [mul_pow,←pow_mul] at he
  rw [pow_succ (2:ℝ) q, mul_assoc ((2*P.θ)^_)]
  change (_+(2*P.θ)^q*Z) * (t:ℝ)^20 ≤ 1
  linarith only [he,he']

end EPZBudget

section EPZClip
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable {H T : ℕ} {Y : ℝ} {s : Finset ℕ}

noncomputable def epzClip (A : ℕ → ℝ) (W : ℕ) (D : ℝ) (a : ℕ) :=
  min (1/D) (epnMass A a (a+W))

lemma epz_pair_sum (N : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (2*N), f i = ∑ i ∈ range N, (f (2*i)+f (2*i+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [mul_add,mul_one,show 2*N+2=2*N+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

lemma epz_pair_clip (a W : ℕ) (D : ℝ) (A : ℕ → ℝ) :
    epzClip A W D a + epzClip A W D (a+W) ≤ epzClip A (2*W) D a +
      if epzOn A (2*W) D a then 1/D else 0 := by
  have he := epn_split A a (a+W) (a+2*W)
  rw [show a+2*W=a+W+W by omega] at he
  unfold epzClip
  split
  next h =>
    rw [min_eq_left (show 1/D ≤ epnMass A a (a+2*W) from h)]
    exact add_le_add (min_le_left _ _) (min_le_left _ _)
  next h =>
    unfold epzOn at h
    rw [min_eq_right (not_le.mp h).le,add_zero,show a+2*W=a+W+W by omega,he]
    exact add_le_add (min_le_right _ _) (min_le_right _ _)

lemma epz_clip_next (hc : epzCounts A W H D Y) (hd : 1 ≤ D)
    (hw : 1 ≤ W) (hv : W ≤ V) (hu : 1 ≤ T) (hh : T*(2*V) = H) :
    ∑ a ∈ epzStarts 0 V (2*T), epzClip A V D a ≤
      ∑ a ∈ epzStarts 0 (2*V) T, epzClip A (2*V) D a + Y*(1/D) := by
  let s := epzStarts 0 (2*V) T
  have hv' : 2*V ≤ H := hh ▸ Nat.le_mul_of_pos_left _ hu
  have he : ∑ a ∈ epzStarts 0 V (2*T), epzClip A V D a =
      ∑ a ∈ s, (epzClip A V D a + epzClip A V D (a+V)) := by
    unfold s epzStarts
    rw [sum_image,epz_pair_sum,sum_image]
    · apply sum_congr rfl
      intro i _
      simp only [zero_add,add_mul,one_mul,mul_comm 2 i,mul_assoc]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel h)
    intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel h)
  rw [he]
  refine (sum_le_sum (fun a _ => epz_pair_clip a V D A)).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine hc _ (by omega) hv' _ ((epz_spread 0 (2*V) T).subset (filter_subset _ _)) ?_
  intro a ha
  obtain ⟨ha,hp⟩ := mem_filter.mp ha
  exact ⟨by have := epz_grid ha; omega,hp⟩

lemma epz_clip (hc : epzCounts A W H D Y) (hd : 1 ≤ D) (hw : 1 ≤ W)
    (hv : W ≤ V) (hh : 2^m*V = H) :
    ∑ a ∈ epzStarts 0 V (2^m), epzClip A V D a ≤ (1+m*Y)*(1/D) := by
  induction m generalizing V with
  | zero =>
    simp [epzStarts,epzClip,min_le_left]
  | succ m ih =>
    rw [pow_succ'] at hh ⊢
    have hh' : 2^m*(2*V) = H := by rw [←mul_assoc,mul_comm (2^m:ℕ) 2]; exact hh
    refine (epz_clip_next hc hd hw hv (Nat.two_pow_pos m) hh').trans ?_
    have he := ih (V:=2*V) (by omega) hh'
    push_cast
    linarith only [he]

end EPZClip

section EPZClean
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

def epzHazard (Y : epzPin) (j : ℕ) (D : ℝ) (a : ℕ) :=
  ¬Y.Safe a j ∧ epzOn P.A (2^j) D a

lemma epz_safe_sum {Y : epzPin} (hc : epzCounts P.A (2^j) (2^n) D M)
    (hd : 1 ≤ D) (hw : j ≤ n) (ht : t ≤ j+1) (ht' : 1 ≤ t)
    (hm : 0 ≤ M) (hs : epzSmall P.A Y j (1/(j+1:ℝ)^24))
    (h : s ⊆ epzStarts 0 (2^j) (2^(n-j))) (h' : ∀ a ∈ s, ¬epzHazard P Y j D a) :
    ∑ a ∈ s, epnMass P.A a (a+2^j) ≤ M*((2:ℝ)^j/(t:ℝ)^24) + (1+n*M)*(1/D) := by
  have hh : 2^(n-j)*(2:ℕ)^j = 2^n := by rw [←pow_add,Nat.sub_add_cancel hw]
  have hw' : 2^j ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) hw
  refine epz_sum_part (epzOn P.A (2^j) D) ?_ ?_
  · have hh' : ((s.filter (epzOn P.A (2^j) D)).card:ℝ) ≤ M := by
      refine hc _ le_rfl hw' _ ((epz_spread 0 (2^j) _).subset ((filter_subset _ _).trans h)) ?_
      intro a ha
      obtain ⟨ha,hp⟩ := mem_filter.mp ha
      have := epz_grid (h ha)
      rw [hh] at this
      exact ⟨by have := Nat.two_pow_pos j; omega,hp⟩
    refine le_trans (epz_sum_cap ?_) (mul_le_mul_of_nonneg_right hh' (by positivity))
    intro a ha
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    have hu : Y.Safe a j := by by_contra hu; exact h' a ha ⟨hu,hp⟩
    have h₀ : (t:ℝ) ≤ j+1 := by exact_mod_cast ht
    refine (hs a hu).trans ?_
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) h₀ _)
  have he := epz_clip hc hd (Nat.two_pow_pos _) le_rfl hh
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.sub_le n j : ((n-j:ℕ):ℝ) ≤ n) hm) _) (by positivity)))
  let f (a : ℕ) := ¬ epzOn P.A (2^j) D a
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    ((filter_subset f s).trans h) (fun a _ _ => le_min (by positivity)
      (epn_positive P.ha (Nat.le_add_right _ _))))
  apply sum_le_sum
  intro a ha
  have ht := (mem_filter.mp ha).2
  exact le_min (lt_of_not_ge ht).le le_rfl

lemma epz_light {N T W z m : ℝ} (ht : 8 ≤ T) (hn : 10*T^16 ≤ N)
    (hm : 1 ≤ m) (hz : 1 ≤ z) (hw : W ≤ T^10*z) :
    (2*T^2*m/z)*(W/T^24) + (1+N*(2*T^2*m/z))*(1/(N+1)^3) ≤ m/T^11 := by
  have ht' : 1 ≤ T := by linarith
  have ht₀ := zero_lt_one.trans_le ht'
  have hm₀ := zero_lt_one.trans_le hm
  have hz' := zero_lt_one.trans_le hz
  have hn' : 1 ≤ N := by linarith only [hn,one_le_pow₀ (n:=16) ht']
  have hn₀ := zero_lt_one.trans_le hn'
  have h₁ : (2*T^2*m/z)*(W/T^24) ≤ 2*m/T^12 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ T^24)) (by positivity : 0 ≤ 2*T^2*m/z)) ?_
    exact le_of_eq (by field_simp)
  have h₂ : (1+N*(2*T^2*m/z))*(1/(N+1)^3) ≤ m/T^12 := by
    have h₂' : 1+N*(2*T^2*m/z) ≤ 3*N*T^2*m := by
      have hu := div_le_self (by positivity : 0 ≤ 2*T^2*m) hz
      have hv : 1 ≤ N*T^2*m :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn' (one_le_pow₀ ht')) hm
      linarith only [hv,mul_le_mul_of_nonneg_left hu hn₀.le]
    refine le_trans (mul_le_mul_of_nonneg_right h₂' (by positivity : 0 ≤ 1/(N+1)^3)) ?_
    rw [one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    have hi : 3*T^14 ≤ N := by
      have he := pow_le_pow_right₀ ht' (by decide : 14 ≤ 16)
      linarith only [he,hn,one_le_pow₀ (n:=14) ht']
    have hv : N^2 ≤ (N+1)^3 := (pow_le_pow_left₀ hn₀.le (le_add_of_nonneg_right (by norm_num)) 2).trans
      (pow_le_pow_right₀ (by linarith) (by decide))
    linarith only [mul_le_mul_of_nonneg_right hi (mul_nonneg hn₀.le hm₀.le),
      mul_le_mul_of_nonneg_left hv hm₀.le]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ m*T^11),
    show (0:ℝ) ≤ m*T^11 by positivity]

end EPZClean

section EPZZones
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

def epzZones (W V : ℕ) (s : Finset ℕ) :=
  ∀ a ∈ s, ∀ b ∈ s, a < b → b < a+4*W ∨ a+V < b

noncomputable def epzZone (W F a : ℕ) := epzStarts (a+8*W) W (F-8)

lemma epz_zone_mem (ht : 8 ≤ F) (hx : x ∈ epzZone W F a) :
    a+8*W ≤ x ∧ x+W ≤ a+F*W := by
  obtain ⟨hl,hh⟩ := epz_grid hx
  rw [add_assoc,← Nat.add_mul,Nat.add_sub_cancel' ht] at hh
  exact ⟨hl,hh⟩

lemma epz_zone_sub (hw : 1 ≤ W) (ht : 8 ≤ F) (ha : a ∈ epzStarts 0 W m)
    (hu : a+F*W ≤ m*W) : epzZone W F a ⊆ epzStarts 0 W m := by
  intro x hx
  obtain ⟨i,hi,hi'⟩ := epz_start.mp ha
  obtain ⟨j,hj,hj'⟩ := epz_start.mp hx
  refine epz_start.mpr ⟨i+8+j,?_,?_⟩
  · have hh := (Nat.mul_le_mul_right_iff hw).mp
      (show (i+F)*W ≤ m*W by rw [add_mul]; omega)
    omega
  rw [add_mul,add_mul]
  omega

lemma epz_zone_sum {S : Finset ℕ} (ht : 8 ≤ F) (hw : 1 ≤ W)
    (hs : epvSeparated (8*W) S) (hS : S ⊆ s)
    (hz : epzZones W (F*W) s) :
    let U := S.biUnion (epzZone W F)
    (∀ a ∈ U, a ∉ s) ∧
    ∑ a ∈ S, epnMass P.A (a+8*W) (a+F*W) =
       ∑ x ∈ U, epnMass P.A x (x+W) := by
  have far (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (hab : a < b) : a+F*W < b := by
    have := hs a ha b hb hab
    exact (hz a (hS ha) b (hS hb) hab).resolve_left (by omega)
  constructor
  · intro x hx h'
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
    have := epz_zone_mem ht hx
    rcases hz a (hS ha) x h' (by omega) with hh|hh <;> omega
  rw [sum_biUnion]
  · refine sum_congr rfl fun a _ => ?_
    unfold epzZone
    rw [epz_cells _ _ hw,add_assoc,←Nat.add_mul,Nat.add_sub_cancel' ht]
  intro a ha b hb hab
  apply disjoint_left.mpr
  intro x hx hx'
  have := epz_zone_mem ht hx
  have := epz_zone_mem ht hx'
  rcases Nat.lt_or_gt_of_ne hab with h|h
  · have := far a ha b hb h; omega
  have := far b hb a ha h; omega

lemma epz_far_zones (_hw : 1 ≤ W)
    (hs : epvSeparated (8*W) s) (hz : epzZones W V s)
    (hg : ∀ a ∈ s, P.G (8*W) a V < g)
    (hp : ∀ a ∈ s, ∀ b ∈ s, a+V ≤ b → g ≤ max (P.G (8*W) a V) (P.G (8*W) b V)) :
    s.card ≤ 1 := by
  rw [card_le_one]
  have h (a : ℕ) (ha : a ∈ s) (b : ℕ) (hb : b ∈ s) : b ≤ a := by
    by_contra! hh
    have := hs a ha b hb hh
    have hf := (hz a ha b hb hh).resolve_left (by omega)
    exact (max_lt (hg a ha) (hg b hb)).not_ge (hp a ha b hb hf.le)
  exact fun _ ha _ hb => le_antisymm (h _ hb _ ha) (h _ ha _ hb)

lemma epz_partial (_hw : P.L ≤ W) (hv : W ≤ V) (hu : a+V ≤ u) :
    epzBill P.A P.G P.R W a u ≤ epnMass P.A (a+W) (a+V) +
      ∑ x ∈ Ico (a+V) u, epzF P.A P.G P.R W a x := by
  unfold epzBill
  rw [← sum_Ico_consecutive _ (Nat.add_le_add_left hv a) hu]
  exact add_le_add_left (epz_simple P.ha P.rpos P.rlt _ (by omega)) _

end EPZZones

section EPZSpace
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

structure epzSpace (n m W F g K u : ℕ) (D z B X : ℝ) (s : Finset ℕ) : Prop where
  field : epzField P n W K u D z B
  high : 2^n ≤ u
  wide : m*W = 2^n
  first : P.L ≤ W
  small : 8*W ≤ 2^n
  zone : 8 ≤ F
  cost : B*z ≤ X
  sub : s ⊆ epzStarts 0 W m
  act : ∀ a ∈ s, epzOn P.A W D a
  pin : epzZones W (F*W) s
  pair : ∀ a ∈ s, ∀ b ∈ s, a+F*W ≤ b →
    g ≤ max (P.G (8*W) a (F*W)) (P.G (8*W) b (F*W))
  low : ∀ U ⊆ epzStarts 0 W m, (∀ a ∈ U, a ∉ s) →
    ∑ a ∈ U, epnMass P.A a (a+W) ≤ X
  far : ∀ U ⊆ s, epvSeparated (8*W) U → (∀ a ∈ U, g ≤ P.G (8*W) a (F*W)) →
    epzPaid P U (8*W) (F*W) u ≤ X

variable {B : ℝ}

lemma epz_wide_count (hs : epzSpace P n m W F g K u D z B X s) {S : Finset ℕ}
    (hS : S ⊆ s) (hS' : epvSeparated (8*W) S) (hA : ∀ a ∈ S, a+F*W ≤ 2^n)
    (hG : ∀ a ∈ S, g ≤ P.G (8*W) a (F*W)) : (S.card:ℝ)*z ≤ 3*X := by
  have hw := hs.field.width
  have hv : W ≤ 8*W := by omega
  have ha (a : ℕ) (ha : a ∈ S) : a ≤ 2^n ∧ epzOn P.A (8*W) D a := by
    refine ⟨(Nat.le_add_right _ _).trans (hA a ha),?_⟩
    exact (hs.act a (hS ha)).trans (epn_enlarge P.ha le_rfl (by omega))
  obtain ⟨h₁,h₂⟩ := epz_zone_sum P hs.zone hw hS' hS hs.pin
  have h₃ := hs.low (S.biUnion (epzZone W F)) (by
    intro x hx
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
    exact epz_zone_sub hw hs.zone (hs.sub (hS ha)) ((hA a ha).trans_eq hs.wide.symm) hx) h₁
  have h₄ := epz_act_sum P hs.field hv hs.small hS' ha
  have h₅ := hs.far S hS hS' hG
  rw [epz_paid_eq] at h₄ h₅
  have ht := sum_le_sum (s:=S) (fun a ha =>
    epz_partial P (hs.first.trans hv) (Nat.mul_le_mul_right W hs.zone) ((hA a ha).trans hs.high))
  rw [sum_add_distrib,h₂] at ht
  change _ ≤ _+∑ a ∈ S, epzBill P.A P.G P.R (8*W) a u at h₄
  linarith only [h₃,h₄,h₅,ht,hs.cost]

lemma epz_close_bad (hs : epzSpace P n m W F g K u D z B X s)
    (S : Finset ℕ) (hS : S ⊆ s) (hS' : epvSeparated (8*W) S) :
    (S.card:ℝ)*z ≤ ((F*W:ℕ)+2:ℝ)*z + 3*X := by
  let T := S.filter fun a => a+F*W ≤ 2^n
  let G := T.filter fun a => g ≤ P.G (8*W) a (F*W)
  have ht := hS'.subset (filter_subset (fun a => a+F*W ≤ 2^n) S)
  have ht' : T ⊆ s := (filter_subset _ _).trans hS
  have hg := epz_wide_count P hs ((show G ⊆ T from filter_subset _ _).trans ht')
    (ht.subset (filter_subset _ _)) (fun a ha => (mem_filter.mp (mem_filter.mp ha).1).2)
    (fun a ha => (mem_filter.mp ha).2)
  have he : (T \ G).card ≤ 1 := by
    have hu := (sdiff_subset (s:=T) (t:=G)).trans ht'
    exact epz_far_zones P hs.field.width (ht.subset sdiff_subset)
      (fun a ha b hb => hs.pin a (hu ha) b (hu hb)) (fun a ha =>
        lt_of_not_ge (fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h⟩)))
      (fun a ha b hb => hs.pair a (hu ha) b (hu hb))
  have hd : (S \ T).card ≤ F*W+1 := by
    apply epz_card_interval
    intro a ha b hb
    obtain ⟨ha,hx⟩ := mem_sdiff.mp ha
    have hu : 2^n < a+F*W := not_le.mp (fun h => hx (mem_filter.mpr ⟨ha,h⟩))
    have hv := epz_grid (hs.sub (hS (mem_sdiff.mp hb).1))
    have := hs.wide
    omega
  rw [card_sdiff_of_subset (show T ⊆ S from filter_subset _ _)] at hd
  rw [card_sdiff_of_subset (show G ⊆ T from filter_subset _ _)] at he
  have h₀ : (S.card:ℝ) ≤ ((F*W:ℕ)+2:ℝ)+G.card := by
    exact_mod_cast (show S.card ≤ F*W+2+G.card by omega)
  linarith only [hg,mul_le_mul_of_nonneg_right h₀ hs.field.pos.le]

end EPZSpace

section EPZSpaceEnd
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

lemma epz_contra {W V T m z X c : ℝ} (ht : 10000 ≤ T)
    (hz : 0 < z) (hm : 0 < m) (hw : 0 ≤ W) (hw' : W ≤ T^10*z)
    (hx : X = m/T^11) (hb : 10000*(V+2)*W ≤ m)
    (hs : c*z ≤ (V+2)*z + 3*X) (ha : m ≤ X + c*(24*(65*W))) : False := by
  have ht' : 1 ≤ T := by linarith
  have ht₀ := zero_lt_one.trans_le ht'
  subst X
  have hv : m/T^11 ≤ m/T := div_le_div_of_nonneg_left hm.le ht₀ (le_self_pow₀ ht' (by decide))
  have hg : c ≤ V+2+3*(m/T^11)/z := by
    rw [←sub_le_iff_le_add',le_div_iff₀ hz]
    linarith
  have hh : 3*(m/T^11)/z * W ≤ 3*(m/T) := by
    refine le_trans (mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ 3*(m/T^11)/z)) ?_
    exact le_of_eq (by field_simp)
  have he : 10000*(m/T) ≤ m := by
    rw [←mul_div_assoc,div_le_iff₀ ht₀]
    linarith only [mul_le_mul_of_nonneg_right ht hm.le]
  linarith only [hb,ha,mul_le_mul_of_nonneg_right hg hw,hh,he,hv,hm]

lemma epz_no_space {B : ℝ} (hs : epzSpace P n m W F g K u D z B X s)
    (ht : 10000 ≤ t) (hm : 0 < epzCum P.A n)
    (hw : W ≤ (t:ℝ)^10*z) (hx : X = epzCum P.A n/(t:ℝ)^11)
    (hb : 10000*((F*W:ℕ)+2:ℝ)*W ≤ epzCum P.A n) :
    False := by
  have hh : epvSeparated W s := (epz_spread 0 W m).subset hs.sub
  have he : evShare (8*W) s (fun a => epnMass P.A a (a+W)) (24*(65*W)) := by
    intro T hT hv
    have hc : T.card ≤ 24 := by
      apply evSeparated_count hs.field.width (hh.subset hT)
      intro a ha b hb
      have := hv a ha b hb
      have := hs.field.width
      omega
    refine le_trans (epz_sum_cap ?_) (mul_le_mul_of_nonneg_right
      (show (T.card:ℝ) ≤ 24 by exact_mod_cast hc) (by positivity))
    intro a _
    simpa only [Nat.add_sub_cancel_left] using epn_linear P.ha a (a+W)
  obtain ⟨S,hS,hS',hcap⟩ := he.net (by have := hs.field.width; omega)
  refine epz_contra (by exact_mod_cast ht : (10000:ℝ) ≤ t) hs.field.pos hm (by positivity)
    hw hx hb (epz_close_bad P hs S hS hS') ?_
  have hl := epz_cells P.A 0 hs.field.width m
  rw [zero_add,hs.wide] at hl
  have h₀ := hs.low (epzStarts 0 W m \ s) sdiff_subset (fun a ha => (mem_sdiff.mp ha).2)
  change epnMass _ _ _ ≤ _
  rw [← hl,← sum_sdiff hs.sub]
  exact add_le_add h₀ hcap

end EPZSpaceEnd

section EPZSplit
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (Y : epzPin)

def epzReach (j n : ℕ) :=
  ∀ a ≤ 2^n, ¬Y.Safe a j → ∃ x ≥ a, x < a+2*2^j ∧ ∃ p, Y.Q x p ∧ j^3 < p

lemma epz_reach (c : ℕ) (hc : 4*(Y.D*Y.E) ≤ 2^c) :
    ∀ᶠ n in atTop, epzReach Y (epzScale c n) n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (epf_dom_log_nat 1 (4*(Y.D*Y.E)))
  filter_upwards [eventually_ge_atTop (N+3),epz_scale_lt c] with n hn hj a ha hh
  obtain ⟨x,hx,p,hp,hp',he⟩ := epz_witness Y hh
  refine ⟨x,hx,?_,p,hp,hp'⟩
  have ht := Nat.mul_le_mul_left Y.D (Y.init x p hp)
  have hw : 2^epzScale c n ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) hj.le
  have hn' : 1 ≤ n := by omega
  have hl := (epz_width c hn').1
  have hu : x+2 ≤ 2^(n+3) := by
    have hs := Nat.lt_two_pow_self (n:=n)
    rw [pow_add]
    rcases lt_or_ge (x+2) N with h|h
    · norm_num; omega
    have hv := hN _ h
    rw [pow_one,mul_assoc,mul_assoc] at hv
    norm_num
    omega
  have hv := Nat.log_mono_right (b:=2) hu
  rw [Nat.log_pow (by decide)] at hv
  have hp'' : Y.D*p ≤ 2^epzScale c n := by
    refine ht.trans (le_trans ?_ ((Nat.mul_le_mul_right _ hc).trans hl))
    rw [← mul_assoc Y.D Y.E,mul_comm 4 (Y.D*Y.E),mul_assoc (Y.D*Y.E)]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

def epzSpan (n : ℕ) := 64*2^((epzLg n)^2)

lemma epz_span_size (c : ℕ) :
    ∀ᶠ n in atTop, let t := epzLg n; let W := 2^epzScale c n
      epzSpan n*W + 2*W + 2 ≤ 2^(3*t^2) := by
  filter_upwards [epz_lg_tend.eventually (eventually_ge_atTop (c+10))] with n hn
  let t := epzLg n
  let W := 2^epzScale c n
  have h₀ : 1 ≤ W := Nat.two_pow_pos _
  have h₁ : W ≤ 2^(t^2)*W := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have h₂ : 7+t^2+epzScale c n ≤ 3*t^2 := by
    change c+10 ≤ t at hn
    change 7+t^2+(t+c) ≤ _
    nlinarith
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h₂
  rw [pow_add 2 _ (epzScale c n),pow_add 2 7] at h₃
  change 128*2^(t^2)*W ≤ 2^(3*t^2) at h₃
  change 64*2^(t^2)*W+2*W+2 ≤ 2^(3*t^2)
  rw [mul_assoc 64]
  rw [mul_assoc 128] at h₃
  omega

lemma epz_zones (c : ℕ) (hc : 4*(Y.D*Y.E) ≤ 2^c) :
    ∀ᶠ n in atTop, let j := epzScale c n; let W := 2^j
      ∀ s : Finset ℕ, (∀ a ∈ s, a ≤ 2^n ∧ ¬Y.Safe a j) →
        epzZones W (epzSpan n*W) s := by
  filter_upwards [epz_reach Y c hc,epz_span_size c,
    epz_lg_tend.eventually (epz_cube (3*Y.E)),eventually_ge_atTop (Y.E+1)]
    with n he hh hc' hn j W s hs a ha b hb hab
  obtain ⟨x,hx,hx',p,hp,hp'⟩ := he a (hs a ha).1 (hs a ha).2
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := he b (hs b hb).1 (hs b hb).2
  have ht : Y.E*(3*(epzLg n)^2+1) ≤ j^3 := by
    refine le_trans ?_ (hc'.trans (Nat.pow_le_pow_left (Nat.le_add_right _ c) 3))
    linarith
  have hW : Y.E ≤ W := by
    refine (by omega : Y.E ≤ n).trans ((Nat.le_succ n).trans ?_)
    exact (epz_lg_hi n).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ c))
  change x < a+2*W at hx'
  change y < b+2*W at hy'
  change epzSpan n*W+2*W+2 ≤ _ at hh
  by_contra! h
  have h₁ := epz_cluster Y (show x ≤ y by omega) hp hq hp' hq'
    (h:=3*(epzLg n)^2) (by omega) ht
  omega

end EPZSplit

section EPZPair
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

lemma epz_pair_num (ht : 1 ≤ t) (hJ : 8*P.C*F < J) (hJ' : 1 ≤ J)
    (hu : u ≤ 4*t)
    (h : ((t^2:ℕ):ℝ) ≤ P.C * (a+(b:ℝ)+1) * (u:ℝ)) :
    F*(t/J) ≤ max a b := by
  by_contra! h'
  have he : a+b+1 ≤ 2*(F*(t/J)) := by omega
  have hc := P.cpos
  have hv : (0:ℝ) < t := by positivity
  have hi : ((a+(b:ℝ)+1))*J ≤ 2*F*(t:ℝ) := by
    have hh := Nat.mul_le_mul_right J he
    rw [mul_assoc,mul_assoc, mul_comm (t/J)] at hh
    refine le_trans (by exact_mod_cast hh :
      ((a+(b:ℝ)+1))*J ≤ 2*(F*((J:ℝ)*(t/J:ℕ)))) ?_
    have hi : (J:ℝ)*(t/J:ℕ) ≤ t := by exact_mod_cast Nat.mul_div_le _ _
    rw [mul_assoc]
    gcongr
  have ht' : (u:ℝ) ≤ 4*t := by exact_mod_cast hu
  rw [Nat.cast_pow] at h
  have hj : (0:ℝ) < J := by positivity
  have hh : (t:ℝ)^2*J ≤ 8*P.C*F*t^2 := by
    refine (mul_le_mul_of_nonneg_right h hj.le).trans ?_
    rw [mul_right_comm _ (u:ℝ),mul_assoc P.C _ (J:ℝ)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hi hc.le) ht' (by positivity)
      (by positivity)).trans_eq (by ring)
  exact (mul_lt_mul_of_pos_right hJ (by positivity : 0 < (t:ℝ)^2)).not_ge
    (by rwa [mul_comm (J:ℝ)])

structure epzDistance (n W g : ℕ) : Prop where
  pair : ∀ a b, a ≤ 2^n → b ≤ 2^n → a+epzSpan n*W ≤ b →
    g ≤ max (P.G (8*W) a (epzSpan n*W)) (P.G (8*W) b (epzSpan n*W))
  far : ∀ s : Finset ℕ, (∀ a ∈ s, a ≤ 2^n) → epvSeparated (8*W) s →
    (∀ a ∈ s, g ≤ P.G (8*W) a (epzSpan n*W)) → ∀ u : ℕ,
    epzPaid P s (8*W) (epzSpan n*W) u ≤ epzCum P.A n/(epzLg n:ℝ)^11

lemma epz_distance : ∀ᶠ n in atTop, epzRecord P n → ∀ W : ℕ, P.L ≤ W →
    8*W ≤ 2^n → ∃ g : ℕ, epzDistance P n W g := by
  obtain ⟨F,hF,hF'⟩ := epz_shrink P.ratio_lo P.ratio_hi
  obtain ⟨J,hJ⟩ := exists_nat_gt (8*P.C*F)
  have hc := P.cpos
  have hJ' : 1 ≤ J := by have : (0:ℝ) < J := lt_trans (by positivity) hJ; exact_mod_cast this
  filter_upwards [epn_log_scale 1,epz_far_coeff P hF hF' hJ'] with n hn he hr W hw hw'
  let t := epzLg n
  let V := epzSpan n*W
  have hv : 8*(8*W)*2^((epzLg n)^2) = V := by unfold V epzSpan; ring
  have hw₁ : P.L ≤ 8*W := by omega
  refine ⟨F*(t/J),⟨?_,?_⟩⟩
  · intro a b ha hb hh
    have hh' := P.sch.pair (8*W) a b n (epzLg n^2) hw₁ (by rw [hv]; unfold V; omega)
      ((Nat.sub_le _ _).trans hb)
    rw [hv] at hh'
    rw [one_mul] at hn
    have hu : Nat.log 2 (n+2)+1 ≤ 4*epzLg n := by unfold epzLg; omega
    rw [show (Nat.log 2 (n+2):ℝ)+1 = ((Nat.log 2 (n+2)+1:ℕ):ℝ) by push_cast; rfl] at hh'
    exact epz_pair_num P (epz_lg n) hJ hJ' hu hh'
  intro s hs hp hg u
  have hv₀ : 1 ≤ V := Nat.mul_pos
    (Nat.mul_pos (by decide : 0 < 64) (Nat.two_pow_pos _)) (P.sch.pos.trans hw)
  refine (epz_all_paid P hw₁ hp hv₀ hs hw' hr hg (t/J) u).trans ?_
  conv_rhs => rw [←one_div_mul_eq_div]
  refine mul_le_mul_of_nonneg_right (he.trans ?_) (epz_cum_pos P.ha n)
  have ht : (1:ℝ) ≤ t := by exact_mod_cast epz_lg _
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ht (by decide))

end EPZPair

section EPZUnits
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

def epzN (p n : ℕ) := n / epzLg n ^ p
noncomputable def epzTarget (n : ℕ) := (2:ℝ)^epzN 4 n

lemma epz_target_one (n : ℕ) : 1 ≤ epzTarget n :=
  one_le_pow₀ (by norm_num)

lemma epz_dom (k D : ℕ) : ∀ᶠ n in atTop, D * epzLg n^k ≤ n :=
  epf_dom_log_nat k D

lemma epz_nat_dom (D p b : ℕ) : ∀ᶠ n in atTop, D * epzLg n^b ≤ epzN p n := by
  filter_upwards [epz_dom (b+p) D] with n he
  rw [epzN,Nat.le_div_iff_mul_le (Nat.pow_pos (epz_lg n)),mul_assoc,←pow_add]
  exact he

lemma epz_real_dom (D : ℝ) (p b : ℕ) :
    ∀ᶠ n in atTop, D * (epzLg n:ℝ)^b ≤ epzN p n := by
  obtain ⟨d,hd⟩ := exists_nat_gt D
  filter_upwards [epz_nat_dom d p b] with n he
  exact (mul_le_mul_of_nonneg_right hd.le (by positivity : 0 ≤ (epzLg n:ℝ)^b)).trans
    (by exact_mod_cast he)

lemma epz_nat_gap (p q : ℕ) (n : ℕ) :
    epzN (p+q) n * epzLg n ^ q ≤ epzN p n := by
  rw [epzN,epzN,pow_add,← Nat.div_div_eq_div_mul,mul_comm]
  exact Nat.mul_div_le _ _

lemma epz_nat_upper (p n : ℕ) : epzN p n ≤ n := Nat.div_le_self _ _

lemma epz_quot (p n : ℕ) : n < (epzN p n + 1) * epzLg n ^ p := by
  rw [mul_comm]
  exact Nat.lt_mul_div_succ _ (Nat.pow_pos (epz_lg n))

lemma epz_quot_hi (p n : ℕ) (he : 1 ≤ epzN p n) :
    n ≤ 2 * epzN p n * epzLg n ^ p :=
  (epz_quot p n).le.trans (Nat.mul_le_mul_right _ (by omega))

lemma epz_budget_count (E : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n+1:ℝ)^(E*(epzN 8 n+1)) * (n/(epzLg n:ℝ)^9) ≤
      epzTarget n / (epzLg n:ℝ)^11 := by
  filter_upwards [epz_nat_dom 1 8 0,epz_lg_tend.eventually (eventually_ge_atTop (2*E+12)),
    epz_scale_lt 0] with n hh ht hl
  let t := epzLg n
  let k := epzN 8 n
  have ht' : 1 ≤ t := epz_lg n
  have hk : 1 ≤ k := by simpa [k] using hh
  have hh : t * (E*(k+1)+12) ≤ epzN 4 n := by
    refine le_trans ?_ (epz_nat_gap 4 4 n)
    have ht₀ : t ≤ t^3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
    have hz : E*(k+1)+12 ≤ k*t^3 := by
      refine le_trans ?_ (Nat.mul_le_mul_left k (ht.trans ht₀))
      nlinarith
    exact (Nat.mul_le_mul_left t hz).trans_eq (by change t*(k*t^3)=k*t^4; ring)
  have he : (n+1)^(E*(k+1)+12) ≤ (2:ℕ)^epzN 4 n := by
    refine (Nat.pow_le_pow_left (epz_lg_hi _) _).trans ?_
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) hh
  have ht₀ : (1:ℝ) ≤ t := by exact_mod_cast ht'
  have ht₁ := zero_lt_one.trans_le ht₀
  rw [le_div_iff₀ (show (0:ℝ) < t^11 by positivity)]
  have he' : (n+1:ℝ)^(E*(k+1)+12) ≤ epzTarget n := by unfold epzTarget; exact_mod_cast he
  rw [pow_add,show (n+1:ℝ)^12=(n+1)*(n+1)^11 by ring] at he'
  have hl' : (t:ℝ) ≤ n+1 := by unfold epzScale at hl; exact_mod_cast (show t ≤ n+1 by unfold t; omega)
  have hh' : (n:ℝ)/t^9 ≤ n+1 :=
    (div_le_self (by positivity) (one_le_pow₀ ht₀)).trans (by linarith)
  rw [mul_assoc]
  refine le_trans ?_ he'
  exact mul_le_mul_of_nonneg_left (mul_le_mul hh' (pow_le_pow_left₀ ht₁.le hl' _)
    (by positivity) (by positivity)) (by positivity)

end EPZUnits

section EPZTarget
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

lemma epz_target_edge (c : ℕ) :
    ∀ᶠ n in atTop, let W := 2^epzScale c n
      (10000:ℝ)*((epzSpan n*W:ℕ)+2:ℝ)*W ≤ epzTarget n := by
  filter_upwards [epz_lg_tend.eventually (eventually_ge_atTop (c+30)),epz_span_size c,
    epz_nat_dom 4 4 2] with n hn hs hd
  let t := epzLg n
  let W := 2^epzScale c n
  change c+30 ≤ t at hn
  have he : 14+3*t^2+epzScale c n ≤ epzN 4 n := by
    refine le_trans ?_ hd
    change 14+3*t^2+(t+c) ≤ 4*t^2
    nlinarith
  have ht := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he
  rw [pow_add 2 _ (epzScale c n),pow_add 2 14] at ht
  have hv : epzSpan n*W+2 ≤ 2^(3*t^2) := le_trans
    (by change epzSpan n*W+2 ≤ epzSpan n*W+2*W+2; omega) hs
  have hh : 10000*(epzSpan n*W+2)*W ≤ 2^epzN 4 n :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 10000 ≤ 2^14) hv)) ht
  unfold epzTarget
  exact_mod_cast hh

lemma epz_target_width (c : ℕ) :
    ∀ᶠ n in atTop, let W := 2^epzScale c n; let t := (epzLg n:ℝ)
      P.L ≤ W ∧ 8*W ≤ 2^n ∧ (W:ℝ) ≤ t^10*(n/t^9) ∧ 1 ≤ n/t^9 := by
  filter_upwards [eventually_ge_atTop (P.L+1),epz_lg_tend.eventually
    (eventually_ge_atTop (2^(c+1))),epz_scale_lt (c+3),epz_dom 9 1] with n hn ht hl hd
  let t := epzLg n
  obtain ⟨hl',hu⟩ := epz_width c (show 1 ≤ n by omega)
  have he : 8*(2^epzScale c n) ≤ (2:ℕ)^n := by
    rw [mul_comm,show (8:ℕ)=2^3 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold epzScale at *; omega)
  have ht₀ := epz_lg n
  have hp : (0:ℝ) < t := by unfold t; positivity
  refine ⟨(by omega : P.L ≤ n+1).trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos c)).trans hl'),he,?_,?_⟩
  · have hh : ((2^epzScale c n:ℕ):ℝ) ≤ (t:ℝ)*n := by exact_mod_cast hu.trans (Nat.mul_le_mul_right _ ht)
    exact hh.trans_eq (by field_simp; exact mul_comm _ _)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast hd

lemma epz_target_log (n : ℕ) :
    Real.log (2*(n+1:ℝ)^3) ≤ 33*(epzLg n:ℝ) := by
  refine le_trans (Real.log_le_log (by positivity) ?_) (epz_log_bill n)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (by decide)) (by norm_num)

lemma epz_target_fire (L : ℕ) :
    ∀ᶠ n in atTop,
      P.M * epfLL (2^(L*n)) ≤ epzN 8 n ∧
      P.M * (n/(epzLg n:ℝ)^9 + 1 + Real.log (2*(n+1:ℝ)^3)) ≤ epzN 8 n := by
  filter_upwards [epn_log_scale L,epz_real_dom (100*P.M) 8 1,epz_nat_dom 1 8 0,
    epz_lg_tend.eventually (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*P.M)))]
    with n he hh hk ht
  rw [pow_one] at hh
  have hp := P.mpos
  have h₀ : (1:ℝ) ≤ epzLg n := by exact_mod_cast epz_lg n
  have h₁ := zero_lt_one.trans_le h₀
  constructor
  · have h₂ : (Nat.log 2 (L*n+2):ℝ)+2 ≤ 4*(epzLg n:ℝ) := by exact_mod_cast he
    have := (epn_loglog (le_refl ((2:ℕ)^(L*n)))).trans h₂
    exact (mul_le_mul_of_nonneg_left this hp.le).trans (by nlinarith)
  have hz : P.M*(n/(epzLg n:ℝ)^9) ≤ epzN 8 n/2 := by
    change 4*P.M ≤ (epzLg n:ℝ) at ht
    have hu : (n:ℝ) ≤ 2*(epzN 8 n:ℝ)*(epzLg n:ℝ)^8 := by
      exact_mod_cast epz_quot_hi 8 n (by simpa using hk)
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hu hp.le,
      mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (epzN 8 n:ℝ)*(epzLg n:ℝ)^8)]
  linarith only [hz,mul_le_mul_of_nonneg_left (epz_target_log n) hp.le,
    mul_le_mul_of_nonneg_left h₀ hp.le,hh,show (0:ℝ) ≤ P.M * epzLg n by positivity]

end EPZTarget

section EPZField
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

lemma epz_span_high (hL : 4 ≤ L) (hn : 1 ≤ n) (hw : W ≤ 2^n) :
    8*W ≤ 2^(L*n) := by
  refine (Nat.mul_le_mul_left 8 hw).trans ?_
  rw [show (8:ℕ)=2^3 by decide,←pow_add]
  exact Nat.pow_le_pow_right (by decide)
    ((by omega : 3+n ≤ 4*n).trans (Nat.mul_le_mul_right _ hL))

lemma epz_field : ∀ᶠ n in atTop, epzRecord P n → epzTarget n ≤ epzCum P.A n →
    ∀ W : ℕ, P.L ≤ W → P.E*n ≤ W → 1 ≤ n/(epzLg n:ℝ)^9 →
      ∃ (B : ℝ) (u : ℕ), 2^n ≤ u ∧
        B*(n/(epzLg n:ℝ)^9) ≤ epzCum P.A n/(epzLg n:ℝ)^11 ∧
        epzField P n W (epzN 8 n) u ((n+1:ℝ)^3) (n/(epzLg n:ℝ)^9) B := by
  obtain ⟨L,hL,h₀⟩ := epz_terminal P
  filter_upwards [h₀,P.tim.sparse,epz_grid_bill P,epz_target_fire P L,epz_budget_count P.E,
    eventually_ge_atTop 1] with n he ht hh hk hB hn hr hm W hw hw' hz
  let z := n/(epzLg n:ℝ)^9
  let B := (n+1:ℝ)^(P.E*(epzN 8 n+1))
  have hl : (1:ℝ) ≤ epzLg n := by exact_mod_cast epz_lg n
  have hb : B*z ≤ epzCum P.A n/(epzLg n:ℝ)^11 :=
    hB.trans (div_le_div_of_nonneg_right hm (by positivity))
  have hc : B*z ≤ epzCum P.A n := hb.trans (div_le_self (epz_cum_pos P.ha n) (one_le_pow₀ hl))
  refine ⟨B,2^n+2^(L*n),Nat.le_add_right _ _,hb,zero_lt_one.trans_le hz,P.sch.pos.trans hw,
    ⟨by unfold B; positivity,hc⟩,?_,?_,?_⟩
  · intro V hV hu s hs ha
    unfold B
    exact_mod_cast ht V (epzN 8 n) (hw'.trans hV) hu s hs
      (fun a _ b hb => (Nat.sub_le _ _).trans (ha b hb).1) (fun a ha' => (ha a ha').2)
  · intro V hV hu s hs ha
    exact hh hr V (hw.trans hV) hu s hs ha _
  intro V a hV hu ha hact hfire
  have hk' : epzN 8 n ≤ V := (epz_nat_upper _ _).trans
    ((Nat.le_mul_of_pos_left _ P.tim.pos).trans (hw'.trans hV))
  have ht := P.lower a V (2^(L*n)) _ _ _ (hw.trans hV) (epz_span_high hL hn hu)
    hk' (one_le_pow₀ (by simp)) hk.1 hk.2 hfire (Or.inr hact)
  have he' := he V a (hw.trans hV) hu ha
  have h₁ := epz_mono P.ha P.rpos P.G V a (Nat.add_le_add_right ha (2^(L*n)))
  rw [Nat.cast_pow,Nat.cast_ofNat] at ht
  linarith only [ht,he',h₁]

lemma epz_build_space {Y : epzPin} {B : ℝ} (hj : j ≤ n) (hjt : t ≤ j+1)
    (ht : 8 ≤ t) (hn : 10*(t:ℝ)^16 ≤ n) (ht' : t = epzLg n)
    (hw : W = 2^j) (hz : 1 ≤ z) (hw' : W ≤ (t:ℝ)^10*z) (hW : P.L ≤ W)
    (hH : 8*W ≤ 2^n) (hm : 1 ≤ epzCum P.A n)
    (hSafe : epzSmall P.A Y j (1/(j+1:ℝ)^24))
    (hf : epzField P n W K u ((n+1:ℝ)^3) z B) (hu : 2^n ≤ u) (hB : B*z ≤ epzCum P.A n/(t:ℝ)^11)
    (hG : epzDistance P n W g) (hZ : ∀ s : Finset ℕ, (∀ a ∈ s, a ≤ 2^n ∧ ¬Y.Safe a j) →
        epzZones W (epzSpan n*W) s) :
    ∃ s : Finset ℕ, epzSpace P n (2^(n-j)) W (epzSpan n) g K u ((n+1:ℝ)^3) z B
      (epzCum P.A n/(t:ℝ)^11) s := by
  let D := (n+1:ℝ)^3
  let s := (epzStarts 0 W (2^(n-j))).filter (epzHazard P Y j D)
  have hs : s ⊆ epzStarts 0 W (2^(n-j)) := filter_subset _ _
  have hm' : 2^(n-j) * W = 2^n := by rw [hw,←pow_add,Nat.sub_add_cancel hj]
  have hs' (a : ℕ) (ha : a ∈ s) : a ≤ 2^n ∧ ¬Y.Safe a j := by
    have := epz_grid (hs ha)
    exact ⟨by omega,(mem_filter.mp ha).2.1⟩
  refine ⟨s,hf,hu,hm',hW,hH,?_,hB,hs,?_,hZ s hs',?_,?_,?_⟩
  · exact (by decide : 8 ≤ 64).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  · intro a ha
    rw [hw]
    exact (mem_filter.mp ha).2.2
  · intro a ha b hb
    exact hG.pair a b (hs' a ha).1 (hs' b hb).1
  · intro U hU h
    have hc := epz_counts P hf
    rw [hw,← ht'] at hc
    have hv (a : ℕ) (ha : a ∈ U) : ¬epzHazard P Y j D a :=
      fun h₀ => h a ha (mem_filter.mpr ⟨hU ha,h₀⟩)
    rw [hw] at hU hw' ⊢
    have he := epz_safe_sum P hc (one_le_pow₀ (by simp)) hj hjt (by omega)
      (by have := hf.pos; have := epz_cum_pos P.ha n; positivity) hSafe hU hv
    push_cast at hw'
    exact he.trans (epz_light (by exact_mod_cast ht) hn hm hz hw')
  intro U hU hsep hg
  rw [ht']
  exact hG.far U (fun a ha => (hs' a (hU ha)).1) hsep hg u

end EPZField

section EPZRecord
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

lemma epz_record_bound (hi : epzInitial P.A) :
    ∀ᶠ n in atTop, epzRecord P n → epzCum P.A n < epzTarget n := by
  obtain ⟨Y,hY⟩ := epz_local_power P hi
  let c := 4*(Y.D*Y.E)+P.E
  have hc : 4*(Y.D*Y.E) ≤ 2^c := (Nat.le_add_right _ _).trans Nat.lt_two_pow_self.le
  have hc' : P.E ≤ 2^c := (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le
  filter_upwards [epz_field P,epz_distance P,epz_target_width P c,epz_target_edge c,
    epz_zones Y c hc,(epz_scale_tend c).eventually hY,epz_scale_lt c,
    epz_dom 16 10,epz_lg_tend.eventually (eventually_ge_atTop 10000),eventually_ge_atTop 1]
    with n hf hd hw he hZ hS hj hn ht hn' hr
  by_contra! h
  let j := epzScale c n
  let W := 2^j
  obtain ⟨hl,hh,hw',hz⟩ := hw
  obtain ⟨g,hg⟩ := hd hr W hl hh
  have hu : P.E*n ≤ W := (Nat.mul_le_mul hc' (Nat.le_succ n)).trans (epz_width c hn').1
  obtain ⟨B,u,hu',hb,hf'⟩ := hf hr h W hl hu hz
  have hm := (epz_target_one n).trans h
  obtain ⟨s,hs⟩ := epz_build_space P hj.le (show epzLg n ≤ epzScale c n+1 by unfold epzScale; omega)
    (by omega) (by exact_mod_cast hn) rfl rfl hz hw' hl hh hm hS hf' hu' hb hg hZ
  exact epz_no_space P hs ht (zero_lt_one.trans_le hm) hw' rfl (he.trans h)

noncomputable def epzRatio (A : ℕ → ℝ) (n : ℕ) := epzCum A n / 2^n

lemma epz_record_choose (hn : 0 < epzCum P.A n) :
    ∃ m ≥ n, epzRecord P m ∧ epzRatio P.A n ≤ epzRatio P.A m := by
  have hr : 0 < epzRatio P.A n := div_pos hn (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (epn_slow P.ha hr)
  let s := Icc n (N+n)
  have hs : n ∈ s := mem_Icc.mpr ⟨le_rfl,by omega⟩
  obtain ⟨m,hm,hM⟩ := exists_max_image s (epzRatio P.A) ⟨n,hs⟩
  have hm₀ := (mem_Icc.mp hm).1
  refine ⟨m,hm₀,fun i => ?_,hM n hs⟩
  have he : epzRatio P.A (m+i) ≤ epzRatio P.A m := by
    rcases le_total (m+i) (N+n) with h|h
    · exact hM _ (mem_Icc.mpr ⟨by omega,h⟩)
    have ht := hN (2^(m+i)) (by have := Nat.lt_two_pow_self (n:=m+i); omega)
    have hu : epzRatio P.A (m+i) < epzRatio P.A n := by
      unfold epzRatio
      rw [div_lt_iff₀ (by positivity)]
      push_cast at ht
      exact ht
    exact hu.le.trans (hM n hs)
  unfold epzRatio at he
  rw [div_le_div_iff₀ (by positivity) (by positivity),pow_add] at he
  exact le_of_mul_le_mul_right (by linarith only [he]) (by positivity : 0 < (2:ℝ)^m)

lemma epz_monocap (p : ℕ) (hm : n ≤ m) : epzN p m ≤ epzN p n + (m-n) := by
  have ht := epz_lg n
  have hw : epzLg n ≤ epzLg m := Nat.add_le_add_right (Nat.log_mono_right hm) 1
  have hv := Nat.pow_le_pow_left hw p
  have hu := epz_quot p n
  have hs := Nat.le_mul_of_pos_right (m-n) (Nat.pow_pos (n:=p) ht)
  let k := epzN p m
  have hh : k*(epzLg n)^p ≤ m := (Nat.mul_le_mul_left k hv).trans (Nat.div_mul_le_self _ _)
  by_contra! h
  have he := Nat.mul_le_mul_right (epzLg n^p) (show epzN p n + 1 + (m-n) ≤ k by unfold k; omega)
  rw [add_mul] at he
  omega

theorem epz_global_bound (hi : epzInitial P.A) :
    ∀ᶠ n in atTop, epzCum P.A n < epzTarget n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (epz_record_bound P hi)
  filter_upwards [eventually_ge_atTop N] with n hn
  by_contra! h
  have hp := zero_lt_one.trans_le ((epz_target_one n).trans h)
  obtain ⟨m,hm,hr,hM⟩ := epz_record_choose P hp
  apply (hN m (hn.trans hm) hr).not_ge
  have he : epzTarget m ≤ epzTarget n*2^(m-n) := by
    unfold epzTarget
    rw [←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (epz_monocap _ hm)
  refine he.trans ((mul_le_mul_of_nonneg_right h (by positivity)).trans ?_)
  unfold epzRatio at hM
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hM
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^n)
  rwa [mul_assoc,← pow_add,Nat.sub_add_cancel hm]

end EPZRecord
