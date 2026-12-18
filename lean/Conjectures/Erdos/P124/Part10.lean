import Conjectures.Erdos.P124.Part09
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EAUsable

def eaUsable (D : Finset ℕ) (k L U : ℕ) : Prop :=
  ∃ d ∈ D, ∃ i : ℕ, k ≤ i ∧
    (let v := d^i
     U ≤ 2*v ∧ v ≤ 2*U ∧
     (∀ x : ℕ, v ≤ x → L*(x + (if v < x then v else 0)) + U ≤
       L*(∑ p ∈ epCoins D k x, epValue p)) ∧
     ((∀ e ∈ D, ∀ j : ℕ, k ≤ j → e^j = v → e=d) ∨
       L*(2*v)+U ≤ L*(∑ p ∈ epCoins D k v, epValue p)) ∧
     (∀ e ∈ D, ∀ l m : ℕ, 0 < l → 0 < m → e^l = d^m →
       ∃ j : ℕ, k ≤ j ∧ e^j = v))

end EAUsable

section EAFarSlack
open Finset

def eaSum (D : Finset ℕ) (k x : ℕ) := ∑ p ∈ epCoins D k x, epValue p

noncomputable def eaSigma (D : Finset ℕ) : ℝ := ∑ d ∈ D, (d - 1 : ℝ)⁻¹

noncomputable def eaBias (D : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ d ∈ D, (d:ℝ)^k * (d - 1 : ℝ)⁻¹

noncomputable def eaTotal (D : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ d ∈ D, (epNext d 0 x:ℝ) * (d - 1 : ℝ)⁻¹

lemma ea_sigma (D : Finset ℕ) :
    eaSigma D = ((∑ d ∈ D, (d - 1 : ℚ)⁻¹):ℚ) := by
  unfold eaSigma
  push_cast
  rfl

lemma ea_total_sum {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) (k x : ℕ) :
    eaTotal D x ≤ (eaSum D k x:ℝ) + eaBias D k := by
  have hh : (eaSum D k x:ℝ) + eaBias D k =
      ∑ d ∈ D, (epNext d k x:ℝ)*(d-1:ℝ)⁻¹ := by
    have he := congrArg (fun q : ℚ => (q:ℝ)) (ep_sum_exact D k x hd)
    push_cast at he
    rw [← Nat.cast_sum] at he
    unfold eaSum eaBias
    rw [he,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hh]
  apply sum_le_sum
  intro d hmem
  have h := hd d hmem
  have hh' : (3:ℝ) ≤ d := by exact_mod_cast h
  have hle : epNext d 0 x ≤ epNext d k x :=
    Nat.pow_le_pow_right (by omega) (max_le_max (Nat.zero_le _) le_rfl)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (inv_nonneg.mpr (by linarith))

lemma ea_total_zero {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) (x : ℕ) :
    eaTotal D x = (eaSum D 0 x:ℝ) + eaSigma D := by
  have he := congrArg (fun q : ℚ => (q:ℝ)) (ep_sum_exact D 0 x hd)
  push_cast at he
  rw [← Nat.cast_sum] at he
  simp only [pow_zero,one_mul] at he
  unfold eaSum eaSigma
  rw [he,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma ea_next_upper {a x : ℕ} (ha : 2 ≤ a) (hx : 0 < x) :
    epNext a 0 x ≤ a*x := by
  rw [epNext,Nat.zero_max]
  cases h : Nat.clog a x with
  | zero =>
    rw [pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hx.ne')
  | succ i =>
    have h' := (Nat.lt_clog_iff_pow_lt ha).mp (show i < Nat.clog a x by omega)
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ h'.le

lemma ea_excess_forces {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    {A M U x : ℕ} (hA : 0 < A) (hU : 0 < U) (hM : ∀ d ∈ D, d ≤ M)
    (h : eaTotal D x < (x:ℝ)*eaSigma D + A*U) :
    ∀ d ∈ D, epNext d 0 x ≤ x + (A*M)*U := by
  intro d hd'
  by_contra! hbad
  have h₁ : ((A:ℚ)*U)*(d-1:ℚ) < ↑(A*M*U : ℕ) := by
    have hh : (d:ℚ)-1 < M := by
      have hh' : (d:ℚ) ≤ M := by exact_mod_cast hM d hd'
      linarith
    push_cast
    linarith only [mul_lt_mul_of_pos_left hh (show 0 < (A:ℚ)*U by positivity)]
  have he := congrArg (fun q : ℚ => (q:ℝ)) (ep_sum_exact D 0 x hd)
  push_cast at he
  rw [← Nat.cast_sum] at he
  simp only [pow_zero,one_mul] at he
  have he' : (A:ℝ)*U ≤ ∑ d ∈ D, ((epNext d 0 x:ℝ)-x)*(d-1:ℝ)⁻¹ := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr (ep_large_excess D 0 x hd hd' h₁ hbad)
    push_cast at hh
    exact hh
  rw [ea_total_zero hd] at h
  unfold eaSum eaSigma at h
  linarith

lemma ea_far_slack {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ eaSigma D)
    {a M H n z : ℕ} (hM : ∀ d ∈ D, d ≤ M) (haD : a ∈ D)
    {ε : ℝ} (hv : eaViable (eaRotation D a) a (2*(4*M)*a) ε H z n)
    (x : ℕ) (hx : a^(n+H) ≤ x) :
    (x:ℝ)+4*(a:ℝ)^n ≤ eaTotal D x := by
  have ha := hd a haD
  have ha' : 1 < a := by omega
  have hp : 0 < x := (pow_pos (show 0 < a by omega) _).trans_le hx
  by_contra! h
  have hh : eaTotal D x < (x:ℝ)*eaSigma D + (4:ℕ)*((a^n:ℕ):ℝ) := by
    push_cast
    linarith only [h, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) x)]
  have hle := ea_excess_forces hd (by decide : 0 < 4) (pow_pos (by omega : 0 < a) n) hM hh
  have hr : n+H ≤ Nat.clog a x := by
    apply (Nat.pow_le_pow_iff_right ha').mp
    have hh' := ep_le_next ha 0 x
    rw [epNext,Nat.zero_max] at hh'
    exact hx.trans hh'
  let m := Nat.clog a x - n
  have hm : H ≤ m := by unfold m; omega
  have hEq : epNext a 0 x = a^(n+m) := by
    rw [epNext,Nat.zero_max,show n+m=Nat.clog a x by unfold m; omega]
  have h₁ := ep_le_next ha 0 x
  have h₂ := hle _ haD
  have h₃ := ea_next_upper ha' hp
  rw [hEq] at h₁ h₂ h₃
  apply (hv.2 m hm).not_ge
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro d
  have hdd := hd _ d.property
  have hsmall := ea_pair_small ha' (by omega : 2 ≤ d.val) hp h₁ h₂
    (ep_le_next hdd 0 x) (hle _ d.property) h₃
  push_cast at hsmall
  exact hsmall

end EAFarSlack

section EUModel
open Finset Filter

def euModel (D : Finset ℕ) (B : ℕ) (δ : ℝ) : Prop :=
  ∀ y : ℕ, 1 < y → y ≤ B → ¬(y=3 ∧ D={3,4,7}) →
    (1+δ)*((y:ℝ)+1)+δ ≤ (1-δ)*eaTotal D y

lemma eu_extra {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ y : ℕ, 1 < y → ¬(y=3 ∧ D={3,4,7}) →
      (y:ℝ)+1+γ ≤ eaTotal D y := by
  rcases hs.eq_or_lt with he|hl
  · refine ⟨1,by norm_num,le_rfl,?_⟩
    intro y hy hn
    have hh := (ep_T_extra D hd he y hy).resolve_right hn
    have hu : (y:ℝ)+1 ≤ eaSum D 0 y := by exact_mod_cast hh
    rw [ea_total_zero hd,ea_sigma,←he,Rat.cast_one]
    linarith
  have hh : 1 < eaSigma D := by
    rw [ea_sigma]
    exact_mod_cast hl
  refine ⟨min 1 (eaSigma D-1),lt_min (by norm_num) (by linarith),min_le_left _ _,?_⟩
  intro y hy _
  have hpre : (y:ℝ)*eaSigma D ≤ eaTotal D y := by
    unfold eaSigma eaTotal
    rw [mul_sum]
    apply sum_le_sum
    intro d h
    have h' : (3:ℝ) ≤ d := by exact_mod_cast hd _ h
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ep_le_next (hd d h) 0 y)
      (inv_nonneg.mpr (by linarith))
  rw [ea_total_zero hd] at hpre ⊢
  have hy' : (1:ℝ) < y := by exact_mod_cast hy
  have hnat : y ≤ eaSum D 0 y := by
    by_contra! h
    have ht : (eaSum D 0 y:ℝ)+1 ≤ y := by exact_mod_cast h
    linarith only [hpre,ht,mul_pos (sub_pos.mpr hh) (sub_pos.mpr hy')]
  have hr : (y:ℝ) ≤ eaSum D 0 y := by exact_mod_cast hnat
  linarith only [hr,min_le_right (1:ℝ) (eaSigma D-1)]

lemma eu_small_delta {a : ℕ} (ha : 2 ≤ a) {R M : ℝ} (hR : 0 < R) (hM : 0 < M) :
    ∃ H : ℕ, 0 < R/(a:ℝ)^H ∧ R/(a:ℝ)^H ≤ M := by
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  obtain ⟨H,h⟩ := pow_unbounded_of_one_lt (R/M) ha'
  refine ⟨H,by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact ((div_lt_iff₀ hM).mp h).le

lemma eu_model_exists {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hg : D.gcd id = 1)
    {a : ℕ} (ha : 2 ≤ a) {R M : ℝ} (hR : 0 < R) (hM : 0 < M) :
    ∃ H : ℕ, 0 < R/(a:ℝ)^H ∧ R/(a:ℝ)^H ≤ M ∧ euModel D (a^H) (R/(a:ℝ)^H) := by
  obtain ⟨γ,hγ,hγ',hex⟩ := eu_extra hd hs
  obtain ⟨P,hP⟩ := exists_nat_gt (4*R+8)
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (ep_slack D 0 hd hs hg P)
  obtain ⟨H,hδ,hδ'⟩ := eu_small_delta ha hR
    (show 0 < min M (min (1/2) (γ/(8*((Y:ℝ)+1)))) by positivity)
  let δ := R/(a:ℝ)^H
  have hδ₁ : δ ≤ 1/2 := hδ'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₂ : δ*(8*((Y:ℝ)+1)) ≤ γ :=
    (le_div_iff₀ (by positivity)).mp (hδ'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨H,hδ,hδ'.trans (min_le_left _ _),?_⟩
  intro y hy hB hn
  change (1+δ)*((y:ℝ)+1)+δ ≤ (1-δ)*eaTotal D y
  by_cases h : Y ≤ y
  · have hh : (y:ℝ)+P ≤ eaTotal D y := by
      have hh' : (y:ℝ)+P ≤ eaSum D 0 y := by exact_mod_cast hY y h
      rw [ea_total_zero hd]
      have hs' : 1 ≤ eaSigma D := by rw [ea_sigma]; exact_mod_cast hs
      linarith
    have hyδ : δ*y ≤ R := by
      have ha' : 0 < a := by omega
      refine (mul_le_mul_of_nonneg_left (show (y:ℝ) ≤ (a:ℝ)^H by exact_mod_cast hB) hδ.le).trans ?_
      rw [div_mul_cancel₀ _ (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 1-δ))
    linarith only [hyδ,hδ₁,hP,mul_le_mul_of_nonneg_right hδ₁ (Nat.cast_nonneg (α:=ℝ) P)]
  · have hyδ : δ*y ≤ δ*Y :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (show y ≤ Y by omega)) hδ.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hex y hy hn) (by linarith : 0 ≤ 1-δ))
    linarith only [hδ.le,hδ₂,hyδ,mul_le_mul_of_nonneg_left hγ' hδ.le,
      mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) y)]

end EUModel

section EUCluster
open Finset

structure EUCluster (D : Finset ℕ) (k U : ℕ) (δ : ℝ) (q : ℕ → ℕ) : Prop where
  hd : ∀ d ∈ D, 3 ≤ d
  hU : 3 ≤ U
  hδ : 0 < δ
  hδ' : δ ≤ 1/10
  power : ∀ d ∈ D, ∃ i : ℕ, k ≤ i ∧ d^i = q d
  lo : ∀ d ∈ D, (1-δ)*U ≤ q d
  hi : ∀ d ∈ D, (q d:ℝ) ≤ (1+δ)*U

lemma eu_common {d e l m : ℕ} (_hd : 3 ≤ d) (he : 3 ≤ e) (hl : 0 < l)
    (hh : e^l = d^m) {i j : ℕ} (hi : e^i < 2*d^j) (hj : d^j < 2*e^i) : e^i = d^j := by
  obtain ⟨b,hbe,hbd⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hl.ne') hh
  have hb : 2 ≤ b := by
    have hne : m/l.gcd m ≠ 0 := by intro h; rw [h,pow_zero] at hbe; omega
    exact (Nat.one_lt_pow_iff hne).mp (by omega)
  rw [hbe,hbd,← pow_mul,← pow_mul] at hi hj ⊢
  rcases lt_trichotomy (m/l.gcd m*i) (l/l.gcd m*j) with h|h|h
  · have hh' := Nat.pow_le_pow_right (show 0 < b by omega) h
    rw [pow_succ'] at hh'
    exact False.elim (hj.not_ge ((Nat.mul_le_mul_right _ hb).trans hh'))
  · rw [h]
  · have hh' := Nat.pow_le_pow_right (show 0 < b by omega) h
    rw [pow_succ'] at hh'
    exact False.elim (hi.not_ge ((Nat.mul_le_mul_right _ hb).trans hh'))

section
variable {D : Finset ℕ} {k U : ℕ} {δ : ℝ} {q : ℕ → ℕ}

lemma eu_bounds (h : EUCluster D k U δ q) {d : ℕ} (hd : d ∈ D) :
    U ≤ 2*q d ∧ q d ≤ 2*U := by
  have hr := mul_le_mul_of_nonneg_right h.hδ' (Nat.cast_nonneg (α:=ℝ) U)
  have hlo : (U:ℝ) ≤ 2*q d := by linarith only [h.lo d hd,hr,Nat.cast_nonneg (α:=ℝ) U]
  have hhi : (q d:ℝ) ≤ 2*U := by linarith only [h.hi d hd,hr,Nat.cast_nonneg (α:=ℝ) U]
  exact ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩

lemma eu_rel (h : EUCluster D k U δ q) {e x : ℕ} (he : e ∈ D)
    (hx : (1-δ)*U ≤ x) : q e < 2*x := by
  have hp : (3:ℝ) ≤ U := by exact_mod_cast h.hU
  have hr := mul_le_mul_of_nonneg_right h.hδ' (Nat.cast_nonneg (α:=ℝ) U)
  have hh : (q e:ℝ) < 2*x := by linarith only [hx,hp,hr,h.hi e he]
  exact_mod_cast hh

lemma eu_compatible (h : EUCluster D k U δ q) {d : ℕ} (hd : d ∈ D)
    (e : ℕ) (he : e ∈ D) (l m : ℕ) (hl : 0 < l) (_hm : 0 < m) (hh : e^l = d^m) :
    ∃ j : ℕ, k ≤ j ∧ e^j = q d := by
  obtain ⟨i,hi,hi'⟩ := h.power e he
  obtain ⟨j,_,hj'⟩ := h.power d hd
  refine ⟨i,hi,?_⟩
  rw [← hj']
  exact eu_common (h.hd _ hd) (h.hd _ he) hl hh
    (by rw [hi',hj']; exact eu_rel h he (h.lo _ hd))
    (by rw [hi',hj']; exact eu_rel h hd (h.lo _ he))

lemma eu_factor (h : EUCluster D k U δ q) {d x : ℕ} (hd : d ∈ D)
    (hx : (1-δ)*U ≤ x) : ∃ t : ℕ, epNext d 0 x = q d*d^t := by
  obtain ⟨i,_,hi⟩ := h.power d hd
  have hd' := h.hd _ hd
  have hle : i ≤ Nat.clog d x := by
    by_contra! hlt
    have hu := Nat.pow_le_pow_right (show 0 < d by omega) hlt
    rw [pow_succ',hi] at hu
    have he := ep_le_next hd' 0 x
    rw [epNext,Nat.zero_max] at he
    exact (eu_rel h hd hx).not_ge ((Nat.mul_le_mul (by omega : 2 ≤ d) he).trans hu)
  exact ⟨Nat.clog d x-i,by rw [epNext,Nat.zero_max,←hi,←pow_add,Nat.add_sub_of_le hle]⟩

lemma eu_scaled (h : EUCluster D k U δ q) {x y : ℕ}
    (hx : (1-δ)*U ≤ x) (hy : ∀ t : ℕ, (x:ℝ) ≤ (1+δ)*U*t → y ≤ t) :
    (1-δ)*U*eaTotal D y ≤ eaTotal D x := by
  unfold eaTotal
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨t,ht⟩ := eu_factor h hd hx
  have hd' := h.hd d hd
  have hd3 : (3:ℝ) ≤ d := by exact_mod_cast hd'
  have he : x ≤ q d*d^t := ht ▸ ep_le_next hd' _ _
  have hlow : y ≤ d^t := by
    apply hy
    refine le_trans (b:=((q d:ℝ)*↑(d^t:ℕ))) (by exact_mod_cast he) ?_
    exact mul_le_mul_of_nonneg_right (h.hi _ hd) (by positivity)
  have hy' : epNext d 0 y ≤ d^t := by
    rw [epNext,Nat.zero_max]
    exact Nat.pow_le_pow_right (by omega) ((Nat.clog_le_iff_le_pow (by omega)).mpr hlow)
  rw [←mul_assoc,ht,Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (by linarith))
  exact mul_le_mul (h.lo _ hd) (by exact_mod_cast hy') (by positivity) (by positivity)

lemma eu_scale_at (h : EUCluster D k U δ q) {x B : ℕ} (hx : (1+δ)*U < (x:ℝ))
    (hx' : x ≤ U*B) :
    ∃ y : ℕ, 1 < y ∧ y ≤ B ∧ (x:ℝ) ≤ (1+δ)*U*y ∧
      (1-δ)*U*eaTotal D y ≤ eaTotal D x := by
  have hu : 0 < U := by have := h.hU; omega
  have hp : 0 < (1+δ)*U := mul_pos (by linarith [h.hδ]) (by positivity)
  let y := ⌈(x:ℝ)/((1+δ)*U)⌉₊
  have hy : ∀ t : ℕ, (x:ℝ) ≤ (1+δ)*U*t → y ≤ t := fun t ht =>
    Nat.ceil_le.mpr ((div_le_iff₀ hp).mpr (by rwa [mul_comm]))
  have hxx : (x:ℝ) ≤ (1+δ)*U*y := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h1 : 1 < y := by
    by_contra! hle
    have hv : (y:ℝ) ≤ 1 := by exact_mod_cast hle
    linarith only [hx,hxx,mul_le_mul_of_nonneg_left hv hp.le]
  have hb : y ≤ B := by
    apply hy
    refine le_trans (b:=(U:ℝ)*B) (by exact_mod_cast hx') ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_mul_of_one_le_left (by positivity) (by linarith [h.hδ])
  have hxl : (1-δ)*U ≤ (x:ℝ) := by
    linarith only [hx,mul_pos h.hδ (by positivity : 0 < (U:ℝ))]
  exact ⟨_,h1,hb,hxx,eu_scaled h hxl hy⟩

end
end EUCluster

section EULow
open Finset

noncomputable def euBase (D : Finset ℕ) (q : ℕ → ℕ) : ℝ :=
  ∑ d ∈ D, (q d:ℝ)*(d-1:ℝ)⁻¹

def euLow (D : Finset ℕ) (k U : ℕ) (δ τ : ℝ) (q : ℕ → ℕ) (d : ℕ) : Prop :=
  (∀ x : ℕ, q d ≤ x → (x:ℝ) ≤ (1+δ)*U →
    (x:ℝ) + (if q d < x then (q d:ℝ) else 0) + τ*U ≤ eaTotal D x) ∧
  ((∀ e ∈ D, ∀ j : ℕ, k ≤ j → e^j = q d → e=d) ∨
    2*(q d:ℝ)+τ*U ≤ eaTotal D (q d))

lemma eu_increase {D F : Finset ℕ} {x : ℕ} {q : ℕ → ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hF : F ⊆ D) (hlo : ∀ d ∈ D, q d ≤ epNext d 0 x)
    (hhi : ∀ d ∈ F, d*q d ≤ epNext d 0 x) :
    euBase D q + ∑ d ∈ F, (q d:ℝ) ≤ eaTotal D x := by
  have he : ∑ d ∈ F, (q d:ℝ) = ∑ d ∈ D, if d ∈ F then (q d:ℝ) else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hF]
  rw [euBase,eaTotal,he,←sum_add_distrib]
  apply sum_le_sum
  intro d h
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd _ h
  have hp : (0:ℝ) < d-1 := by linarith
  by_cases hh : d ∈ F
  · rw [ite_eq_left hh]
    have hle : (d:ℝ)*q d ≤ epNext d 0 x := by exact_mod_cast hhi d hh
    field_simp
    linarith
  rw [ite_eq_right hh,add_zero]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo _ h) (by positivity)

section
variable {D : Finset ℕ} {k U : ℕ} {δ τ : ℝ} {q : ℕ → ℕ}

lemma eu_raise (h : EUCluster D k U δ q) {x : ℕ} (hx : (1-δ)*U ≤ x)
    (F : Finset ℕ) (hF : F ⊆ D) (hsmall : ∀ d ∈ F, q d < x) :
    euBase D q + ∑ d ∈ F, (q d:ℝ) ≤ eaTotal D x := by
  apply eu_increase h.hd hF
  · intro d hd
    obtain ⟨t,ht⟩ := eu_factor h hd hx
    rw [ht]
    exact Nat.le_mul_of_pos_right _ (pow_pos (by have := h.hd _ hd; omega) _)
  · intro d hd
    obtain ⟨t,ht⟩ := eu_factor h (hF hd) hx
    have hu := (hsmall _ hd).trans_le (ep_le_next (h.hd _ (hF hd)) 0 x)
    rw [ht] at hu ⊢
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by intro he; simp [he] at hu) _)

lemma eu_jump (hd : ∀ d ∈ D, 3 ≤ d) {x y d : ℕ} (hdD : d ∈ D)
    (hxy : epNext d 0 x < y) : eaTotal D x + epNext d 0 x ≤ eaTotal D y := by
  let q := fun b => epNext b 0 x
  have hle := (ep_le_next (hd d hdD) 0 x).trans hxy.le
  have hh : euBase D q + ∑ b ∈ ({d}:Finset ℕ), (q b:ℝ) ≤ eaTotal D y := by
    refine eu_increase hd (singleton_subset_iff.mpr hdD) ?_ ?_
    · intro b hb
      exact Nat.pow_le_pow_right (by have := hd _ hb; omega)
        (max_le_max le_rfl (Nat.clog_mono_right b hle))
    · intro b hb
      obtain rfl := mem_singleton.mp hb
      simp only [q,epNext,Nat.zero_max,←pow_succ'] at hxy ⊢
      exact Nat.pow_le_pow_right (by have := hd _ hdD; omega)
        ((Nat.lt_clog_iff_pow_lt (by have := hd _ hdD; omega)).mpr hxy)
  rw [sum_singleton] at hh
  exact hh

lemma eu_next_eq {x d i : ℕ} (hd : 3 ≤ d) (he : d^i = x) : epNext d 0 x = x := by
  apply le_antisymm _ (ep_le_next hd _ _)
  rw [← he,epNext,Nat.zero_max]
  exact Nat.pow_le_pow_right (by omega) ((Nat.clog_le_iff_le_pow (by omega)).mpr le_rfl)

lemma eu_base_lower (h : EUCluster D k U δ q) (hs : 1 ≤ eaSigma D) :
    (1-δ)*U ≤ euBase D q := by
  have h0 : 0 ≤ (1-δ)*U := mul_nonneg (by linarith [h.hδ']) (by positivity)
  refine (le_mul_of_one_le_right h0 hs).trans ?_
  rw [eaSigma,euBase,mul_sum]
  apply sum_le_sum
  intro d hd
  have h' : (3:ℝ) ≤ d := by exact_mod_cast h.hd _ hd
  exact mul_le_mul_of_nonneg_right (h.lo _ hd) (inv_nonneg.mpr (by linarith))

lemma eu_low_two (h : EUCluster D k U δ q) (hs : 1 ≤ eaSigma D)
    (ht : τ ≤ δ) {d e f : ℕ} (hd : d ∈ D) (he : e ∈ D) (hf : f ∈ D)
    (hef : e ≠ f) (hed : q e < q d) (hfd : q f < q d) : euLow D k U δ τ q d := by
  have hδ := mul_le_mul_of_nonneg_right h.hδ' (Nat.cast_nonneg (α:=ℝ) U)
  have ht' := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) U)
  have hx (x : ℕ) (hxd : q d ≤ x) : 2*((1+δ)*U)+τ*U ≤ eaTotal D x := by
    have hle := (h.lo _ hd).trans (show (q d:ℝ) ≤ x by exact_mod_cast hxd)
    have hh := eu_raise h hle {e,f}
      (insert_subset he (singleton_subset_iff.mpr hf))
      (by intro b hb; simp only [mem_insert,mem_singleton] at hb; rcases hb with rfl|rfl <;> omega)
    rw [sum_insert (by simpa using hef),sum_singleton] at hh
    linarith only [hh,hδ,ht',eu_base_lower h hs,h.lo e he,h.lo f hf]
  constructor
  · intro x hxd hhi
    split <;> linarith only [hx x hxd,hhi,h.hi d hd,h.hδ, Nat.cast_nonneg (α:=ℝ) U,
      mul_nonneg h.hδ.le (Nat.cast_nonneg (α:=ℝ) U)]
  · exact Or.inr (by linarith only [hx (q d) le_rfl,h.hi d hd])

end
end EULow

section EUTransfer
open Finset

def euSpecial (D : Finset ℕ) (U : ℕ) (q : ℕ → ℕ) (d : ℕ) (τ : ℝ) : Prop :=
  D = {3,4,7} → q 3 = U ∧
    3*(U:ℝ) + q d + τ*U ≤ euBase D q + q 3 + q 4 + q 7

section
variable {D : Finset ℕ} {k U B : ℕ} {δ τ : ℝ} {q : ℕ → ℕ} {d : ℕ}

lemma eu_three (h : EUCluster D k U δ q) (hsp : euSpecial D U q d τ)
    (hD : D = {3,4,7}) {x : ℕ}
    (hx : (1+δ)*U < (x:ℝ)) (hx' : (x:ℝ) ≤ (1+δ)*U*(3:ℕ)) :
    (x:ℝ) + q d + τ*U ≤ eaTotal D x := by
  obtain ⟨h3,hs⟩ := hsp hD
  have hp : (3:ℝ) ≤ U := by exact_mod_cast h.hU
  have hδ := mul_le_mul_of_nonneg_right h.hδ' (Nat.cast_nonneg (α:=ℝ) U)
  have mall : (1+δ)*U < ((3*U:ℕ):ℝ) := by push_cast; linarith
  have hay (t : ℕ) (ht : (1+δ)*U < (t:ℝ)) :
      3*(U:ℝ)+q d+τ*U ≤ eaTotal D t := by
    have hl : (1-δ)*U ≤ (t:ℝ) := by
      linarith only [ht,mul_nonneg h.hδ.le (Nat.cast_nonneg (α:=ℝ) U)]
    have hh := eu_raise h hl {3,4,7} (subset_of_eq hD.symm) (by
      intro b hb
      exact_mod_cast (h.hi b (by rwa [hD])).trans_lt ht)
    norm_num at hh
    linarith only [hs,hh]
  by_cases hle : x ≤ 3*U
  · have hx₀ : (x:ℝ) ≤ 3*U := by exact_mod_cast hle
    linarith only [hay x hx,hx₀]
  have hmem : 3 ∈ D := by rw [hD]; simp
  obtain ⟨i,_,hi⟩ := h.power 3 hmem
  have he : epNext 3 0 (3*U) = 3*U := eu_next_eq (by decide)
    (show 3^(i+1) = 3*U by rw [pow_succ',hi,h3])
  have hj := eu_jump h.hd hmem (show epNext 3 0 (3*U) < x by omega)
  rw [he] at hj
  push_cast at hj hx'
  linarith only [hay (3*U) mall,hj,hx',hδ,hp]

lemma eu_total (h : EUCluster D k U δ q) (ht : τ ≤ δ)
    (hm : euModel D B δ) (hf : ∀ x : ℕ, U*B ≤ x → (x:ℝ) + 4*U ≤ eaTotal D x)
    (hd : d ∈ D) (hl : euLow D k U δ τ q d) (hsp : euSpecial D U q d τ)
    (x : ℕ) (hx : q d ≤ x) :
    (x:ℝ) + (if q d < x then (q d:ℝ) else 0) + τ*U ≤ eaTotal D x := by
  rcases le_or_gt (x:ℝ) ((1+δ)*U) with hxl|hxl
  · exact hl.1 x hx hxl
  have hx' : q d < x := by exact_mod_cast (h.hi _ hd).trans_lt hxl
  rw [ite_eq_left hx']
  have ht' := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) U)
  rcases le_total (U*B) x with hxh|hxh
  · linarith only [hf x hxh,h.hi _ hd,ht',
      mul_le_mul_of_nonneg_right h.hδ' (Nat.cast_nonneg (α:=ℝ) U),Nat.cast_nonneg (α:=ℝ) U]
  obtain ⟨y,hy,hy',hxy,htot⟩ := eu_scale_at h hxl hxh
  by_cases hbad : y=3 ∧ D={3,4,7}
  · rw [hbad.1] at hxy
    exact eu_three h hsp hbad.2 hxl hxy
  have hh := mul_le_mul_of_nonneg_left (hm y hy hy' hbad) (Nat.cast_nonneg (α:=ℝ) U)
  linarith only [ht',h.hi _ hd,hxy,htot,hh]

lemma eu_from_total (hd : ∀ d ∈ D, 3 ≤ d) {L : ℕ}
    (hL : (2:ℝ) ≤ L*τ) (hb : 2*eaBias D k ≤ τ*U)
    {x y : ℕ} (ht : (y:ℝ)+τ*U ≤ eaTotal D x) :
    L*y+U ≤ L*eaSum D k x := by
  have hh : (2:ℝ)*y+τ*U ≤ 2*eaSum D k x := by linarith only [hb,ht,ea_total_sum hd k x]
  have hh' : (L:ℝ)*y+U ≤ L*(eaSum D k x:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) L),
      mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) U)]
  exact_mod_cast hh'

lemma eu_usable (h : EUCluster D k U δ q) (ht : τ ≤ δ)
    (hm : euModel D B δ) (hf : ∀ x : ℕ, U*B ≤ x → (x:ℝ) + 4*U ≤ eaTotal D x)
    (hd : d ∈ D) (hl : euLow D k U δ τ q d) (hsp : euSpecial D U q d τ)
    {L : ℕ} (hL : (2:ℝ) ≤ L*τ) (hb : 2*eaBias D k ≤ τ*U) :
    eaUsable D k L U := by
  obtain ⟨i,hi,he⟩ := h.power d hd
  refine ⟨d,hd,i,hi,?_⟩
  rw [he]
  refine ⟨(eu_bounds h hd).1,(eu_bounds h hd).2,?_,?_,eu_compatible h hd⟩
  · intro x hx
    apply eu_from_total h.hd hL hb
    simpa using eu_total h ht hm hf hd hl hsp x hx
  · exact hl.2.imp_right fun hh => eu_from_total h.hd hL hb (by push_cast; exact hh)

end
end EUTransfer

section EUAxis
open Finset

section
variable {k U : ℕ} {δ τ : ℝ} {q : ℕ → ℕ} {d : ℕ}

lemma eu_unique_347 (h : EUCluster {3,4,7} k U δ q) (hd : d ∈ ({3,4,7}:Finset ℕ)) :
    ∀ e ∈ ({3,4,7}:Finset ℕ), ∀ j : ℕ, k ≤ j → e^j = q d → e=d := by
  intro e he j _ hj
  by_contra hne
  have hc : Nat.Coprime e d := by
    simp only [mem_insert,mem_singleton] at he hd
    rcases he with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> first | contradiction | decide
  obtain ⟨i,_,hi⟩ := h.power d hd
  have h1 := (hc.pow_left j).pow_right i
  rw [Nat.Coprime,hj,hi,Nat.gcd_self] at h1
  have := (eu_bounds h hd).1
  have := h.hU
  omega

lemma eu_347_pre (h : EUCluster {3,4,7} k U δ q) (ht : τ ≤ δ)
    (hd : d ∈ ({3,4,7}:Finset ℕ))
    (hpre : ∃ e ∈ ({3,4,7}:Finset ℕ), q e < q d) :
    euLow {3,4,7} k U δ τ q d := by
  refine ⟨?_,Or.inl (eu_unique_347 h hd)⟩
  intro x hxd hhi
  obtain ⟨e,he,hed⟩ := hpre
  have hδ := mul_le_mul_of_nonneg_right h.hδ' (Nat.cast_nonneg (α:=ℝ) U)
  have ht' := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) U)
  have hu := (h.lo _ hd).trans (show (q d:ℝ) ≤ x by exact_mod_cast hxd)
  have hs : 1 ≤ eaSigma {3,4,7} := by norm_num [eaSigma]
  have hb := eu_base_lower h hs
  split
  next hxx =>
    have hne : e ≠ d := by rintro rfl; omega
    have hh := eu_raise h hu {e,d} (insert_subset he (singleton_subset_iff.mpr hd))
      (by intro b h; simp only [mem_insert,mem_singleton] at h; rcases h with rfl|rfl <;> omega)
    rw [sum_insert (by simpa using hne),sum_singleton] at hh
    linarith only [hh,hb,hδ,ht',hhi,h.lo _ he]
  next =>
    have hh := eu_raise h hu {e} (singleton_subset_iff.mpr he)
      (by intro b h; obtain rfl := mem_singleton.mp h; omega)
    rw [sum_singleton] at hh
    linarith only [hh,hb,hδ,ht',hhi,h.lo _ he]

lemma eu_347_first (h : EUCluster {3,4,7} k U δ q)
    (h3 : q 3 = U) (h7 : q 7 < U)
    (hb : (U:ℝ)+τ*U ≤ euBase {3,4,7} q) :
    euLow {3,4,7} k U δ τ q 7 := by
  have h7' : 7 ∈ ({3,4,7}:Finset ℕ) := by simp
  refine ⟨?_,Or.inl (eu_unique_347 h h7')⟩
  intro x hxd hhi
  have hδ := mul_le_mul_of_nonneg_right h.hδ' (Nat.cast_nonneg (α:=ℝ) U)
  have hu := (h.lo _ h7').trans (show (q 7:ℝ) ≤ x by exact_mod_cast hxd)
  rcases le_or_gt x U with hxu|hxu
  · have hx : (x:ℝ) ≤ U := by exact_mod_cast hxu
    split
    next hxx =>
      have hh := eu_raise h hu {7} (singleton_subset_iff.mpr h7') (by simpa)
      rw [sum_singleton] at hh
      linarith only [hh,hb,hx]
    next =>
      have hh := eu_raise h hu ∅ (empty_subset _) (by simp)
      rw [sum_empty] at hh
      linarith only [hh,hb,hx]
  · rw [ite_eq_left (h7.trans hxu)]
    have hh := eu_raise h hu {7,3} (by decide)
      (by intro b hm; simp only [mem_insert,mem_singleton] at hm;
          rcases hm with rfl|rfl <;> omega)
    norm_num at hh
    rw [h3] at hh
    linarith only [hh,hb,hδ,hhi,Nat.cast_nonneg (α:=ℝ) U]

lemma eu_347_special (h3 : q 3 = U)
    (h : 8*((q 4:ℝ)-U)+7*((q 7:ℝ)-U) ≥ 6*((q d:ℝ)-U+τ*U)) :
    euSpecial {3,4,7} U q d τ := by
  refine fun _ => ⟨h3,?_⟩
  norm_num [euBase,h3]
  linarith only [h]

end
end EUAxis

section EUOrientation
open Finset

def euWell (D : Finset ℕ) (a : ℕ) (τ : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ (k U : ℕ) (δ : ℝ) (q : ℕ → ℕ), EUCluster D k U δ q → τ ≤ δ → q a = U →
    (∀ d ∈ D, |(q d:ℝ)-U-s d*U| ≤ τ*U) →
      ∃ d ∈ D, euLow D k U δ τ q d ∧ euSpecial D U q d τ

def euSide (x y τ : ℝ) : Prop :=
  (10*τ ≤ x ∧ 30*τ ≤ 2*x+7*y) ∨
  (10*τ ≤ y ∧ 30*τ ≤ 8*x+y) ∨
  ((x ≤ -(10*τ) ∨ y ≤ -(10*τ)) ∧ 30*τ ≤ 8*x+7*y) ∨
  (10*τ ≤ x ∧ y ≤ -(10*τ) ∧ 30*τ ≤ 8*x+y ∧ 30*τ ≤ 2*x+y)

lemma eu_side_positive {x y τ : ℝ} (ht : 0 < τ)
    (h : 1000*τ ≤ x ∨ 1000*τ ≤ y) : euSide x y τ ∨ euSide (-x) (-y) τ := by
  rcases h with hx|hy
  · by_cases h₁ : 30*τ ≤ 2*x+7*y
    · exact Or.inl (Or.inl ⟨by linarith,h₁⟩)
    have hneg : y ≤ -(10*τ) := by linarith
    by_cases h₂ : 30*τ ≤ 8*x+7*y
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨Or.inr hneg,h₂⟩)))
    by_cases h₃ : 30*τ ≤ 8*(-x)+7*(-y)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl (by linarith),h₃⟩)))
    exact Or.inl (Or.inr (Or.inr (Or.inr ⟨by linarith,hneg,by linarith,by linarith⟩)))
  · by_cases h₁ : 30*τ ≤ 8*x+y
    · exact Or.inl (Or.inr (Or.inl ⟨by linarith,h₁⟩))
    have hneg : x ≤ -(10*τ) := by linarith
    by_cases h₂ : 30*τ ≤ 8*x+7*y
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨Or.inl hneg,h₂⟩)))
    by_cases h₃ : 30*τ ≤ 8*(-x)+7*(-y)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (by linarith),h₃⟩)))
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith,by linarith,by linarith,by linarith⟩)))

lemma eu_side {x y τ : ℝ} (ht : 0 < τ)
    (h : 1000*τ ≤ |x| ∨ 1000*τ ≤ |y|) : euSide x y τ ∨ euSide (-x) (-y) τ := by
  by_cases hh : 1000*τ ≤ x ∨ 1000*τ ≤ y
  · exact eu_side_positive ht hh
  have hn : 1000*τ ≤ -x ∨ 1000*τ ≤ -y := by
    push Not at hh
    rcases h with h|h
    · left; rcases le_abs.mp h with h|h <;> linarith
    · right; rcases le_abs.mp h with h|h <;> linarith
  simpa using (eu_side_positive ht hn).symm

lemma eu_side_mul {x y τ t : ℝ} (h : euSide x y τ) (hp : 0 ≤ t) :
    euSide (x*t) (y*t) (τ*t) := by
  have hh {x y : ℝ} (hle : x ≤ y) := mul_le_mul_of_nonneg_right hle hp
  rcases h with ⟨hx,hxy⟩|⟨hy,hxy⟩|⟨hx|hy,hxy⟩|⟨hx,hy,hxy,hxy'⟩
  · exact Or.inl ⟨by linarith only [hh hx],by linarith only [hh hxy]⟩
  · exact Or.inr (Or.inl ⟨by linarith only [hh hy],by linarith only [hh hxy]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inl (by linarith only [hh hx]),by linarith only [hh hxy]⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (by linarith only [hh hy]),by linarith only [hh hxy]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by linarith only [hh hx],by linarith only [hh hy],
      by linarith only [hh hxy],by linarith only [hh hxy']⟩))

lemma eu_side_well {s : ℕ → ℝ} {τ : ℝ} (ht : 0 < τ)
    (h : euSide (s 4) (s 7) τ) : euWell {3,4,7} 3 τ s := by
  intro k U δ q hc ht' h3 hq
  have hu : (0:ℝ) < U := by exact_mod_cast (show 0 < U by have := hc.hU; omega)
  have htu := mul_pos ht hu
  have h3' : 3 ∈ ({3,4,7}:Finset ℕ) := by simp
  have h4' : 4 ∈ ({3,4,7}:Finset ℕ) := by simp
  have h7' : 7 ∈ ({3,4,7}:Finset ℕ) := by simp
  obtain ⟨hxl,hxr⟩ := abs_le.mp (hq 4 h4')
  obtain ⟨hyl,hyr⟩ := abs_le.mp (hq 7 h7')
  rcases eu_side_mul h hu.le with ⟨hx,hxy⟩|⟨hy,hxy⟩|⟨hn,hxy⟩|⟨_,hy,hxy,hxy'⟩
  · refine ⟨4,h4',eu_347_pre hc ht' h4' ⟨3,h3',?_⟩,eu_347_special h3 ?_⟩
    · rw [h3]
      exact_mod_cast (show (U:ℝ) < q 4 by linarith only [hxl,hx,htu])
    · linarith only [hxy,hxl,hyl,htu]
  · refine ⟨7,h7',eu_347_pre hc ht' h7' ⟨3,h3',?_⟩,eu_347_special h3 ?_⟩
    · rw [h3]
      exact_mod_cast (show (U:ℝ) < q 7 by linarith only [hyl,hy,htu])
    · linarith only [hxy,hxl,hyl,htu]
  · refine ⟨3,h3',eu_347_pre hc ht' h3' ?_,eu_347_special h3 ?_⟩
    · rw [h3]
      rcases hn with hx|hy
      · exact ⟨4,h4',by exact_mod_cast (show (q 4:ℝ) < U by linarith only [hxr,hx,htu])⟩
      · exact ⟨7,h7',by exact_mod_cast (show (q 7:ℝ) < U by linarith only [hyr,hy,htu])⟩
    · rw [h3]
      linarith only [hxy,hxl,hyl,htu]
  · refine ⟨7,h7',eu_347_first hc h3 ?_ ?_,eu_347_special h3 ?_⟩
    · exact_mod_cast (show (q 7:ℝ) < U by linarith only [hyr,hy,htu])
    · norm_num [euBase,h3]
      linarith only [hxy',hxl,hyl,htu]
    · linarith only [hxy,hxl,hyl,htu]

end EUOrientation

section EUGeneral
open Finset

lemma eu_third {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ eaSigma D)
    {a b : ℕ} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) :
    ∃ c ∈ D, c ≠ a ∧ c ≠ b := by
  by_contra! h
  have he : D = {a,b} := by
    refine Subset.antisymm ?_ (insert_subset ha (singleton_subset_iff.mpr hb))
    intro d hh
    by_cases hda : d = a
    · simp [hda]
    · simp [h _ hh hda]
  have h₁ := hd _ ha
  have h₂ := hd _ hb
  have half (t : ℕ) (ht : 3 ≤ t) : (t-1:ℝ)⁻¹ ≤ 1/2 := by
    have h' : (3:ℝ) ≤ t := by exact_mod_cast ht
    rw [inv_eq_one_div,div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have less (t : ℕ) (ht : 4 ≤ t) : (t-1:ℝ)⁻¹ < 1/2 := by
    have h' : (4:ℝ) ≤ t := by exact_mod_cast ht
    rw [inv_eq_one_div,div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  rw [he,eaSigma,sum_insert (by simpa using hab),sum_singleton] at hs
  rcases (show 4 ≤ a ∨ 4 ≤ b by omega) with hh|hh
  · linarith only [less _ hh,half _ h₂,hs]
  · linarith only [less _ hh,half _ h₁,hs]

lemma eu_well_two {D : Finset ℕ} (hD : D ≠ {3,4,7}) (hs : 1 ≤ eaSigma D)
    {τ : ℝ} (ht : 0 < τ) (a : ℕ) {s : ℕ → ℝ} {d e f : ℕ}
    (hd : d ∈ D) (he : e ∈ D) (hf : f ∈ D)
    (hef : e ≠ f) (hed : s e + 3*τ ≤ s d) (hfd : s f + 3*τ ≤ s d) :
    euWell D a τ s := by
  intro k U δ q h ht' _ hq
  have hu : (0:ℝ) < U := by exact_mod_cast (show 0 < U by have := h.hU; omega)
  have hlo (t : ℕ) (hmem : t ∈ D) (hs' : s t + 3*τ ≤ s d) : q t < q d := by
    have hh := mul_le_mul_of_nonneg_right hs' hu.le
    have hq' := (abs_le.mp (hq _ hmem)).2
    have hq'' := (abs_le.mp (hq _ hd)).1
    exact_mod_cast (show (q t:ℝ) < q d by linarith only [hq',hq'',hh,mul_pos ht hu])
  exact ⟨d,hd,eu_low_two h hs ht' hd he hf hef (hlo _ he hed) (hlo _ hf hfd),
    fun he => False.elim (hD he)⟩

lemma eu_well_general {D : Finset ℕ} (hD : D ≠ {3,4,7}) (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 ≤ eaSigma D) {τ : ℝ} (ht : 0 < τ) {s : ℕ → ℝ}
    {a b : ℕ} (ha : a ∈ D) (hb : b ∈ D) (ha' : s a = 0)
    (hb' : 1000*τ ≤ |s b|) :
    euWell D a τ s ∨ euWell D a τ (-s) := by
  have hab : a ≠ b := by
    rintro rfl
    rw [ha',abs_zero] at hb'
    linarith
  obtain ⟨c,hc,hca,hcb⟩ := eu_third hd hs ha hb hab
  rcases le_abs.mp hb' with h|h
  · by_cases hle : s c + 3*τ ≤ s b
    · exact Or.inl (eu_well_two hD hs ht a hb ha hc hca.symm (by linarith) hle)
    exact Or.inr (eu_well_two hD hs ht a ha hb hc hcb.symm
      (by simp only [Pi.neg_apply]; linarith) (by simp only [Pi.neg_apply]; linarith))
  · by_cases hle : s c + 3*τ ≤ s a
    · exact Or.inl (eu_well_two hD hs ht a ha hb hc hcb.symm (by linarith) hle)
    exact Or.inr (eu_well_two hD hs ht a hb ha hc hca.symm
      (by simp only [Pi.neg_apply]; linarith) (by simp only [Pi.neg_apply]; linarith))

lemma eu_choose_orientation {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 ≤ eaSigma D) {τ : ℝ} (ht : 0 < τ) {s : ℕ → ℝ}
    {a : ℕ} (ha : a ∈ D) (hD : D = {3,4,7} → a = 3)
    (ha' : s a = 0) (h : ∃ b ∈ D, 1000*τ ≤ |s b|) :
    euWell D a τ s ∨ euWell D a τ (-s) := by
  obtain ⟨b,hb,hb'⟩ := h
  by_cases hh : D = {3,4,7}
  · obtain rfl := hD hh
    subst D
    have he : 1000*τ ≤ |s 4| ∨ 1000*τ ≤ |s 7| := by
      simp only [mem_insert,mem_singleton] at hb
      rcases hb with rfl|rfl|rfl
      · rw [ha',abs_zero] at hb'; linarith
      · exact Or.inl hb'
      · exact Or.inr hb'
    exact (eu_side ht he).imp (eu_side_well ht) (eu_side_well ht)
  exact eu_well_general hh hd hs ht ha hb ha' hb'

end EUGeneral

section EULinear
open Real

structure EUParams (M δ τ ε : ℝ) : Prop where
  hm : 1 ≤ M
  hd : 0 < δ
  hd' : δ ≤ 1/10
  ht : 0 < τ
  ht' : τ ≤ δ
  he : 0 < ε
  he' : ε ≤ 1
  small : 6000*τ+2*ε ≤ 1/8
  center : M*(6000*τ+2*ε) ≤ δ/4
  variation : M*(2*ε) ≤ τ/2
  residue : δ^2 ≤ τ/2

lemma eu_params {M δ ε : ℝ} (hm : 1 ≤ M) (hd : 0 < δ) (hd' : δ ≤ 1/10)
    (hd'' : δ ≤ 1/(100000*M^2)) (h : δ = 100000*M^2*ε) :
    EUParams M δ (4*M*ε) ε := by
  have hm' : 0 < M := by linarith
  have he : 0 < ε := pos_of_mul_pos_right (by rw [← h]; exact hd)
    (by positivity : 0 ≤ 100000*M^2)
  have hlo : M*ε ≤ M^2*ε := by
    exact mul_le_mul_of_nonneg_right (by nlinarith) he.le
  have hlo' : ε ≤ M*ε := le_mul_of_one_le_left he.le hm
  have ht : 0 < 4*M*ε := by positivity
  have hc : M*(6000*(4*M*ε)+2*ε) ≤ δ/4 := by linarith only [h,hlo,hlo',he]
  refine ⟨hm,hd,hd',ht,by linarith only [h,hlo,hlo',he],
    he,by linarith only [h,hlo,hlo',he,hd'],?_,hc,by linarith,?_⟩
  · have hh := le_mul_of_one_le_left (show 0 ≤ 6000*(4*M*ε)+2*ε by positivity) hm
    linarith only [hh,hc,hd']
  · have hu := (le_div_iff₀ (by positivity)).mp hd''
    linarith only [mul_le_mul_of_nonneg_right hu he.le,
      congrArg (· * δ) h,hlo',he]

lemma eu_linear {M δ τ ε P U V s : ℝ} (h : EUParams M δ τ ε) (hp : 0 < P) (hu : 0 < U)
    (hv : V = log P - log U) (hv' : |V| ≤ δ/4) (hs : |V-s| ≤ τ/2) :
    (1-δ)*U ≤ P ∧ P ≤ (1+δ)*U ∧ |P-U-s*U| ≤ τ*U := by
  have hh : P-U ≤ P*V := by rw [hv]; exact ea_log_dist hp hu
  have hh' : U*V ≤ P-U := by rw [hv]; linarith only [ea_log_dist hu hp]
  obtain ⟨hvl,hvr⟩ := abs_le.mp hv'
  have h2 : P ≤ 2*U := by
    linarith only [hh,hp,mul_le_mul_of_nonneg_left (show V ≤ 1/2 by linarith [h.hd']) hp.le]
  have hdu := mul_pos h.hd hu
  have hl : (1-δ)*U ≤ P := by
    linarith only [hh',mul_le_mul_of_nonneg_left hvl hu.le,hdu]
  have hr : P ≤ (1+δ)*U := by
    have hh'' := mul_le_mul_of_nonneg_left hvr hp.le
    linarith only [hh,hh'',mul_le_mul_of_nonneg_right h2 h.hd.le,hdu]
  refine ⟨hl,hr,?_⟩
  have ht : (P-U)*V ≤ τ/2*U := by
    have hdpu : |P-U| ≤ δ*U := abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul hdpu (hv'.trans (by linarith [h.hd] : δ/4 ≤ δ))
      (abs_nonneg _) hdu.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h.residue hu.le]
  obtain ⟨hsl,hsr⟩ := abs_le.mp hs
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [hh',mul_le_mul_of_nonneg_right hsl hu.le,mul_pos h.ht hu]
  · linarith only [hh,ht,mul_le_mul_of_nonneg_right hsr hu.le]

end EULinear

section EUChoose
open Real

noncomputable def euSigns (r : ℕ → ℝ) (d : ℕ) : ℝ := -(log d * r d)

lemma eu_log_lower {d : ℕ} (hd : 2 ≤ d) : 1 ≤ 2*log d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hh := ea_log_dist (show (0:ℝ) < d by linarith) (show (0:ℝ) < 1 by norm_num)
  rw [log_one] at hh
  by_contra! h
  linarith only [hh,hd',mul_lt_mul_of_pos_left h (show (0:ℝ) < d by linarith)]

lemma eu_represent {x r : ℝ} (hx : 0 ≤ x) (hr : |r| ≤ 1/8)
    (he : (x:UnitAddCircle) = (r:UnitAddCircle)) :
    ∃ j : ℕ, (j:ℝ) = x-r := by
  obtain ⟨i,hi⟩ := (AddCircle.coe_eq_zero_iff 1).mp
    (show ((x-r:ℝ):UnitAddCircle) = 0 by rw [AddCircle.coe_sub,he,sub_self])
  have hi' : x-r = (i:ℝ) := by simpa [zsmul_eq_mul] using hi.symm
  have hi0 : 0 ≤ i := by
    by_contra! h
    have hh : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    linarith [(abs_le.mp hr).2]
  exact ⟨i.toNat,by rw [hi']; exact_mod_cast Int.toNat_of_nonneg hi0⟩

lemma eu_choose_power {M δ τ ε : ℝ} (h : EUParams M δ τ ε)
    {a d n : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (hd' : (d:ℝ) ≤ M)
    {r : ℕ → ℝ} (hr : |r d| ≤ 6000*τ)
    (hr' : ‖n • eaRay a d - (r d:UnitAddCircle)‖ ≤ 2*ε) :
    ∃ j : ℕ, (1-δ)*(a:ℝ)^n ≤ (d:ℝ)^j ∧ (d:ℝ)^j ≤ (1+δ)*(a:ℝ)^n ∧
       |(d:ℝ)^j-(a:ℝ)^n-euSigns r d*(a:ℝ)^n| ≤ τ*(a:ℝ)^n := by
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have hd2 : (1:ℝ) < d := by exact_mod_cast hd
  have hlog := log_pos hd2
  have hlog' : log d ≤ M := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < d by linarith)]
  obtain ⟨w,hw,hw'⟩ := ea_lift (n • eaRay a d - (r d:UnitAddCircle))
  have hw0 := hw'.le.trans hr'
  have hu := (abs_add_le (r d) w).trans (add_le_add hr hw0)
  let x := (n:ℝ)*(log a / log d)
  have hx : 0 ≤ x := mul_nonneg (by positivity) (div_nonneg (log_pos ha').le hlog.le)
  have he : (x:UnitAddCircle) = ((r d+w:ℝ):UnitAddCircle) := by
    rw [AddCircle.coe_add,hw,add_comm,sub_add_cancel,eaRay,← AddCircle.coe_nsmul,nsmul_eq_mul]
  obtain ⟨j,hj⟩ := eu_represent hx (hu.trans h.small) he
  let V := -(log d * (r d+w))
  have hv : V = log ((d:ℝ)^j) - log ((a:ℝ)^n) := by
    rw [log_pow,log_pow,hj]
    unfold V x
    field_simp
    ring
  have hv' : |V| ≤ δ/4 := by
    unfold V
    rw [abs_neg,abs_mul,abs_of_pos hlog]
    exact (mul_le_mul hlog' hu (abs_nonneg _) (hlog.le.trans hlog')).trans h.center
  have hs : |V-euSigns r d| ≤ τ/2 := by
    rw [show V-euSigns r d = -(log d*w) by unfold V euSigns; ring,
      abs_neg,abs_mul,abs_of_pos hlog]
    exact (mul_le_mul hlog' hw0 (abs_nonneg _) (hlog.le.trans hlog')).trans h.variation
  exact ⟨j,eu_linear h (by positivity) (by positivity) hv hv' hs⟩

end EUChoose

section EUCenter
open Real

lemma eu_rotation_nonperiodic {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) (hg : D.gcd id = 1)
    {a : ℕ} (ha : 2 ≤ a) : ∀ k : ℕ, 0 < k → k • eaRotation D a ≠ 0 := by
  obtain ⟨d,h,hind⟩ := ea_independent hg ha
  have hd' : 2 ≤ d := by have := hd _ h; omega
  intro k hk he
  exact ea_not_torsion ha hd' hind k hk (congrFun he ⟨d,h⟩)

lemma eu_rotation_zero {a : ℕ} (ha : 2 ≤ a) : eaRay a a = 0 := by
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  rw [eaRay,div_self (log_pos ha').ne']
  simp

lemma eu_center {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ eaSigma D)
    (hg : D.gcd id = 1) {a : ℕ} (ha : a ∈ D) (hD : D = {3,4,7} → a = 3)
    {M δ τ ε : ℝ} (h : EUParams M δ τ ε) :
    ∃ (z : ℕ) (r : ℕ → ℝ), euWell D a τ (euSigns r) ∧
      (∀ d ∈ D, |r d| ≤ 6000*τ) ∧
      (∀ d ∈ D, ‖z • eaRay a d - (r d:UnitAddCircle)‖ ≤ ε) := by
  let v := eaRotation D a
  have ha' : 2 ≤ a := by have := hd _ ha; omega
  have hτ : 0 < 3000*τ := by linarith [h.ht]
  have hτ' : 3000*τ ≤ 1/4 := by linarith [h.small,h.he]
  obtain ⟨t,ht,ht'⟩ := ea_tiny v (eu_rotation_nonperiodic hd hg ha') hτ hτ'
  choose r hr hr' using fun d : ℕ => ea_lift (t • eaRay a d)
  have hlo : ∃ d ∈ D, 2000*τ < |r d| := by
    by_contra! hbad
    have hu : ‖t • v‖ ≤ 2000*τ := by
      apply (pi_norm_le_iff_of_nonneg (by linarith [h.ht])).mpr
      intro i
      exact (hr' i.val).symm.le.trans (hbad i.val i.property)
    linarith [h.ht]
  have hhi (d : ℕ) (hmem : d ∈ D) : |r d| ≤ 6000*τ := by
    rw [hr']
    exact (norm_le_pi_norm (t • v) ⟨d,hmem⟩).trans (by linarith only [ht'])
  have ha0 : euSigns r a = 0 := by
    have hh := hr' a
    rw [eu_rotation_zero ha',smul_zero,norm_zero,abs_eq_zero] at hh
    simp [euSigns,hh]
  have hbig : ∃ d ∈ D, 1000*τ ≤ |euSigns r d| := by
    obtain ⟨d,hmem,hlo'⟩ := hlo
    have hd' : 2 ≤ d := by have := hd _ hmem; omega
    have hd'' := eu_log_lower hd'
    refine ⟨d,hmem,?_⟩
    rw [euSigns,abs_neg,abs_mul,abs_of_pos (show 0 < log d by linarith)]
    linarith only [hlo',mul_le_mul_of_nonneg_right hd'' (abs_nonneg (r d))]
  rcases eu_choose_orientation hd hs h.ht ha hD ha0 hbig with hwell|hwell
  · exact ⟨t,r,hwell,hhi,fun d _ => by rw [hr,sub_self,norm_zero]; exact h.he.le⟩
  obtain ⟨_,_,hvisit⟩ := ea_visit v 0 h.he
  obtain ⟨z,_,hz⟩ := hvisit t
  rw [zero_smul,sub_zero,add_smul] at hz
  have hs' : euSigns (-r) = -euSigns r := by
    funext d
    simp [euSigns]
  refine ⟨z,-r,hs' ▸ hwell,fun d hmem => by simpa using hhi d hmem,?_⟩
  intro d hmem
  rw [Pi.neg_apply,AddCircle.coe_neg,hr,sub_neg_eq_add,add_comm]
  exact (norm_le_pi_norm (t • v + z • v) ⟨d,hmem⟩).trans hz

lemma eu_center_near {D : Finset ℕ} {a z n : ℕ} {ε : ℝ} {r : ℕ → ℝ}
    (hr : ∀ d ∈ D, ‖z • eaRay a d - (r d:UnitAddCircle)‖ ≤ ε)
    (hn : ‖n • eaRotation D a - z • eaRotation D a‖ ≤ ε)
    (d : ℕ) (hd : d ∈ D) : ‖n • eaRay a d - (r d:UnitAddCircle)‖ ≤ 2*ε := by
  have hle : ‖n • eaRay a d - z • eaRay a d‖ ≤ ε :=
    (norm_le_pi_norm (n • eaRotation D a - z • eaRotation D a) ⟨d,hd⟩).trans hn
  rw [two_mul]
  have hh := dist_triangle (n • eaRay a d) (z • eaRay a d) (r d:UnitAddCircle)
  simp only [dist_eq_norm] at hh
  exact hh.trans (add_le_add hle (hr d hd))

end EUCenter

section EUProduce
open Finset Filter

lemma eu_axis_value {D : Finset ℕ} {k a n : ℕ} {δ : ℝ} {q : ℕ → ℕ}
    (hc : EUCluster D k (a^n) δ q) (ha : a ∈ D) : q a = a^n := by
  obtain ⟨i,_,hi⟩ := hc.power a ha
  have hp : (3:ℝ) ≤ ↑(a^n:ℕ) := by exact_mod_cast hc.hU
  have hh := mul_le_mul_of_nonneg_right hc.hδ' (Nat.cast_nonneg (α:=ℝ) (a^n))
  have hl : (↑(a^n:ℕ):ℝ) < 2*(q a:ℝ) := by linarith only [hc.lo a ha,hp,hh]
  have hr : (q a:ℝ) < 2*↑(a^n:ℕ) := by linarith only [hc.hi a ha,hp,hh]
  rw [← hi]
  exact eu_common (hc.hd _ ha) (hc.hd _ ha) (by decide : 0 < 1)
    (show a^1 = a^1 from rfl) (by rw [hi]; exact_mod_cast hr) (by rw [hi]; exact_mod_cast hl)

lemma eu_produce {D : Finset ℕ} {k a M n : ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (ha : a ∈ D) (hm : ∀ d ∈ D, d ≤ M)
    {δ τ ε : ℝ} (h : EUParams M δ τ ε) {r : ℕ → ℝ}
    (hr : ∀ d ∈ D, |r d| ≤ 6000*τ)
    (hr' : ∀ d ∈ D, ‖n • eaRay a d - (r d:UnitAddCircle)‖ ≤ 2*ε)
    (hn : 3 ≤ a^n) (hk : 2*M^k ≤ a^n) :
    ∃ q : ℕ → ℕ, EUCluster D k (a^n) δ q ∧
      (∀ d ∈ D, |(q d:ℝ)-↑(a^n:ℕ)-euSigns r d*↑(a^n:ℕ)| ≤ τ*↑(a^n:ℕ)) := by
  have ha' : 2 ≤ a := by have := hd _ ha; omega
  have hd' (d : ℕ) (hmem : d ∈ D) : 2 ≤ d := by have := hd _ hmem; omega
  choose! j hlo hhi hnear using fun d (hmem : d ∈ D) =>
    eu_choose_power h ha' (hd' d hmem) (by exact_mod_cast hm _ hmem) (hr _ hmem) (hr' _ hmem)
  let q := fun d => d^(j d)
  have hlo' (d : ℕ) (hmem : d ∈ D) : (1-δ)*↑(a^n:ℕ) ≤ (q d:ℝ) := by
    simpa [q] using hlo _ hmem
  have hhi' (d : ℕ) (hmem : d ∈ D) : (q d:ℝ) ≤ (1+δ)*↑(a^n:ℕ) := by
    simpa [q] using hhi _ hmem
  refine ⟨q,⟨hd,hn,h.hd,h.hd',?_,hlo',hhi'⟩,fun d hmem => by simpa [q] using hnear _ hmem⟩
  intro d hmem
  refine ⟨j d,?_,rfl⟩
  have hle : (↑(a^n:ℕ):ℝ) ≤ 2*(q d:ℝ) := by
    linarith only [hlo' _ hmem,mul_le_mul_of_nonneg_right h.hd' (Nat.cast_nonneg (α:=ℝ) (a^n)),
      Nat.cast_nonneg (α:=ℝ) (a^n)]
  have hle' : a^n ≤ 2*q d := by exact_mod_cast hle
  exact (Nat.pow_le_pow_iff_right (hd' _ hmem)).mp
    ((Nat.pow_le_pow_left (hm _ hmem) k).trans (show M^k ≤ q d by omega))

lemma eu_eventual {D : Finset ℕ} {k a M H : ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 ≤ eaSigma D) (ha : a ∈ D) (hm : ∀ d ∈ D, d ≤ M)
    {δ τ ε : ℝ} (h : EUParams M δ τ ε) (hmodel : euModel D (a^H) δ)
    {z : ℕ} {r : ℕ → ℝ} (hwell : euWell D a τ (euSigns r))
    (hr : ∀ d ∈ D, |r d| ≤ 6000*τ)
    (hr' : ∀ d ∈ D, ‖z • eaRay a d - (r d:UnitAddCircle)‖ ≤ ε)
    {L : ℕ} (hL : (2:ℝ) ≤ L*τ) :
    ∀ᶠ n : ℕ in atTop, eaViable (eaRotation D a) a (2*(4*M)*a) ε H z n →
      eaUsable D k L (a^n) := by
  have ha' : 2 ≤ a := by have := hd _ ha; omega
  obtain ⟨B,hB⟩ := exists_nat_gt (2*eaBias D k / τ)
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop (2*M^k), eventually_ge_atTop 3]
    with n hn hn' hn'' hv
  have hle : n ≤ a^n := n.lt_two_pow_self.le.trans (Nat.pow_le_pow_left ha' _)
  have hb : 2*eaBias D k ≤ τ*↑(a^n:ℕ) := by
    rw [mul_comm τ,← div_le_iff₀ h.ht]
    exact hB.le.trans (by exact_mod_cast hn.trans hle)
  obtain ⟨q,hc,hq⟩ := eu_produce hd ha hm h hr (eu_center_near hr' hv.1)
    (hn''.trans hle) (hn'.trans hle)
  obtain ⟨d,hmem,hl,hsp⟩ := hwell k _ _ q hc h.ht' (eu_axis_value hc ha) hq
  refine eu_usable hc h.ht' hmodel ?_ hmem hl hsp hL hb
  intro x hx
  rw [Nat.cast_pow]
  exact ea_far_slack hd hs hm ha hv _ (by rwa [pow_add])

end EUProduce

section EUFinal
open Finset Filter

lemma eu_model_params {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hg : D.gcd id = 1)
    {a M : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ M) :
    ∃ (H : ℕ) (δ τ ε : ℝ), EUParams M δ τ ε ∧ euModel D (a^H) δ ∧
      64*(2*(4*M)*a:ℝ) ≤ ε*(a:ℝ)^H := by
  let C : ℝ := 2*(4*M)*a
  let K : ℝ := 100000*(M:ℝ)^2
  have ha' : 0 < a := by omega
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hk : 0 < K := by unfold K; positivity
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨H,hδ,hδ',hmodel⟩ := eu_model_exists hd hs hg ha (show 0 < K*(64*C) by positivity)
    (show 0 < min (1/10) (1/K) by positivity)
  let δ := K*(64*C)/(a:ℝ)^H
  let ε := 64*C/(a:ℝ)^H
  have he : δ = K*ε := by unfold δ ε; rw [mul_div_assoc]
  refine ⟨H,δ,4*M*ε,ε,eu_params hm' hδ (hδ'.trans (min_le_left _ _))
    (hδ'.trans (min_le_right _ _)) he,hmodel,?_⟩
  rw [show ε = 64*C/(a:ℝ)^H from rfl,div_mul_cancel₀ _ (by positivity)]

theorem ep_usable_windows (D : Finset ℕ) (k : ℕ) (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hg : D.gcd id = 1) :
    ∃ a ∈ D, ∃ K L, 1 ≤ K ∧ 1 ≤ L ∧ ∀ P J : ℕ, ∃ Q : ℕ, J ≤ Q ∧
      ∀ t : ℕ, Q ≤ t → t ≤ P*Q → Q ≤ K*(eaSet (Ico t (t+Q))
         (fun n => eaUsable D k L (a^n))).card := by
  have hs' : 1 ≤ eaSigma D := by rw [ea_sigma]; exact_mod_cast hs
  have hD : D.Nonempty := by
    by_contra! h
    norm_num [h] at hs
  let a := D.min' hD
  let M := D.sup id
  have ha : a ∈ D := min'_mem _ _
  have ha' : 2 ≤ a := by have := hd _ ha; omega
  have h3 : D = {3,4,7} → a = 3 := by
    intro he
    exact le_antisymm (min'_le _ _ (by rw [he]; simp)) (hd _ ha)
  have hm (d : ℕ) (h : d ∈ D) : d ≤ M := le_sup (f:=id) h
  have hm' : 1 ≤ M := by have := hm _ ha; omega
  obtain ⟨H,δ,τ,ε,h,hmodel,hpow⟩ := eu_model_params hd hs hg ha' hm'
  obtain ⟨z,r,hwell,hr,hr'⟩ := eu_center hd hs' hg ha h3 h
  obtain ⟨L,hL⟩ := exists_nat_gt (2/τ)
  have hL' : (2:ℝ) ≤ (L+1:ℕ)*τ := by
    rw [← div_le_iff₀ h.ht]
    exact hL.le.trans (by exact_mod_cast Nat.le_succ L)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eu_eventual (k:=k) hd hs' ha hm h hmodel hwell hr hr' hL')
  obtain ⟨K,hK,hK'⟩ := ep_power_windows D hd hg ha' (by positivity) h.he h.he' hpow z
  refine ⟨a,ha,K,L+1,hK,by omega,?_⟩
  intro P J
  obtain ⟨Q,hQ,hQ'⟩ := hK' P (J+N)
  refine ⟨Q,by omega,?_⟩
  intro t ht ht'
  refine (hQ' t ht ht').trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro n hn
  obtain ⟨hn',hv⟩ := ea_mem.mp hn
  have := (mem_Ico.mp hn').1
  exact ea_mem.mpr ⟨hn',hN n (by omega) hv⟩

end EUFinal

section
open Finset

section ERData
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def erWt (w k : ι → ℕ) := ∑ i, w i * k i

def erSize (k : ι → ℕ) := ∑ i, k i

def erCh (k u : ι → ℕ) := ∏ i, (k i).choose (u i)

noncomputable def erMon (x : ι → ℝ) (k : ι → ℕ) := ∏ i, x i ^ k i

noncomputable def erTerm (x : ι → ℝ) (k u : ι → ℕ) : ℝ :=
  erCh k u * erMon x (k-u)

noncomputable def erVal (k : κ → ι → ℕ) (c : κ → ℤ)
    (x : ι → ℝ) (u : ι → ℕ) : ℝ :=
  ∑ t, (c t : ℝ) * erTerm x (k t) u

def erNorm (c : κ → ℤ) := ∑ t, (c t).natAbs

lemma erWt_zero (w : ι → ℕ) : erWt w 0 = 0 := by simp [erWt]

lemma erSize_zero : erSize (0 : ι → ℕ) = 0 := by simp [erSize]

lemma erWt_add (w u v : ι → ℕ) : erWt w (u + v) = erWt w u + erWt w v := by
  simp [erWt, mul_add, Finset.sum_add_distrib]

lemma erWt_sum (w : ι → ℕ) (k : κ → ι → ℕ) :
    erWt w (∑ t, k t) = ∑ t, erWt w (k t) := by
  simp only [erWt, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma erSize_add (u v : ι → ℕ) : erSize (u + v) = erSize u + erSize v := by
  simp [erSize, Finset.sum_add_distrib]

lemma erSize_mono {u v : ι → ℕ} (h : u ≤ v) : erSize u ≤ erSize v :=
  Finset.sum_le_sum fun i _ => h i

lemma erSize_smul (n : ℕ) (u : ι → ℕ) : erSize (n • u) = n * erSize u := by
  simp [erSize, smul_eq_mul, Finset.mul_sum]

lemma erWt_mono {u v : ι → ℕ} (w : ι → ℕ) (h : u ≤ v) :
    erWt w u ≤ erWt w v :=
  Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)

lemma erWt_le {u d w : ι → ℕ} {a : ℕ}
    (hu : u ≤ d) (hw : ∀ i, 0 < d i → w i ≤ a) : erWt w u ≤ a * erSize u := by
  rw [erWt, erSize, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : u i = 0
  · simp [hi]
  · exact Nat.mul_le_mul_right _ (hw i (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (hu i)))

lemma erCh_zero (k : ι → ℕ) : erCh k 0 = 1 := by simp [erCh]

lemma erCh_ne {k u : ι → ℕ} : erCh k u ≠ 0 ↔ u ≤ k := by
  rw [erCh, Finset.prod_ne_zero_iff]
  simp [Pi.le_def, Nat.choose_eq_zero_iff, not_lt]

lemma erCh_bound (k u : ι → ℕ) : erCh k u ≤ 2 ^ erSize k := by
  rw [erCh, erSize, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => Nat.choose_le_two_pow _ _

lemma erCh_mul (k u v : ι → ℕ) :
    erCh k u * erCh (k-u) v = erCh (u+v) u * erCh k (u+v) := by
  simp only [erCh, ← Finset.prod_mul_distrib, Pi.add_apply, Pi.sub_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_comm ((u i + v i).choose (u i)),
    Nat.choose_mul (Nat.le_add_right (u i) (v i)), Nat.add_sub_cancel_left]

lemma erMon_zero (x : ι → ℝ) : erMon x 0 = 1 := by simp [erMon]
lemma erMon_one (k : ι → ℕ) : erMon 1 k = 1 := by simp [erMon]
lemma erTerm_zero (x : ι → ℝ) (k : ι → ℕ) :
    erTerm x k 0 = erMon x k := by simp [erTerm,erCh_zero]

lemma erMon_add (x : ι → ℝ) (k l : ι → ℕ) :
    erMon x (k+l) = erMon x k * erMon x l := by
  simp [erMon, pow_add, Finset.prod_mul_distrib]

lemma erMon_sum (x : ι → ℝ) (k : κ → ι → ℕ) :
    erMon x (∑ j, k j) = ∏ j, erMon x (k j) := by
  simp only [erMon, Finset.sum_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm

lemma erTerm_scale (x : ι → ℝ) (k u : ι → ℕ) :
    erMon x u * erTerm x k u = erCh k u * erMon x k := by
  rw [erTerm]
  by_cases h : u ≤ k
  · have hm := erMon_add x u (k-u)
    rw [add_tsub_cancel_of_le h] at hm
    rw [hm]
    ring
  · simp [show erCh k u = 0 from not_ne_iff.mp (mt erCh_ne.mp h)]

lemma erTerm_raise (x : ι → ℝ) (k u v : ι → ℕ) :
    (erCh k u : ℝ) * erTerm x (k-u) v =
    (erCh (u+v) u : ℝ) * erTerm x k (u+v) := by
  simp only [erTerm, ← mul_assoc, ← Nat.cast_mul, erCh_mul, tsub_tsub]

lemma erTerm_ne {x : ι → ℝ} {k u : ι → ℕ} (h : erTerm x k u ≠ 0) : u ≤ k :=
  erCh_ne.mp (fun he => h (by simp [erTerm, he]))

lemma erVal_ne_le {k : κ → ι → ℕ} {c : κ → ℤ}
    {x : ι → ℝ} {u d : ι → ℕ} (h : erVal k c x u ≠ 0)
    (hd : ∀ t, k t ≤ d) : u ≤ d := by
  obtain ⟨t,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (erTerm_ne (right_ne_zero_of_mul ht)).trans (hd t)

end ERData
end

section
open Finset

section ERConv
variable {ι : Type} [Fintype ι]

lemma erTerm_split [DecidableEq ι] (u : ι → ℕ) :
    ∃ S : Finset ((ι → ℕ) × (ι → ℕ)), (∀ p ∈ S, p.1 + p.2 = u) ∧
      ∀ (k l : ι → ℕ) (x : ι → ℝ),
       erTerm x (k+l) u = ∑ p ∈ S, erTerm x k p.1 * erTerm x l p.2 := by
  let V := Fintype.piFinset (fun i => Finset.HasAntidiagonal.antidiagonal (u i))
  let f : (ι → ℕ × ℕ) → (ι → ℕ) × (ι → ℕ) :=
    fun p => (fun i => (p i).1, fun i => (p i).2)
  have he (p) (hp : p ∈ V) : (f p).1 + (f p).2 = u := by
    funext i
    exact Finset.HasAntidiagonal.mem_antidiagonal.mp ((Fintype.mem_piFinset.mp hp) i)
  refine ⟨V.image f, ?_, ?_⟩
  · intro p hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    exact he _ hv
  intro k l x
  have hf : Function.Injective f := by
    intro p q eq
    funext i
    exact Prod.ext (congrFun (congrArg Prod.fst eq) i) (congrFun (congrArg Prod.snd eq) i)
  have hc : erCh (k+l) u = ∑ p ∈ V, erCh k (f p).1 * erCh l (f p).2 := by
    simp only [erCh, Pi.add_apply, Nat.add_choose_eq]
    rw [Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.prod_mul_distrib
  rw [Finset.sum_image hf.injOn, erTerm, hc, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [erTerm, erTerm, Nat.cast_mul]
  by_cases hk : erCh k (f p).1 = 0
  · simp [hk]
  by_cases hl : erCh l (f p).2 = 0
  · simp [hl]
  have hsub : k+l-u = (k-(f p).1) + (l-(f p).2) := by
    rw [← he p hp]
    exact (tsub_add_tsub_comm (erCh_ne.mp hk) (erCh_ne.mp hl)).symm
  rw [hsub, erMon_add]
  ring

lemma erTerm_split_many (r : ℕ) (u : ι → ℕ) :
    ∃ S : Finset (Fin r → ι → ℕ), (∀ v ∈ S, ∑ i, v i = u) ∧
      ∀ (k : Fin r → ι → ℕ) (x : ι → ℝ),
       erTerm x (∑ i, k i) u = ∑ v ∈ S, ∏ i, erTerm x (k i) (v i) := by
  classical
  induction r generalizing u with
  | zero =>
    by_cases hu : u = 0
    · exact ⟨{0}, by simp [hu], by simp [hu,erTerm_zero,erMon_zero]⟩
    · refine ⟨∅, by simp, ?_⟩
      intro k x
      have hh : erCh (0 : ι → ℕ) u = 0 := by
        exact not_ne_iff.mp (mt erCh_ne.mp (by simpa using hu))
      simp [erTerm,hh]
  | succ r ih =>
    choose! V hv hV using ih
    obtain ⟨S,hS,h⟩ := erTerm_split u
    let f (p : (ι → ℕ) × (ι → ℕ)) (v : Fin r → ι → ℕ) : Fin (r+1) → ι → ℕ :=
      Fin.cons p.1 v
    let W (p : (ι → ℕ) × (ι → ℕ)) := (V p.2).image (f p)
    have htail (p : (ι → ℕ) × (ι → ℕ)) (v : Fin r → ι → ℕ) (i : Fin r) :
        f p v i.succ = v i := by simp [f]
    refine ⟨S.biUnion W, ?_, ?_⟩
    · intro w hw
      obtain ⟨p,hp,hwp⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨v,hv',rfl⟩ := Finset.mem_image.mp hwp
      rw [Fin.sum_univ_succ]
      simp only [htail]
      rw [hv p.2 v hv']
      exact hS p hp
    intro k x
    have hs : (S : Set ((ι → ℕ) × (ι → ℕ))).PairwiseDisjoint W := by
      intro p hp q hq hn
      apply Finset.disjoint_left.mpr
      intro w hw hw'
      obtain ⟨v,hv',rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨z,hz',eq⟩ := Finset.mem_image.mp hw'
      have ef : p.1 = q.1 := by simpa [f] using (congrFun eq 0).symm
      have ev : v = z := by
        funext i
        simpa [htail] using (congrFun eq i.succ).symm
      exact hn (Prod.ext ef (by rw [← hv p.2 v hv', ← hv q.2 z hz', ev]))
    rw [Finset.sum_biUnion hs, Fin.sum_univ_succ, h]
    apply Finset.sum_congr rfl
    intro p hp
    have hi : Function.Injective (f p) := by
      intro v z eq
      funext i
      simpa [htail] using congrFun eq i.succ
    rw [hV, Finset.mul_sum, show W p = _ from rfl, Finset.sum_image hi.injOn]
    apply Finset.sum_congr rfl
    intro v _
    rw [Fin.prod_univ_succ]
    simp [f]
end ERConv
end

section
open Finset Matrix

section ERDet
variable {ι κ : Type} [Fintype ι] [Fintype κ] {r : ℕ}

noncomputable def erMat (k : κ → ι → ℕ) (A : Fin r → κ → ℤ)
    (x : ι → ℝ) (a : Fin r → ι → ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => erVal k (A j) x (a i)

def erDK (k : κ → ι → ℕ) (a : Fin r → ι → ℕ)
    (p : Equiv.Perm (Fin r) × (Fin r → κ)) : ι → ℕ :=
  ∑ i, (k (p.2 i) - a i)

def erDC (k : κ → ι → ℕ) (A : Fin r → κ → ℤ) (a : Fin r → ι → ℕ)
    (p : Equiv.Perm (Fin r) × (Fin r → κ)) : ℤ :=
  (Equiv.Perm.sign p.1 : ℤ) * ∏ i, A (p.1 i) (p.2 i) * (erCh (k (p.2 i)) (a i) : ℤ)

lemma erDK_deg {k : κ → ι → ℕ} (a : Fin r → ι → ℕ)
    {d : ι → ℕ} (h : ∀ t, k t ≤ d)
    (p : Equiv.Perm (Fin r) × (Fin r → κ)) : erDK k a p ≤ r • d := by
  calc
    _ ≤ ∑ _ : Fin r, d := Finset.sum_le_sum fun i _ =>
      (tsub_le_self.trans (h (p.2 i)))
    _ = _ := by simp

lemma erDC_bound {k : κ → ι → ℕ} {A : Fin r → κ → ℤ} (a : Fin r → ι → ℕ)
    {d : ι → ℕ} (h : ∀ t, k t ≤ d)
    {L : ℕ} (hb : ∀ j, erNorm (A j) ≤ 2^L) :
    erNorm (erDC k A a) ≤ 2^(r*(L + erSize d + r)) := by
  classical
  rw [erNorm, Fintype.sum_prod_type]
  have h1 (σ : Equiv.Perm (Fin r)) :
      ∑ f : Fin r → κ, (erDC k A a (σ,f)).natAbs ≤ (2^(L+erSize d))^r := by
    calc
      _ = ∑ f : Fin r → κ, ∏ i,
            (A (σ i) (f i)).natAbs * erCh (k (f i)) (a i) := by
        apply Finset.sum_congr rfl
        intro f _
        simp [erDC, Int.natAbs_mul]
      _ = ∏ i, ∑ t : κ,
            (A (σ i) t).natAbs * erCh (k t) (a i) := (Fintype.prod_sum
              (fun i t => (A (σ i) t).natAbs * erCh (k t) (a i))).symm
      _ ≤ ∏ _ : Fin r, 2^(L+erSize d) := by
        apply Finset.prod_le_prod
        intro i _
        calc
          _ ≤ ∑ t : κ, (A (σ i) t).natAbs * 2^erSize d := by
            exact Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left _
              ((erCh_bound _ _).trans (Nat.pow_le_pow_right (by decide) (erSize_mono (h t))))
          _ ≤ 2^(L+erSize d) := by
            rw [← Finset.sum_mul, pow_add]
            exact Nat.mul_le_mul_right _ (hb _)
      _ = _ := by simp
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin r), (2^(L+erSize d))^r := Finset.sum_le_sum fun σ _ => h1 σ
    _ = r.factorial * (2^(L+erSize d))^r := by
      simp [Fintype.card_perm]
    _ ≤ (2^r)^r * (2^(L+erSize d))^r := by
      apply Nat.mul_le_mul_right
      exact (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left r.lt_two_pow_self.le r)
    _ = _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring

lemma erMat_expand (k : κ → ι → ℕ) (A : Fin r → κ → ℤ) (x : ι → ℝ)
    (a : Fin r → ι → ℕ) :
    (erMat k A x a).det =
      ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ f : Fin r → κ, ∏ i, (A (σ i) (f i) : ℝ) * erTerm x (k (f i)) (a i) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  simp only [erMat, Matrix.transpose_apply, Matrix.of_apply, erVal]
  exact Fintype.prod_sum (fun i t => (A (σ i) t : ℝ) * erTerm x (k t) (a i))

lemma erDet_row (k : κ → ι → ℕ) (A : Fin r → κ → ℤ)
    (a v : Fin r → ι → ℕ) (x : ι → ℝ) :
    (∑ p : Equiv.Perm (Fin r) × (Fin r → κ),
      (erDC k A a p : ℝ) * ∏ i, erTerm x (k (p.2 i) - a i) (v i)) =
     (∏ i, (erCh (a i+v i) (a i) : ℝ)) * (erMat k A x (a+v)).det := by
  rw [erMat_expand, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  simp only [erDC, Int.cast_mul, Int.cast_prod, Int.cast_natCast, Pi.add_apply]
  rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_assoc, erTerm_raise]
  ring

lemma erDet_val (k : κ → ι → ℕ) (A : Fin r → κ → ℤ) (x : ι → ℝ)
    (a : Fin r → ι → ℕ) :
    erVal (erDK k a) (erDC k A a) x 0 = (erMat k A x a).det := by
  have hh := erDet_row k A a 0 x
  simp only [Pi.zero_apply, add_zero, erTerm_zero, erCh, Nat.choose_self,
    Finset.prod_const_one, Nat.cast_one, one_mul] at hh
  simpa only [erVal, erDK, erTerm_zero, erMon_sum] using hh

lemma erDet_extract {k : κ → ι → ℕ} {A : Fin r → κ → ℤ} {x : ι → ℝ}
    {a : Fin r → ι → ℕ} {u : ι → ℕ}
    (h : erVal (erDK k a) (erDC k A a) x u ≠ 0) :
    ∃ v : Fin r → ι → ℕ, (∑ i, v i) = u ∧ (erMat k A x (a+v)).det ≠ 0 := by
  obtain ⟨S,hS,hv⟩ := erTerm_split_many r u
  simp only [erVal, erDK, hv, Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  obtain ⟨v,hvS,hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [erDet_row] at hh
  exact ⟨v,hS v hvS,right_ne_zero_of_mul hh⟩

end ERDet
end

section
open Finset Matrix

section ERMinor
variable {ι κ : Type}

lemma erMinor_cols {r : ℕ} {A : Matrix ι κ ℝ} {u : Fin r → ι} {v : Fin r → κ}
    (h : (A.submatrix u v).det ≠ 0) : Function.Injective v := by
  intro i j e
  by_contra hn
  exact h (Matrix.det_zero_of_column_eq hn (fun t => by simp [e]))

lemma erMinor_rows {r : ℕ} {A : Matrix ι κ ℝ} {u : Fin r → ι} {v : Fin r → κ}
    (h : (A.submatrix u v).det ≠ 0) : Function.Injective u := by
  intro i j e
  by_contra hn
  apply h
  apply Matrix.det_zero_of_row_eq hn
  funext t
  simp [e]

lemma erMinor [Fintype κ] (A : Matrix ι κ ℝ) :
    ∃ (r : ℕ) (u : Fin r → ι) (v : Fin r → κ),
      r ≤ Fintype.card κ ∧ (A.submatrix u v).det ≠ 0 ∧
        A = A.submatrix id v * ((A.submatrix u v)⁻¹ * A.submatrix u id) := by
  classical
  let S := (Finset.range (Fintype.card κ + 1)).filter fun r =>
    ∃ (u : Fin r → ι) (v : Fin r → κ), (A.submatrix u v).det ≠ 0
  have hs : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Fin.elim0,
      Fin.elim0, ?_⟩⟩
    rw [Matrix.det_fin_zero]
    exact one_ne_zero
  let r := S.max' hs
  have hr : r ∈ S := Finset.max'_mem _ _
  obtain ⟨hr',u,v,hn⟩ := Finset.mem_filter.mp hr
  refine ⟨r,u,v,Nat.le_of_lt_succ (Finset.mem_range.mp hr'),hn,?_⟩
  let M := A.submatrix u v
  let : Invertible M := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hn)
  ext i j
  let B : Matrix (Fin r) Unit ℝ := Matrix.of fun s _ => A (u s) j
  let C : Matrix Unit (Fin r) ℝ := Matrix.of fun _ t => A i (v t)
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ => A i j
  have h0 : (Matrix.fromBlocks M B C D).det = 0 := by
    by_contra hz
    let e : Fin (r+1) ≃ Fin r ⊕ Unit := Fintype.equivOfCardEq (by simp)
    let u' : Fin (r+1) → ι := (Sum.elim u fun _ => i) ∘ e
    let v' : Fin (r+1) → κ := (Sum.elim v fun _ => j) ∘ e
    have he : A.submatrix u' v' = (Matrix.fromBlocks M B C D).submatrix e e := by
      ext k l
      simp only [u', v', Function.comp_apply, Matrix.submatrix_apply]
      cases e k <;> cases e l <;> rfl
    have hm : (A.submatrix u' v').det ≠ 0 := by
      rw [he, Matrix.det_submatrix_equiv_self]
      exact hz
    have hc : r+1 ≤ Fintype.card κ := by
      simpa using Fintype.card_le_of_injective v' (erMinor_cols hm)
    have hS : r+1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),u',v',hm⟩
    exact (Nat.not_succ_le_self r) (Finset.le_max' S _ hS)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
      Matrix.det_unique (n:=Unit), Matrix.sub_apply, mul_eq_zero] at h0
  have hd := sub_eq_zero.mp (h0.resolve_left hn)
  rw [Matrix.mul_assoc] at hd
  simpa only [D,B,C,M,Matrix.of_apply,Matrix.mul_apply,Matrix.submatrix_apply,id_eq] using hd

lemma erMinor_full [Fintype ι] {r : ℕ} (A : Matrix ι (Fin r) ℝ)
    (h : ∀ c : Fin r → ℝ, (∀ i, ∑ j, A i j * c j = 0) → c = 0) :
    ∃ u : Fin r → ι, (A.submatrix u id).det ≠ 0 := by
  classical
  obtain ⟨s,u,v,hs,hn,he⟩ := erMinor A
  let B := (A.submatrix u v)⁻¹ * A.submatrix u id
  have hv : Function.Surjective v := by
    intro q
    by_contra hnq
    let c : Fin r → ℝ := fun j =>
      (if j=q then 1 else 0) - ∑ l, if j=v l then B l q else 0
    have hc := h c (by
      intro i
      simp only [c,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,
        Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      have hq := congrArg (fun M => M i q) he
      exact sub_eq_zero.mpr hq)
    have hz := congrFun hc q
    have hh : ∀ l, q ≠ v l := fun l eq => hnq ⟨l,eq.symm⟩
    simp [c,hh] at hz
  let e := Equiv.ofBijective v ⟨erMinor_cols hn,hv⟩
  refine ⟨u ∘ e.symm, ?_⟩
  have hx : A.submatrix (u ∘ e.symm) id = (A.submatrix u v).submatrix e.symm e.symm := by
    ext i j
    simp only [Matrix.submatrix_apply,Function.comp_apply,id_eq]
    rw [show v (e.symm j) = j from e.apply_symm_apply _]
  rw [hx,Matrix.det_submatrix_equiv_self]
  exact hn

end ERMinor
end

section
open Finset Matrix

section ERInterp
variable {ι : Type} [Fintype ι]

lemma erCh_up [DecidableEq ι] (k u : ι → ℕ) (i : ι) :
    k i * erCh k u =
      u i * erCh k u + (u i+1) * erCh k (u + Pi.single i 1) := by
  have aux (n j : ℕ) :
      n * n.choose j = j * n.choose j + (j+1) * n.choose (j+1) := by
    by_cases h : j ≤ n
    · rw [mul_comm (j+1),Nat.choose_succ_right_eq, mul_comm _ (n-j), ← add_mul,
        Nat.add_sub_of_le h]
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < j),
        Nat.choose_eq_zero_of_lt (by omega : n < j+1)]
      simp
  have hs : ∏ j ∈ Finset.univ.erase i, (k j).choose ((u + Pi.single i 1 : ι → ℕ) j) =
      ∏ j ∈ Finset.univ.erase i, (k j).choose (u j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  have expand (v : ι → ℕ) : erCh k v = (k i).choose (v i) *
      ∏ j ∈ Finset.univ.erase i, (k j).choose (v j) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hh : erCh k (u+Pi.single i 1) = (k i).choose (u i+1) *
      ∏ j ∈ Finset.univ.erase i, (k j).choose (u j) := by
    refine (expand _).trans ?_
    exact congrArg₂ (· * ·) (by simp) hs
  rw [hh, expand u]
  rw [← mul_assoc, aux, add_mul, mul_assoc, mul_assoc]

lemma erInterp_zero {ρ : Type} (k : ρ → ι → ℕ) (hk : Function.Injective k)
    (s : Finset ρ) (c : ρ → ℝ)
    (h : ∀ u, erSize u < s.card → ∑ t ∈ s, (erCh (k t) u : ℝ) * c t = 0) :
    ∀ t ∈ s, c t = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    intro t ht
    by_cases ha : ∃ z ∈ s, z ≠ t
    · obtain ⟨z,hz,hzt⟩ := ha
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (hk.ne hzt)
      let f : ρ → ℝ := fun a => ((k a i : ℝ) - k z i) * c a
      have hh := ih (s.erase z) (Finset.erase_ssubset hz) f (by
        intro u hu
        rw [Finset.card_erase_of_mem hz] at hu
        have h1 := h u (by omega)
        have hsize : erSize (u+Pi.single i 1) = erSize u + 1 := by
          rw [erSize_add]
          simp [erSize,Pi.single_apply]
        have h2 := h (u+Pi.single i 1) (by omega)
        have hupp (a) : (k a i : ℝ) * (erCh (k a) u : ℝ) =
            u i * (erCh (k a) u : ℝ) +
              (u i+1 : ℝ) * (erCh (k a) (u+Pi.single i 1) : ℝ) := by
          exact_mod_cast erCh_up (k a) u i
        have hf : (erCh (k z) u : ℝ) * f z = 0 := by simp [f]
        rw [← zero_add (∑ a ∈ s.erase z, (erCh (k a) u : ℝ) * f a)]
        conv_lhs => lhs; rw [← hf]
        rw [Finset.add_sum_erase _ (fun a => (erCh (k a) u : ℝ) * f a) hz]
        calc
          _ = (u i - (k z i : ℝ)) * (∑ a ∈ s, (erCh (k a) u : ℝ) * c a) +
              (u i+1 : ℝ) * (∑ a ∈ s, (erCh (k a) (u+Pi.single i 1) : ℝ) * c a) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro a _
            dsimp [f]
            linear_combination (c a) * hupp a
          _ = 0 := by rw [h1,h2]; ring)
      exact (mul_eq_zero.mp (show ((k t i : ℝ) - k z i) * c t = 0 from
        hh t (Finset.mem_erase.mpr ⟨Ne.symm hzt,ht⟩))).resolve_left
          (sub_ne_zero.mpr (by exact_mod_cast hi.symm))
    · have he : s = {t} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨ht, fun z hz => by by_contra hn; exact ha ⟨z,hz,hn⟩⟩
      have h0 := h 0 (by rw [he];simp [erSize_zero])
      simpa [he,erCh_zero] using h0

lemma erInterp {r : ℕ} (k : Fin r → ι → ℕ) (hk : Function.Injective k)
    {d : ι → ℕ} (hd : ∀ i, k i ≤ d) :
    ∃ a : Fin r → ι → ℕ, (∀ i, erSize (a i) < r) ∧ (∀ i, a i ≤ d) ∧
      (Matrix.of fun i j : Fin r => (erCh (k j) (a i) : ℝ)).det ≠ 0 := by
  classical
  let S := (Fintype.piFinset (fun i => Finset.range (d i+1))).filter
    (fun u => erSize u < r)
  have he (u) : u ∈ S ↔ u ≤ d ∧ erSize u < r := by
    simp [S,Pi.le_def]
  let A : Matrix S (Fin r) ℝ := Matrix.of fun u j => erCh (k j) u.val
  have h : ∀ c : Fin r → ℝ, (∀ i, ∑ j, A i j * c j = 0) → c = 0 := by
    intro c hc
    have hh := erInterp_zero k hk Finset.univ c (by
      intro u hu
      by_cases hud : u ≤ d
      · exact hc ⟨u,(he u).mpr ⟨hud, by simpa using hu⟩⟩
      · apply Finset.sum_eq_zero
        intro j _
        have hz : erCh (k j) u = 0 :=
          not_ne_iff.mp (fun hn => hud ((erCh_ne.mp hn).trans (hd j)))
        simp [hz])
    funext j
    exact hh j (Finset.mem_univ _)
  obtain ⟨a,ha⟩ := erMinor_full A h
  exact ⟨fun i => (a i).val,fun i => ((he _).mp (a i).property).2,
    fun i => ((he _).mp (a i).property).1,ha⟩

end ERInterp
end

section
open Finset Matrix

section EROrder
variable {ι κ : Type} [Fintype ι] [Fintype κ] {r : ℕ}

lemma erStepCode [DecidableEq ι] (i : ι) (D : ℕ) (u k : ι → ℕ) :
    erWt (D • u + Pi.single i 1) k = D * erWt u k + k i := by
  simp [erWt,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,Pi.single_apply,ite_mul]

lemma erCodes (k : κ → ι → ℕ) (hk : Function.Injective k)
    {d : ι → ℕ} (hd : ∀ t, k t ≤ d) :
    ∃ w : ι → ℕ, Function.Injective (fun t => erWt w (k t)) := by
  classical
  have aux (S : Finset ι) : ∃ w : ι → ℕ, ∀ t u,
      erWt w (k t) = erWt w (k u) → ∀ i ∈ S, k t i = k u i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨w, hw⟩ := ih
      let D := d i + 1
      refine ⟨D • w + Pi.single i 1, ?_⟩
      intro t u he j hj
      rw [erStepCode,erStepCode] at he
      have ht : k t i < D := Nat.lt_succ_of_le (hd t i)
      have hu : k u i < D := Nat.lt_succ_of_le (hd u i)
      have eq := congrArg (· % D) he
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hu] at eq
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact eq
      exact hw t u (Nat.eq_of_mul_eq_mul_left (by omega : 0 < D)
        (Nat.add_right_cancel (he.trans (by rw [eq])))) _ hj
  obtain ⟨w,h⟩ := aux Finset.univ
  exact ⟨w, fun t u he => hk (funext fun i => h t u he i (Finset.mem_univ _))⟩

lemma erMinimumBasis (A : Matrix κ (Fin r) ℝ) (w : κ → ℕ)
    (h : ∃ u : Fin r → κ, (A.submatrix u id).det ≠ 0) :
    ∃ (u : Fin r → κ) (B : Matrix (Fin r) (Fin r) ℝ),
      Function.Injective u ∧ (A * B).submatrix u id = 1 ∧
      ∀ t j, w t < w (u j) → (A * B) t j = 0 := by
  classical
  let S := Finset.univ.filter fun u : Fin r → κ => (A.submatrix u id).det ≠ 0
  have he (u) : u ∈ S ↔ (A.submatrix u id).det ≠ 0 := by simp [S]
  obtain ⟨u,hu,hm⟩ := Finset.exists_min_image S (fun u => ∑ i, w (u i))
    (by simpa only [Finset.Nonempty,he] using h)
  let M := A.submatrix u id
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr ((he _).mp hu)
  let B := M⁻¹
  have hB : M * B = 1 := Matrix.mul_nonsing_inv M hM
  refine ⟨u, B, erMinor_rows ((he _).mp hu), ?_, ?_⟩
  · ext i j
    exact congrArg (fun N => N i j) hB
  intro t j ht
  by_contra hn
  let u' : Fin r → κ := Function.update u j t
  have hp : (A.submatrix u' id * B).det ≠ 0 := by
    have hu' : A.submatrix u' id * B = (1 : Matrix (Fin r) (Fin r) ℝ).updateRow j
        ((A * B) t) := by
      ext i l
      by_cases hi : i = j
      · subst i
        simp [Matrix.mul_apply, u']
      · simpa [Matrix.mul_apply, M, u', hi] using congrArg (fun N => N i l) hB
    have hu'' := Matrix.det_updateRow_sum (1 : Matrix (Fin r) (Fin r) ℝ) j ((A * B) t)
    have hs : (∑ k, (A * B) t k • (1 : Matrix (Fin r) (Fin r) ℝ) k) = (A * B) t := by
      funext i
      simp [Finset.sum_apply, Matrix.one_apply]
    rw [hs] at hu''
    rw [hu', hu'']
    simpa using hn
  have hh : u' ∈ S := by
    rw [he]
    rw [Matrix.det_mul] at hp
    exact left_ne_zero_of_mul hp
  have hm' := hm u' hh
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun i => w (u' i)) (Finset.mem_univ j)] at hm'
  have hu' : u' j = t := by simp [u']
  have hs : ∑ i ∈ Finset.univ.erase j, w (u' i) = ∑ i ∈ Finset.univ.erase j, w (u i) :=
    Finset.sum_congr rfl fun i hi => by simp [u', (Finset.mem_erase.mp hi).1]
  rw [hu',hs] at hm'
  omega

end EROrder
end

section
open Finset Matrix

section ERWronskian
variable {ι κ : Type} [Fintype ι] [Fintype κ] {r : ℕ}

noncomputable def erRaw (A : Fin r → κ → ℤ) : Matrix κ (Fin r) ℝ :=
  Matrix.of fun t j => A j t

lemma erScaledMat (k : κ → ι → ℕ) (A : Fin r → κ → ℤ)
    (a : Fin r → ι → ℕ) (B : Matrix (Fin r) (Fin r) ℝ)
    (w : ι → ℕ) (t : ℝ) :
    let x := fun i => t ^ (w i)
    diagonal (fun i => erMon x (a i)) * erMat k A x a * B =
      Matrix.of (fun i j => ∑ z, (erRaw A * B) z j * (erCh (k z) (a i) : ℝ) *
        t ^ erWt w (k z)) := by
  intro x
  have he (z) : erMon x (k z) = t ^ erWt w (k z) := by
    simp [erMon,x,← pow_mul, Finset.prod_pow_eq_pow_sum, erWt]
  ext i j
  rw [Matrix.mul_apply,Matrix.of_apply]
  simp only [Matrix.diagonal_mul]
  simp only [erMat, Matrix.of_apply, erVal, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, erRaw]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro l _
  rw [← he z, mul_assoc (_ * B l j), ← erTerm_scale]
  ring

lemma erMat_exists {k : κ → ι → ℕ} (hk : Function.Injective k)
    {d : ι → ℕ} (hd : ∀ t, k t ≤ d) {A : Fin r → κ → ℤ}
    (h : ∃ u : Fin r → κ, ((erRaw A).submatrix u id).det ≠ 0) :
    ∃ (a : Fin r → ι → ℕ) (x : ι → ℝ),
      (∀ i, erSize (a i) < r) ∧ (∀ i, a i ≤ d) ∧ (erMat k A x a).det ≠ 0 := by
  classical
  obtain ⟨w,hw⟩ := erCodes k hk hd
  let c := fun z => erWt w (k z)
  obtain ⟨u,B,hu,hB,hmin⟩ := erMinimumBasis (erRaw A) c h
  obtain ⟨a,hs,ha,hh⟩ := erInterp (k ∘ u) (hk.comp hu) (fun i => hd (u i))
  let D : ℝ → Matrix (Fin r) (Fin r) ℝ := fun t => Matrix.of fun i j =>
    ∑ z, (erRaw A * B) z j * (erCh (k z) (a i) : ℝ) * t ^ (c z - c (u j))
  have hz : D 0 = Matrix.of (fun i j : Fin r => (erCh (k (u j)) (a i) : ℝ)) := by
    ext i j
    simp only [D, Matrix.of_apply]
    rw [Finset.sum_eq_single (u j)]
    · have h1 : (erRaw A * B) (u j) j = 1 := by
        simpa using congrArg (fun M => M j j) hB
      simp [h1]
    · intro z _ hne
      rcases lt_or_gt_of_ne (show c z ≠ c (u j) from hw.ne hne) with hlt | hgt
      · simp [hmin z j hlt]
      · simp [zero_pow (tsub_pos_of_lt hgt).ne']
    · simp
  have hD : Continuous (fun t => (D t).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [D,Matrix.of_apply]
    fun_prop
  have h0 : (D 0).det ≠ 0 := by rw [hz]; exact hh
  have hnear := hD.continuousAt.eventually_ne h0
  have hev : ∃ t : ℝ, (D t).det ≠ 0 ∧ t ≠ 0 := by
    have him : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (D t).det ≠ 0 :=
      hnear.filter_mono nhdsWithin_le_nhds
    obtain ⟨v,hv,hv'⟩ := (him.and self_mem_nhdsWithin).exists
    exact ⟨v,hv,(show 0 < v from hv').ne'⟩
  obtain ⟨t,ht,hne⟩ := hev
  let x := fun i => t ^ (w i)
  have he : diagonal (fun i => erMon x (a i)) * erMat k A x a * B =
      D t * diagonal (fun j => t ^ c (u j)) := by
    rw [erScaledMat]
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [D,Matrix.of_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hlt : c z < c (u j)
    · simp [hmin z j hlt]
    rw [mul_assoc _ (t ^ _) _, ← pow_add, tsub_add_cancel_of_le (le_of_not_gt hlt)]
  have he' := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,
    Matrix.det_diagonal] at he'
  refine ⟨a,x,hs,ha,?_⟩
  intro hdet
  rw [hdet,mul_zero,zero_mul] at he'
  exact (mul_ne_zero ht (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hne)) he'.symm

end ERWronskian
end

section
open Finset
open Polynomial hiding map_sum
section ERUni
variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma erUni_dvd (P : ℤ[X]) {p q : ℕ} (hc : Nat.Coprime p q) (hq : 0 < q)
    {t : ℕ} (h : ∀ j < t, (taylor ((p : ℚ)/q) (P.map (Int.castRingHom ℚ))).coeff j = 0) :
    (q : ℤ)^t ∣ P.leadingCoeff := by
  let L : ℤ[X] := C (q : ℤ) * X - C (p : ℤ)
  have hl : L.IsPrimitive := by
    refine isPrimitive_iff_isUnit_of_C_dvd.mpr ?_
    intro z hz
    rw [C_dvd_iff_dvd_coeff] at hz
    apply hc.isCoprime.isUnit_of_dvd'
    · simpa [L,coeff_sub] using hz 0
    · simpa [L,coeff_sub] using hz 1
  have ht : (L^t).IsPrimitive := by
    clear h
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ]; exact ih.mul hl
  have hd : L^t ∣ P := by
    rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ ht]
    let r : ℚ := (p : ℚ)/q
    have hX : X^t ∣ taylor r (P.map (Int.castRingHom ℚ)) := X_pow_dvd_iff.mpr h
    have he : L.map (Int.castRingHom ℚ) = C (q : ℚ) * (X-C r) := by
      simp only [L,Polynomial.map_sub,Polynomial.map_mul,map_C,map_X, Int.coe_castRingHom,
        Int.cast_natCast, mul_sub, ← C_mul]
      rw [show (q : ℚ)*r = p by dsimp [r]; field_simp]
    rw [Polynomial.map_pow,he,mul_pow]
    obtain ⟨Q,hQ⟩ := hX
    refine ⟨C (((q : ℚ)^t)⁻¹) * taylor (-r) Q, ?_⟩
    have hh := congrArg (taylor (-r)) hQ
    rw [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_X_pow, C_neg,
      ← sub_eq_add_neg] at hh
    rw [hh]
    have hu : (q : ℚ)^t ≠ 0 := by positivity
    rw [mul_mul_mul_comm, ← C_pow, ← C_mul, mul_inv_cancel₀ hu, C_1, one_mul]
  have hL : L.leadingCoeff = q := by
    have hq' : (q : ℤ) ≠ 0 := by positivity
    rw [show L = _ from rfl, leadingCoeff_sub_of_degree_lt]
    · rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,mul_one]
    · exact lt_of_le_of_lt degree_C_le
        (by rw [degree_C_mul_X hq']; exact WithBot.coe_lt_coe.mpr (by decide : 0 < 1))
  simpa only [leadingCoeff_pow, hL] using leadingCoeff_dvd_leadingCoeff hd

lemma erSingleTerm [DecidableEq ι] {k : ι → ℕ} {a : ι}
    (hk : ∀ i, i ≠ a → k i = 0) (x : ι → ℝ) (j : ℕ) :
    erTerm x k (Pi.single a j) = ((k a).choose j : ℝ) * x a ^ (k a-j) := by
  rw [erTerm,erCh,erMon,Finset.prod_eq_single a,Finset.prod_eq_single a]
  · simp
  · intro b _ hba
    simp [hk b hba]
  · simp
  · intro b _ hba
    simp [hba]
  · simp

lemma erUni (k : κ → ι → ℕ) (c : κ → ℤ)
    (x : ι → ℝ) (w : ι → ℕ) (a : ι)
    (hk : ∀ z i, i ≠ a → k z i = 0)
    (hx : ∃ y, erVal k c y 0 ≠ 0)
    {L C₀ : ℕ} (hL : erNorm c ≤ 2^L)
    (hpq : ∃ p q : ℕ, Nat.Coprime p q ∧ 0 < q ∧ x a = (p : ℝ)/q ∧ 2^(w a) ≤ q^C₀) :
    ∃ u, erWt w u ≤ L*C₀ ∧ erVal k c x u ≠ 0 := by
  classical
  obtain ⟨p,q,hc,hq,hxa,hb⟩ := hpq
  let P : ℤ[X] := ∑ t, monomial (k t a) (c t)
  have hpoly (y : ι → ℝ) (j : ℕ) :
      (taylor (y a) (P.map (Int.castRingHom ℝ))).coeff j = erVal k c y (Pi.single a j) := by
    rw [taylor_coeff]
    simp only [P,Polynomial.map_sum,Polynomial.map_monomial,
      map_sum,hasseDeriv_monomial,eval_finsetSum,eval_monomial,erVal,Int.coe_castRingHom]
    apply Finset.sum_congr rfl
    intro z _
    rw [erSingleTerm (hk z)]
    ring
  have hP : P ≠ 0 := by
    intro he
    obtain ⟨y,hy⟩ := hx
    have ht := hpoly y 0
    simp [he] at ht
    exact hy ht.symm
  let Q := taylor ((p : ℚ)/q) (P.map (Int.castRingHom ℚ))
  have hQ : Q ≠ 0 := by
    intro hz
    have hh := (Polynomial.taylor_eq_zero _ _).mp hz
    exact hP ((Polynomial.map_injective _ Int.cast_injective) (hh.trans (Polynomial.map_zero _).symm))
  have hex : ∃ j, Q.coeff j ≠ 0 := ⟨Q.natDegree,leadingCoeff_ne_zero.mpr hQ⟩
  let j := Nat.find hex
  have hj : Q.coeff j ≠ 0 := Nat.find_spec hex
  have hd := erUni_dvd P hc hq (t:=j) fun _ hl => not_ne_iff.mp (Nat.find_min hex hl)
  have hqj : q^j ≤ 2^L := by
    calc
      _ ≤ P.leadingCoeff.natAbs := by
        simpa [Int.natAbs_pow] using Int.natAbs_le_of_dvd_ne_zero hd (leadingCoeff_ne_zero.mpr hP)
      _ ≤ erNorm c := by
        rw [leadingCoeff]; unfold P; rw [finsetSum_coeff]
        refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum ?_)
        intro t _
        rw [coeff_monomial, Finsupp.single_apply]
        split <;> simp
      _ ≤ _ := hL
  refine ⟨Pi.single a j,?_,?_⟩
  · have hb' : (2:ℕ)^(w a*j) ≤ 2^(L*C₀) := by
      rw [pow_mul,pow_mul]
      exact (Nat.pow_le_pow_left hb j).trans (by
        rw [← pow_mul,mul_comm,pow_mul]
        exact Nat.pow_le_pow_left hqj _)
    simpa [erWt,Pi.single_apply,mul_ite] using
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb'
  · rw [← hpoly,hxa]
    have he : (taylor ((p : ℝ)/q) (P.map (Int.castRingHom ℝ))).coeff j = (Q.coeff j : ℝ) := by
      have hh := Polynomial.coeff_map (Rat.castHom ℝ) (p:=Q) (n:=j)
      have hf : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
        Subsingleton.elim _ _
      simpa [Q,Polynomial.map_taylor,Polynomial.map_map,hf] using hh
    rw [he]
    exact_mod_cast hj

end ERUni
end

section
open Finset Matrix
section ERParts
variable {ι κ I J : Type} [Fintype ι] [Fintype κ] [Fintype I] [Fintype J]
variable [DecidableEq I] [DecidableEq J] {r : ℕ}

def erParts (i : κ → I) (j : κ → J) (c : κ → ℤ) : Matrix I J ℤ :=
  Matrix.of fun s t => ∑ z, if i z = s ∧ j z = t then c z else 0

noncomputable def erReal (M : Matrix I J ℤ) : Matrix I J ℝ :=
  Matrix.of fun s t => M s t

lemma erParts_norm_col (i : κ → I) (j : κ → J) (c : κ → ℤ) (t : J) :
    erNorm (fun s => erParts i j c s t) ≤ erNorm c := by
  simp only [erNorm, erParts, Matrix.of_apply]
  refine (Finset.sum_le_sum (fun s _ => Int.natAbs_sum_le _ _)).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro z _
  by_cases ht : j z = t
  · simp [ht,apply_ite Int.natAbs]
  · simp [ht]

lemma erParts_norm_row (i : κ → I) (j : κ → J) (c : κ → ℤ) (s : I) :
    erNorm (fun t => erParts i j c s t) ≤ erNorm c := by
  have he : (fun t => erParts i j c s t) = (fun t => erParts j i c t s) := by
    funext t
    simp [erParts,and_comm]
  rw [he]
  exact erParts_norm_col j i c s

lemma erParts_sum (i : κ → I) (j : κ → J) (c : κ → ℤ) (u : I → ℝ) (v : J → ℝ) :
    ∑ z, (c z : ℝ) * (u (i z) * v (j z)) =
      ∑ s, ∑ t, u s * (erReal (erParts i j c) s t) * v t := by
  simp only [erReal, erParts, Matrix.of_apply, Int.cast_sum, Finset.mul_sum,
    Finset.sum_mul]
  conv_rhs =>
    enter [2,s]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun s z =>
    ∑ t, u s * ((↑(if i z = s ∧ j z = t then c z else 0) : ℝ)) * v t)]
  apply Finset.sum_congr rfl
  intro z _
  simp [ite_and,apply_ite Int.cast,mul_ite,ite_mul]
  ring

lemma erTerm_split_support (x : ι → ℝ) {k l a b : ι → ℕ}
    (h : ∀ i, (k i = 0 ∧ a i = 0) ∨ (l i = 0 ∧ b i = 0)) :
    erTerm x (k+l) (a+b) = erTerm x k a * erTerm x l b := by
  have hz : k+l-(a+b) = (k-a)+(l-b) := by
    funext i
    rcases h i with ⟨hk,ha⟩|⟨hl,hb⟩ <;> simp [*]
  have hc : erCh (k+l) (a+b) = erCh k a * erCh l b := by
    rw [erCh,erCh,erCh,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rcases h i with ⟨hk,ha⟩|⟨hl,hb⟩ <;> simp [*]
  rw [erTerm,erTerm,erTerm,hz,hc,Nat.cast_mul,erMon_add]
  ring

noncomputable def erTM (u : I → ι → ℕ) (x : ι → ℝ)
    (a : Fin r → ι → ℕ) : Matrix (Fin r) I ℝ :=
  Matrix.of fun i t => erTerm x (u t) (a i)

lemma erParts_mixed {i : κ → I} {j : κ → J} (c : κ → ℤ)
    (x : ι → ℝ) {k : κ → ι → ℕ} {u : I → ι → ℕ} {v : J → ι → ℕ}
    (he : ∀ z, k z = u (i z) + v (j z)) {a b : Fin r → ι → ℕ}
    (h : ∀ p q z l, (u (i z) l = 0 ∧ a p l = 0) ∨ (v (j z) l = 0 ∧ b q l = 0)) :
    (Matrix.of fun p q => erVal k c x (a p + b q)) =
      erTM u x a * erReal (erParts i j c) * (erTM v x b)ᵀ := by
  ext p q
  simp only [Matrix.of_apply,erVal,Matrix.mul_apply,erTM,Matrix.transpose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun (t : J) (s : I) =>
    erTerm x (u s) (a p) * erReal (erParts i j c) s t * erTerm x (v t) (b q))]
  rw [← erParts_sum i j c (fun s => erTerm x (u s) (a p)) (fun t => erTerm x (v t) (b q))]
  apply Finset.sum_congr rfl
  intro z _
  rw [he,erTerm_split_support x (h p q z)]

lemma erParts_det {M : Matrix I J ℤ} {s : Fin r → I} {t : Fin r → J}
    (hM : ((erReal M).submatrix s t).det ≠ 0)
    (he : erReal M = (erReal M).submatrix id t *
      (((erReal M).submatrix s t)⁻¹ * (erReal M).submatrix s id))
    {u : I → ι → ℕ} {v : J → ι → ℕ} {x : ι → ℝ}
    {a b : Fin r → ι → ℕ}
    (ha : (erMat u (fun l z => M z (t l)) x a).det ≠ 0)
    (hb : (erMat v (fun l z => M (s l) z) x b).det ≠ 0) :
    (erTM u x a * erReal M * (erTM v x b)ᵀ).det ≠ 0 := by
  have hl : erTM u x a * (erReal M).submatrix id t =
      erMat u (fun l z => M z (t l)) x a := by
    ext p q
    simp [erTM,erReal,erMat,erVal,Matrix.mul_apply,mul_comm]
  have hr : (erReal M).submatrix s id * (erTM v x b)ᵀ =
      (erMat v (fun l z => M (s l) z) x b)ᵀ := by
    ext p q
    simp [erTM,erReal,erMat,erVal,Matrix.mul_apply]
  rw [he,← Matrix.mul_assoc (erTM u x a),hl,Matrix.mul_assoc,Matrix.mul_assoc _ ((erReal M).submatrix s id),hr,
    Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  exact mul_ne_zero ha (mul_ne_zero (inv_ne_zero hM) hb)

end ERParts
end

section
open Finset Matrix

section ERRaise
variable {ι κ : Type} [Fintype ι] [Fintype κ] {r : ℕ}

def erSmall (d w : ι → ℕ) (x : ι → ℝ) (N H M : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (k : κ → ι → ℕ) (c : κ → ℤ),
    (∀ z, k z ≤ d) → erNorm c ≤ 2^H → (∃ y, erVal k c y 0 ≠ 0) →
      ∃ u, M * erWt w u < N ∧ erVal k c x u ≠ 0

lemma erDetPerm {A : Matrix (Fin r) (Fin r) ℝ} (h : A.det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, A (σ i) i ≠ 0 := by
  rw [Matrix.det_apply'] at h
  obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ,fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (Finset.mem_univ _)⟩

lemma erRaise {w d : ι → ℕ} {x : ι → ℝ} {M N L : ℕ}
    (h : erSmall (r • d) w x (r*N) (r*(L+erSize d+r)) M)
    {k : κ → ι → ℕ} (hk : Function.Injective k) (hd : ∀ t, k t ≤ d)
    {A : Fin r → κ → ℤ} (hb : ∀ i, erNorm (A i) ≤ 2^L)
    (hm : ∃ u : Fin r → κ, ((erRaw A).submatrix u id).det ≠ 0) :
    ∃ a v : Fin r → ι → ℕ, (∀ i, erSize (a i) < r) ∧ (∀ i, a i ≤ d) ∧
        Function.Injective a ∧ M * (∑ i, erWt w (v i)) < r*N ∧
        (∀ i, (a+v) i ≤ d) ∧ (erMat k A x (a+v)).det ≠ 0 := by
  classical
  obtain ⟨a,y,ha,had,hy⟩ := erMat_exists hk hd hm
  obtain ⟨u,hu,hu'⟩ := h (erDK k a) (erDC k A a) (erDK_deg a hd) (erDC_bound a hd hb)
    ⟨y,by rw [erDet_val]; exact hy⟩
  obtain ⟨v,hv,hv'⟩ := erDet_extract hu'
  rw [← hv,erWt_sum] at hu
  refine ⟨a,v,ha,had,?_,hu,?_,hv'⟩
  · intro i j e
    by_contra hn
    apply hy
    apply Matrix.det_zero_of_row_eq hn
    funext l
    simp [erMat,e]
  · obtain ⟨σ,hσ⟩ := erDetPerm hv'
    intro i
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact erVal_ne_le (c:=A j) (x:=x) (hσ j) hd

lemma erSize_at (u : ι → ℕ) (a : ι) : u a ≤ erSize u :=
  Finset.single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

lemma erWt_upper {d w u : ι → ℕ} {M N r : ℕ} (hr : 0 < r)
    (hu : u ≤ d) (hs : erSize u ≤ r)
    (hw : ∀ i, 0 < d i → M*r*w i ≤ N) : M * erWt w u ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ hr
  calc
    _ = ∑ i, M*r*w i*u i := by
      simp only [erWt,Finset.mul_sum,mul_assoc,mul_left_comm r M]
    _ ≤ ∑ i, N * u i := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : u i = 0
      · simp [hi]
      · exact Nat.mul_le_mul_right _ (hw i (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (hu i)))
    _ = N * erSize u := by rw [erSize,Finset.mul_sum]
    _ ≤ r*N := by rw [mul_comm r]; exact Nat.mul_le_mul_left _ hs

lemma erAverage {M N : ℕ} (hM : 0 < M) (hr : 0 < r) (b : Fin r → Fin r)
    (hb : Function.Injective b) (A B : Fin r → ℕ)
    (hA : 64*M*M*(∑ i, A i) < r*N) (hB : 64*M*M*(∑ i, B i) < r*N) :
    ∃ i, 8*M*(b i).val < r ∧ 4*M*(A i+B i) < N := by
  let G := Finset.univ.filter fun i => 8*M*(b i).val < r
  let t := (r-1)/(8*M)+1
  have hp : 0 < 8*M := by omega
  have ht : r ≤ t * (8*M) := by
    have hh := (Nat.div_lt_iff_lt_mul hp).mp (show (r-1)/(8*M) < t by simp [t])
    omega
  have hG : t ≤ G.card := by
    have hh : Finset.range t ⊆ G.image (fun i => (b i).val) := by
      intro j hj
      have hl := Finset.mem_range.mp hj
      have hl' : j * (8*M) ≤ r-1 :=
        (Nat.le_div_iff_mul_le hp).mp (Nat.le_of_lt_succ hl)
      have hrj : j < r := by
        have hle : j ≤ j*(8*M) := Nat.le_mul_of_pos_right _ hp
        omega
      obtain ⟨i,hi⟩ := (Finite.injective_iff_bijective.mp hb).surjective ⟨j,hrj⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hi,mul_comm]; exact Nat.lt_of_le_of_lt hl' (by omega)⟩,by rw [hi]⟩
    simpa only [Finset.card_range] using (Finset.card_le_card hh).trans (Finset.card_image_le)
  by_contra! h
  have hh : r*N ≤ 32*M*M*((∑ i, A i)+(∑ i, B i)) := by
    calc
      _ ≤ G.card * (8*M) * N := Nat.mul_le_mul_right _ (ht.trans (Nat.mul_le_mul_right _ hG))
      _ = 8*M*(∑ _i ∈ G, N) := by simp; ring
      _ ≤ 8*M*(∑ i ∈ G, 4*M*(A i+B i)) :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i hi => h i (Finset.mem_filter.mp hi).2)
      _ ≤ 8*M*(∑ i, 4*M*(A i+B i)) := Nat.mul_le_mul_left _
        (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib]; ring
  have hle := Nat.mul_le_mul_left 2 hh
  nlinarith only [hle,hA,hB]

end ERRaise
end
