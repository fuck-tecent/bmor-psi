import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part009

section

noncomputable def SqMxBox {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℝ) :
    Finset (ι → ℤ) := Fintype.piFinset (fun i => Finset.Icc (-⌊N i⌋) ⌊N i⌋)

theorem SqMxBoxMem {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ℝ} {x : ι → ℤ} :
    x ∈ SqMxBox N ↔ ∀ i, |(x i : ℝ)| ≤ N i := by
  rw [SqMxBox, Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  rw [Finset.mem_Icc, neg_le, Int.le_floor, Int.le_floor, Int.cast_neg, abs_le]
  simp only [neg_le]

theorem SqMxBoxCard {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ℝ}
    (hN : ∀ i, 1 ≤ N i) :
    ((SqMxBox N).card : ℝ) ≤ ∏ i, 3 * N i := by
  rw [SqMxBox, Fintype.card_piFinset, Nat.cast_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
  intro i _
  rw [Int.card_Icc]
  have h0 : 0 ≤ ⌊N i⌋ := Int.floor_nonneg.mpr (by linarith [hN i])
  have he : (((⌊N i⌋ + 1 - -⌊N i⌋).toNat : ℕ) : ℝ) = (⌊N i⌋ : ℝ) + 1 - -⌊N i⌋ := by
    have hi := Int.toNat_of_nonneg (show 0 ≤ ⌊N i⌋ + 1 - -⌊N i⌋ by omega)
    exact_mod_cast hi
  rw [he]
  linarith [hN i, Int.floor_le (N i)]

noncomputable def SqMxBin {ι : Type*} (D : ℤ) (v : ℝ) (c : ι → ℤ) (i : ι) : ℤ :=
  ⌊(c i : ℝ) / (v * |(D : ℝ)|)⌋

theorem SqMxBinMem {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℤ} {v : ℝ} {c : ι → ℤ}
    (hd : D ≠ 0) (hv : 0 < v) (hv' : v ≤ 1) (hc : ∀ i, |c i| ≤ |D|) :
    SqMxBin D v c ∈ SqMxBox (fun _ => 2 / v) := by
  apply SqMxBoxMem.mpr
  intro i
  have hd' : 0 < |(D : ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
  let t := (c i : ℝ) / (v * |(D : ℝ)|)
  have ht : |t| ≤ 1 / v := by
    dsimp [t]
    rw [abs_div, abs_of_pos (mul_pos hv hd'), div_le_iff₀ (mul_pos hv hd'),
      ← mul_assoc, div_mul_cancel₀ _ hv.ne', one_mul]
    exact_mod_cast hc i
  have h1 : 1 ≤ 1 / v := (le_div_iff₀ hv).mpr (by simpa using hv')
  have h2 : 2 / v = 1 / v + 1 / v := by ring
  change |(⌊t⌋ : ℝ)| ≤ 2 / v
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one t], by linarith [Int.floor_le t]⟩

theorem SqMxBinNear {ι : Type*} {D : ℤ} {v : ℝ} {a b : ι → ℤ}
    (hd : D ≠ 0) (hv : 0 < v) (he : SqMxBin D v a = SqMxBin D v b) (i : ι) :
    |((a i - b i : ℤ) : ℝ)| ≤ v * |(D : ℝ)| := by
  have hd' : 0 < |(D : ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
  let s := v * |(D : ℝ)|
  have hs : 0 < s := mul_pos hv hd'
  have hei : ⌊(a i : ℝ) / s⌋ = ⌊(b i : ℝ) / s⌋ := congrFun he i
  have hclose : |(a i : ℝ) / s - (b i : ℝ) / s| ≤ 1 := by
    have ha := Int.floor_le ((a i : ℝ) / s)
    have ha' := Int.lt_floor_add_one ((a i : ℝ) / s)
    rw [hei] at ha ha'
    exact abs_sub_le_iff.mpr ⟨by linarith [Int.floor_le ((b i : ℝ) / s)],
      by linarith [Int.lt_floor_add_one ((b i : ℝ) / s)]⟩
  rw [← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul] at hclose
  rw [Int.cast_sub]
  exact hclose



theorem SqMxFiberPack {G β : Type*} [AddCommGroup G]
    (T S : Finset G) (f : G → β) (C : Finset β) (B : Finset G)
    (hC : ∀ x ∈ S, f x ∈ C)
    (hB : ∀ r ∈ T, ∀ x ∈ S, ∀ y ∈ S, f x = f y → r + (x - y) ∈ B)
    (hsep : ∀ r ∈ T, ∀ s ∈ T, ∀ x ∈ S, ∀ y ∈ S,
      f x = f y → r + x = s + y → r = s) :
    T.card * S.card ≤ C.card * B.card := by
  classical
  have hs := Finset.card_eq_sum_card_fiberwise (s := S) (t := C) (f := f)
    (fun x hx => hC x hx)
  rw [hs, Finset.mul_sum, ← Finset.sum_const_nat (s := C) (f := fun _ => B.card)
    (m := B.card) (fun _ _ => rfl)]
  apply Finset.sum_le_sum
  intro c _
  let F := S.filter (fun x => f x = c)
  change T.card * F.card ≤ B.card
  by_cases hn : F.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hn
    obtain ⟨hxS, hxf⟩ := Finset.mem_filter.mp hx₀
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun z => z.1 + (z.2 - x₀))
    · rintro ⟨r, x⟩ h
      obtain ⟨hr, hx⟩ := Finset.mem_product.mp h
      obtain ⟨hx', hfx⟩ := Finset.mem_filter.mp hx
      exact hB r hr x hx' x₀ hxS (hfx.trans hxf.symm)
    · rintro ⟨r, x⟩ h ⟨s, y⟩ h' he
      obtain ⟨hr, hx⟩ := Finset.mem_product.mp h
      obtain ⟨hs', hy⟩ := Finset.mem_product.mp h'
      obtain ⟨hx', hfx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy', hfy⟩ := Finset.mem_filter.mp hy
      change r + (x - x₀) = s + (y - x₀) at he
      rw [← add_sub_assoc, ← add_sub_assoc] at he
      have he' := sub_left_inj.mp he
      have hrs := hsep r hr s hs' x hx' y hy' (hfx.trans hfy.symm) he'
      subst s
      exact Prod.ext rfl (add_left_cancel he')
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp



theorem SqMxBinPack {ι : Type*} [Fintype ι] {v : ℝ} {N : ι → ℝ}
    {S T : Finset (ι → ℤ)} {H D : ℤ} {w : ι → ι → ℤ} {a : (ι → ℤ) → ι → ℤ}
    (hf : SqMxFrame S H D w a) (hv : 0 < v) (hv' : v ≤ 1)
    (hN : ∀ i, 1 ≤ v * N i)
    (hS : ∀ x ∈ S, ∀ i, |(x i : ℝ)| ≤ 2 * N i)
    (hT : ∀ r ∈ T, ∀ i, |(r i : ℝ)| ≤ v * N i)
    (hsep : ∀ r ∈ T, ∀ s ∈ T, ∀ x ∈ S, ∀ y ∈ S,
      (∀ j, |((a x j - a y j : ℤ) : ℝ)| ≤ v * |(D : ℝ)|) → r + x = s + y → r = s) :
    (T.card : ℝ) * (S.card : ℝ) ≤
      (18 * (1 + 2 * (Fintype.card ι : ℝ))) ^ Fintype.card ι * ∏ i, N i := by
  classical
  let k := (Fintype.card ι : ℝ)
  let f := fun x => SqMxBin D v (a x)
  let C := SqMxBox (ι := ι) (fun _ => 2 / v)
  let B := SqMxBox (fun i => (1 + 2 * k) * (v * N i))
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hn (i : ι) : 0 < N i := pos_of_mul_pos_right (by linarith [hN i] : 0 < v * N i) hv.le
  have hc : ∀ x ∈ S, f x ∈ C := fun x hx => SqMxBinMem hf.1 hv hv' (hf.2.2.2 x hx).1
  have hb : ∀ r ∈ T, ∀ x ∈ S, ∀ y ∈ S, f x = f y → r + (x - y) ∈ B := by
    intro r hr x hx y hy he
    have hrel := SqMxSubtractRelations (hf.2.2.2 x hx).2 (hf.2.2.2 y hy).2
    apply SqMxBoxMem.mpr
    intro i
    have hxy := SqMxScaleInt hf.1 hv.le (show 0 ≤ 2 * N i by have := hn i; positivity)
      (SqMxBinNear hf.1 hv he) hrel i (fun j => hS _ (hf.2.2.1 j) i)
    rw [Pi.add_apply, Int.cast_add]
    refine (abs_add_le _ _).trans ((add_le_add (hT _ hr i) hxy).trans ?_)
    dsimp [k]
    exact le_of_eq (by ring)
  have hcount := SqMxFiberPack T S f C B hc hb (fun r hr s hs x hx y hy he =>
    hsep r hr s hs x hx y hy (SqMxBinNear hf.1 hv he))
  have hC : (C.card : ℝ) ≤ (6 / v) ^ Fintype.card ι := by
    have h := SqMxBoxCard (ι := ι) (N := fun _ => 2 / v) (fun _ =>
      (le_div_iff₀ hv).mpr (by linarith))
    rw [Finset.prod_const, Finset.card_univ, show 3 * (2 / v) = 6 / v by ring] at h
    exact h
  have hB : (B.card : ℝ) ≤ (3 * (1 + 2 * k) * v) ^ Fintype.card ι * ∏ i, N i := by
    have h := SqMxBoxCard (N := fun i => (1 + 2 * k) * (v * N i))
      (fun i => one_le_mul_of_one_le_of_one_le (by linarith) (hN i))
    simp only [← mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at h
    simpa [mul_pow, mul_assoc] using h
  calc
    _ ≤ (C.card : ℝ) * (B.card : ℝ) := by exact_mod_cast hcount
    _ ≤ _ := (mul_le_mul hC hB (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq (by
      rw [← mul_assoc, ← mul_pow]
      change _ = (18 * (1 + 2 * k)) ^ Fintype.card ι * ∏ i, N i
      rw [show 6 / v * (3 * (1 + 2 * k) * v) = 18 * (1 + 2 * k) by field_simp; ring]))

end




section
open Finset
open scoped Classical BigOperators

variable {G : Type} [AddCommGroup G] [DecidableEq G] {k : ℕ}

lemma sqMPacketReps (a : Fin k → G) (s : G) (M W : ℕ) :
    ∃ T ⊆ sqMVec (Fin k) M, sqMVol a s M W ≤ 6*(T.card:ℝ) ∧
       ∀ x ∈ T, ∀ y ∈ T, sqMNear s W (sqMForm a x) (sqMForm a y) → x=y := by
  obtain ⟨A,hA,hsep,hc⟩ := sqMPack s W ((sqMVec (Fin k) M).image (sqMForm a))
  have hu := sqMPackUpper (AddMonoidHom.id G) le_rfl hc
  change (sqMPacket a s M W).card ≤ A.card * (2*(3*W)+1) at hu
  choose! p hp he using fun (x : G) (hx : x ∈ A) => mem_image.mp (hA hx)
  have hi : Set.InjOn p (A:Set G) :=
    fun x hx y hy h => (he x hx).symm.trans ((congrArg (sqMForm a) h).trans (he y hy))
  refine ⟨A.image p,image_subset_iff.mpr hp,?_,?_⟩
  · rw [card_image_of_injOn hi]
    refine (div_le_iff₀ (by positivity : 0 < (W:ℝ)+1)).mpr ?_
    have hi' : A.card * (2*(3*W)+1) ≤ 6*A.card*(W+1) := by
      rw [mul_comm 6, mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast hu.trans hi'
  · intro x hx y hy hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    rw [he _ hu,he _ hv] at hn
    obtain ⟨r,hr,he'⟩ := hn
    exact congrArg p (hsep _ hu _ hv r hr he')

def sqMFrameNear (a : Fin k → G) (s : G) (W : ℕ)
    (S : Finset (Fin k → ℤ)) (D : ℤ)
    (p : (Fin k → ℤ) → Fin k → ℤ) (v : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S,
    (∀ i, |((p x i - p y i:ℤ):ℝ)| ≤ v * |(D:ℝ)|) →
      sqMNear s W (sqMForm a x) (sqMForm a y)

noncomputable def sqMFramePrice (k : ℕ) : ℝ := (18*(1+2*(k:ℝ)))^k

lemma sqMContract {a : Fin k → G} {s : G} {W N M : ℕ}
    {S : Finset (Fin k → ℤ)} {D H : ℤ} {w : Fin k → Fin k → ℤ}
    {p : (Fin k → ℤ) → Fin k → ℤ} {v : ℝ}
    (hf : SqMxFrame S H D w p) (hv : 0 < v) (hv' : v ≤ 1) (hm : 1 ≤ M)
    (he : (M:ℝ) = v*N) (hs : S ⊆ sqMVec (Fin k) (2*N))
    (hnear : sqMFrameNear a s W S D p v) :
    sqMVol a s M W * S.card ≤ 6*sqMFramePrice k*(N:ℝ)^k := by
  obtain ⟨T,ht,hvol,hsep⟩ := sqMPacketReps a s M W
  have hh : (T.card:ℝ)*S.card ≤ sqMFramePrice k * (N:ℝ)^k := by
    refine le_trans (SqMxBinPack (N:=fun _ => (N:ℝ)) (T:=T) hf hv hv' ?_ ?_ ?_ ?_) ?_
    · intro i
      rw [←he]
      exact_mod_cast hm
    · intro x hx i
      exact_mod_cast sqMVecSpec.mp (hs hx) i
    · intro x hx i
      rw [←he]
      exact_mod_cast sqMVecSpec.mp (ht hx) i
    · intro r hr t ht' x hx y hy hp hrt
      apply hsep _ hr _ ht'
      have hi := sqMNearSymm (hnear x hx y hy hp)
      unfold sqMNear
      rw [show sqMForm a r - sqMForm a t = sqMForm a y - sqMForm a x from by
        rw [← map_sub,← map_sub]
        exact congrArg _ (by rw [sub_eq_sub_iff_add_eq_add,hrt,add_comm])]
      exact hi
    · simp [sqMFramePrice]
  refine (mul_le_mul_of_nonneg_right hvol (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)
end





section
open Finset
open scoped Classical BigOperators

variable {G : Type} [AddCommGroup G] {ι : Type} [Fintype ι]

structure sqMCorrected (S : Finset (ι → ℤ)) (a : ι → G) (s : G) (π : G →+ UnitAddCircle)
    (W : ℕ) (χ : (ι → ℤ) → G) (e : (ι → ℤ) → ℤ) : Prop where
  split : ∀ x ∈ S, sqMForm a x = χ x + e x • s
  bounded : ∀ x ∈ S, |e x| ≤ (W:ℤ)
  pure : ∀ x ∈ S, π (χ x) = 0

def sqMDetect (π : G →+ UnitAddCircle) (s : G) (B : ℤ) : Prop :=
  ∀ c : ℤ, |c| ≤ B → π (c • s) = 0 → c = 0

lemma sqMDetectOfScalar {π : G →+ UnitAddCircle} {s : G} {B : ℤ} {t : ℝ}
    (ht : 0 < t) (hπ : π s = (t:UnitAddCircle)) (hsmall : (B:ℝ)*t < 1) :
    sqMDetect π s B := by
  intro c hc h
  rw [map_zsmul,hπ,←AddCircle.coe_zsmul,zsmul_eq_mul] at h
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp h
  rw [zsmul_eq_mul,mul_one] at hn
  have hh : |(n:ℝ)| < 1 := by
    rw [hn,abs_mul,abs_of_pos ht]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ht.le) hsmall
  have h0 := SqMxIntegralNear hh
  rw [h0,Int.cast_zero] at hn
  exact_mod_cast (mul_eq_zero.mp hn.symm).resolve_right ht.ne'

lemma sqMCorrectedExact {S : Finset (ι → ℤ)} {a : ι → G} {s : G} {π : G →+ UnitAddCircle}
    {W : ℕ} {χ : (ι → ℤ) → G} {e : (ι → ℤ) → ℤ} {H D : ℤ}
    (h : sqMCorrected S a s π W χ e)
    (hd : sqMDetect π s (((Fintype.card ι:ℤ)+1)*H*W))
    {x : ι → ℤ} {w : ι → ι → ℤ} {v : ι → ℤ}
    (hx : x ∈ S) (hw : ∀ j, w j ∈ S)
    (hD : |D| ≤ H) (hv : ∀ j, |v j| ≤ H)
    (hr : D • x = ∑ j, v j • w j) :
    D • χ x = ∑ j, v j • χ (w j) := by
  let c := D*e x - ∑ j, v j * e (w j)
  have he : c • s = ∑ j, v j • χ (w j) - D • χ x := by
    have hh := congrArg (sqMForm a) hr
    simp only [map_zsmul,map_sum,h.split _ hx,h.split _ (hw _),
      smul_add,smul_smul,sum_add_distrib] at hh
    unfold c
    rw [sub_smul,sum_smul,sub_eq_sub_iff_add_eq_add]
    simpa [add_comm, add_left_comm, add_assoc] using hh
  have hp : π (c • s) = 0 := by
    rw [he,map_sub,map_sum,map_zsmul,h.pure x hx,smul_zero,sub_zero]
    exact sum_eq_zero fun j _ => by rw [map_zsmul,h.pure _ (hw j),smul_zero]
  have hc : |c| ≤ ((Fintype.card ι:ℤ)+1)*H*W := by
    have hh := (abs_nonneg _).trans hD
    refine (abs_sub _ _).trans ?_
    have h1 : |D*e x| ≤ H*W := by
      rw [abs_mul]
      exact mul_le_mul hD (h.bounded _ hx) (abs_nonneg _) hh
    have h2 : |∑ j, v j*e (w j)| ≤ ∑ _j : ι, H*(W:ℤ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hv j) (h.bounded _ (hw j)) (abs_nonneg _) hh
    rw [sum_const,card_univ,nsmul_eq_mul] at h2
    linarith only [h1,h2]
  rw [hd c hc hp,zero_smul] at he
  exact (sub_eq_zero.mp he.symm).symm

end




section


noncomputable def SqMxMod : ℝ →+ UnitAddCircle :=
  AddMonoidHom.mk' (fun t : ℝ => (t : UnitAddCircle)) (AddCircle.coe_add (1 : ℝ))

theorem SqMxModZero {x : ℝ} : SqMxMod x = 0 ↔ ∃ z : ℤ, x = (z : ℝ) := by
  change (x : UnitAddCircle) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, eq_comm]

theorem SqMxModNorm (x : ℝ) : ‖SqMxMod x‖ ≤ |x| := by
  change ‖(x : UnitAddCircle)‖ ≤ |x|
  simpa only [Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) (m := x))

theorem SqMxCenterExists (x : UnitAddCircle) :
    ∃ r : ℝ, SqMxMod r = x ∧ |r| = ‖x‖ := by
  induction x using QuotientAddGroup.induction_on with
  | _ y =>
    have h : SqMxMod (round y : ℝ) = 0 := SqMxModZero.mpr ⟨_, rfl⟩
    refine ⟨y - (round y : ℝ), ?_, UnitAddCircle.norm_eq.symm⟩
    rw [map_sub, h, sub_zero]
    rfl


noncomputable def SqMxCenter (x : UnitAddCircle) : ℝ := (SqMxCenterExists x).choose

theorem SqMxCenterMod (x : UnitAddCircle) : SqMxMod (SqMxCenter x) = x :=
  (SqMxCenterExists x).choose_spec.1

theorem SqMxCenterAbs (x : UnitAddCircle) : |SqMxCenter x| = ‖x‖ :=
  (SqMxCenterExists x).choose_spec.2

theorem SqMxCenterHalf (x : UnitAddCircle) : |SqMxCenter x| ≤ 1 / 2 := by
  rw [SqMxCenterAbs]
  simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := x) one_ne_zero

noncomputable def SqMxLift {J : Type*} (x : J → UnitAddCircle) (j : J) : ℝ := SqMxCenter (x j)

noncomputable def SqMxMass {J : Type*} [Fintype J] (x : J → ℝ) := ∑ j, (x j) ^ 2

noncomputable def SqMxSupport {J : Type*} [Fintype J] (x : J → ℝ) : Finset J :=
  Finset.univ.filter fun j => x j ≠ 0

def SqMxIntegral {J : Type*} (x : J → ℝ) : Prop := ∀ j, ∃ z : ℤ, x j = (z : ℝ)

theorem SqMxSupportMem {J : Type*} [Fintype J] {x : J → ℝ} {j : J} :
    j ∈ SqMxSupport x ↔ x j ≠ 0 := by simp [SqMxSupport]

theorem SqMxSupportLeMass {J : Type*} [Fintype J] {x : J → ℝ}
    (hi : SqMxIntegral x) : ((SqMxSupport x).card : ℝ) ≤ SqMxMass x := by
  calc
    _ = ∑ _j ∈ SqMxSupport x, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ SqMxSupport x, (x j) ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨z, hz⟩ := hi j
      have h : z ≠ 0 := by
        intro he
        exact (SqMxSupportMem.mp hj) (by simp [hz, he])
      have h1 : 1 ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs h
      rw [hz, ← sq_abs]
      exact one_le_pow₀ h1
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem SqMxIntegralTiny {J : Type*} [Fintype J] {x : J → ℝ}
    (hi : SqMxIntegral x) (h : SqMxMass x < 1) : x = 0 := by
  have hh : ((SqMxSupport x).card : ℝ) < 1 := (SqMxSupportLeMass hi).trans_lt h
  have hz : (SqMxSupport x).card < 1 := by exact_mod_cast hh
  have hs : SqMxSupport x = ∅ := Finset.card_eq_zero.mp (by omega)
  ext j
  by_contra hn
  have hmem : j ∈ SqMxSupport x := SqMxSupportMem.mpr hn
  simp [hs] at hmem


noncomputable def SqMxCombine {A J : Type*} [Fintype A] (l : A → ℤ)
    (b : A → J → ℝ) : J → ℝ := ∑ a, (l a : ℝ) • b a

theorem SqMxCombineApply {A J : Type*} [Fintype A] (l : A → ℤ) (b : A → J → ℝ)
    (j : J) : SqMxCombine l b j = ∑ a, (l a : ℝ) * b a j := by
  simp only [SqMxCombine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem SqMxCombineMod {A J : Type*} [Fintype A] (l : A → ℤ) (b : A → J → ℝ)
    (j : J) : SqMxMod (SqMxCombine l b j) = ∑ a, l a • SqMxMod (b a j) := by
  rw [SqMxCombineApply, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← zsmul_eq_mul, map_zsmul]


theorem SqMxRelationIntegral {A J G : Type*} [Fintype A] [AddCommGroup G]
    (Z : G →+ (J → UnitAddCircle)) (z : A → G) (l : A → ℤ)
    (hr : ∑ a, l a • z a = 0) :
    SqMxIntegral (SqMxCombine l (fun a => SqMxLift (Z (z a)))) := by
  intro j
  apply SqMxModZero.mp
  rw [SqMxCombineMod]
  have h := congrFun (congrArg Z hr) j
  simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, map_zero, Pi.zero_apply] at h
  simpa only [SqMxLift, SqMxCenterMod] using h

theorem SqMxRelationHeight {A J : Type*} [Fintype A] (z : A → J → UnitAddCircle)
    {l : A → ℤ} {H : ℤ} (h : ∀ a, |l a| ≤ H) (j : J) :
    |SqMxCombine l (fun a => SqMxLift (z a)) j| ≤ (Fintype.card A : ℝ) * (H : ℝ) := by
  rw [SqMxCombineApply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : A, (H : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      have h1 : |SqMxLift (z a) j| ≤ 1 := (SqMxCenterHalf _).trans (by norm_num)
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (by exact_mod_cast h a)
    _ = _ := by simp



theorem SqMxCombineRows {A J I : Type*} [Fintype A] [Fintype I]
    (R : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (l : A → ℤ) (b : A → J → ℝ)
    (hi : ∀ a, SqMxIntegral (R (b a))) :
    ((SqMxSupport (R (SqMxCombine l b))).card : ℝ) ≤ ∑ a, SqMxMass (R (b a)) := by
  classical
  have sub : SqMxSupport (R (SqMxCombine l b)) ⊆
      Finset.univ.biUnion (fun a => SqMxSupport (R (b a))) := by
    intro i hi'
    by_contra h
    apply SqMxSupportMem.mp hi'
    have hz (a : A) : R (b a) i = 0 := by
      by_contra hn
      exact h (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, SqMxSupportMem.mpr hn⟩)
    simp only [SqMxCombine, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hz,
      smul_zero, Finset.sum_const_zero]
  have hc := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  refine (show ((SqMxSupport (R (SqMxCombine l b))).card : ℝ) ≤
      ∑ a, ((SqMxSupport (R (b a))).card : ℝ) by exact_mod_cast hc).trans ?_
  exact Finset.sum_le_sum fun a _ => SqMxSupportLeMass (hi a)


theorem SqMxRowIntegral {J : Type*} [Fintype J] (r : J → ℤ) (x : J → UnitAddCircle)
    (h : ∑ j, r j • x j = 0) : ∃ n : ℤ, (∑ j, (r j : ℝ) * SqMxLift x j) = (n : ℝ) := by
  apply SqMxModZero.mp
  rw [map_sum]
  simpa only [SqMxLift, ← zsmul_eq_mul, map_zsmul, SqMxCenterMod] using h

end




section


def SqMxSparse (A : Type*) [Fintype A] {G J : Type*} [AddCommGroup G] [Fintype J]
    (Z : G →+ (J → UnitAddCircle)) (P : G → Prop) (H : ℤ) (m : ℕ) : Prop :=
  ∀ (z : A → G) (l : A → ℤ), (∀ a, P (z a)) → (∀ a, |l a| ≤ H) →
    ∑ a, l a • z a = 0 →
    (SqMxSupport (SqMxCombine l (fun a => SqMxLift (Z (z a))))).card ≤ m


noncomputable def SqMxRestrict {J B G : Type*} [AddCommGroup G]
    (Z : G →+ (J → UnitAddCircle)) (f : B → J) : G →+ (B → UnitAddCircle) :=
  AddMonoidHom.mk' (fun g i => Z g (f i)) (by
    intro x y
    ext i
    simp only [map_add, Pi.add_apply])

theorem SqMxSupportSplit {J B E : Type*} [Fintype J] [Fintype B] [Fintype E]
    (f : B → J) (g : E → J) (cover : ∀ i, (∃ j, f j = i) ∨ ∃ j, g j = i)
    (x : J → ℝ) :
    (SqMxSupport x).card ≤ (SqMxSupport (x ∘ f)).card + (SqMxSupport (x ∘ g)).card := by
  classical
  have h : SqMxSupport x ⊆
      (SqMxSupport (x ∘ f)).image f ∪ (SqMxSupport (x ∘ g)).image g := by
    intro i hi
    have hn := SqMxSupportMem.mp hi
    rcases cover i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨j, SqMxSupportMem.mpr hn, rfl⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j, SqMxSupportMem.mpr hn, rfl⟩))
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

theorem SqMxCombineRestrict {A G J U : Type*} [Fintype A] [AddCommGroup G]
    (Z : G →+ (J → UnitAddCircle)) (z : A → G) (l : A → ℤ) (q : U → J) :
    SqMxCombine l (fun a => SqMxLift (Z (z a))) ∘ q =
      SqMxCombine l (fun a => SqMxLift (SqMxRestrict Z q (z a))) := by
  ext i
  rw [Function.comp_apply, SqMxCombineApply, SqMxCombineApply]
  rfl

theorem SqMxSparseJoin {A G J B E : Type*} [Fintype A] [AddCommGroup G]
    [Fintype J] [Fintype B] [Fintype E]
    (Z : G →+ (J → UnitAddCircle)) {P : G → Prop} {H : ℤ} {mB mE : ℕ}
    (f : B → J) (g : E → J) (cover : ∀ i, (∃ j, f j = i) ∨ ∃ j, g j = i)
    (hb : SqMxSparse A (SqMxRestrict Z f) P H mB)
    (he : SqMxSparse A (SqMxRestrict Z g) P H mE) :
    SqMxSparse A Z P H (mB + mE) := by
  intro z l hp hl hr
  refine (SqMxSupportSplit f g cover _).trans ?_
  rw [SqMxCombineRestrict, SqMxCombineRestrict]
  exact Nat.add_le_add (hb z l hp hl hr) (he z l hp hl hr)



def SqMxDecode {J B I : Type*} [Fintype J] [Fintype I] (R : (J → ℝ) →ₗ[ℝ] (I → ℝ))
    (f : B → J) (C : Finset (B → ℝ)) (L U : ℝ) (m : ℕ) : Prop :=
  ∀ x : J → ℝ, SqMxIntegral x → (∀ i, |x i| ≤ L) → x ∘ f ∈ C →
    ((SqMxSupport (R x)).card : ℝ) ≤ U → (SqMxSupport x).card ≤ m




theorem SqMxDecodeFromHalves {J B E I : Type*} [Fintype J] [Fintype I]
    [Fintype B] [Fintype E] {R : (J → ℝ) →ₗ[ℝ] (I → ℝ)}
    {RB : (B → ℝ) →ₗ[ℝ] (I → ℝ)} {RE : (E → ℝ) →ₗ[ℝ] (I → ℝ)}
    {C : Finset (B → ℝ)} {L U : ℝ} {mB mE : ℕ} (f : B → J) (g : E → J)
    (cover : ∀ i, (∃ j, f j = i) ∨ ∃ j, g j = i)
    (splitR : ∀ x, R x = RB (x ∘ f) + RE (x ∘ g))
    (hE : ∀ b ∈ C, ∀ e : E → ℝ, SqMxIntegral e → (∀ i, |e i| ≤ L) →
      ((SqMxSupport (RE e - (-RB b))).card : ℝ) ≤ U → (SqMxSupport e).card ≤ mE)
    (hB : ∀ e : E → ℝ, SqMxIntegral e → (∀ i, |e i| ≤ L) → (SqMxSupport e).card ≤ mE →
      ∀ b ∈ C, SqMxIntegral b → (∀ i, |b i| ≤ L) →
        ((SqMxSupport (RB b - (-RE e))).card : ℝ) ≤ U → (SqMxSupport b).card ≤ mB) :
    SqMxDecode R f C L U (mB + mE) := by
  intro x hi hL hc hu
  rw [splitR] at hu
  have he := hE _ hc (x ∘ g) (fun i => hi (g i)) (fun i => hL (g i))
    (by rwa [sub_neg_eq_add, add_comm])
  have hb := hB (x ∘ g) (fun i => hi (g i)) (fun i => hL (g i)) he _ hc
    (fun i => hi (f i)) (fun i => hL (f i)) (by rwa [sub_neg_eq_add])
  exact (SqMxSupportSplit f g cover x).trans (Nat.add_le_add hb he)




theorem SqMxSparseOfDecode {A G J B I : Type*} [Fintype A] [AddCommGroup G] [Fintype J]
    [Fintype I] {Z : G →+ (J → UnitAddCircle)} {P : G → Prop} {H : ℤ} {m : ℕ}
    {R : (J → ℝ) →ₗ[ℝ] (I → ℝ)} {f : B → J} {C : Finset (B → ℝ)}
    {M K U : ℝ} (hk : 0 ≤ K) (hbudget : (Fintype.card A : ℝ) * (K * M) ≤ U)
    (hsize : ∀ g, P g → SqMxMass (SqMxLift (Z g)) ≤ M)
    (hint : ∀ g, P g → SqMxIntegral (R (SqMxLift (Z g))))
    (hop : ∀ x, SqMxMass (R x) ≤ K * SqMxMass x)
    (hlist : ∀ (z : A → G) (l : A → ℤ), (∀ a, P (z a)) → (∀ a, |l a| ≤ H) →
      SqMxCombine l (fun a => SqMxLift (Z (z a))) ∘ f ∈ C)
    (hdec : SqMxDecode R f C ((Fintype.card A : ℝ) * (H : ℝ)) U m) :
    SqMxSparse A Z P H m := by
  intro z l hp hl hr
  apply hdec _ (SqMxRelationIntegral Z z l hr) (SqMxRelationHeight (fun a => Z (z a)) hl)
    (hlist z l hp hl)
  refine (SqMxCombineRows R l _ (fun a => hint (z a) (hp a))).trans ?_
  calc
    _ ≤ ∑ _a : A, K * M := Finset.sum_le_sum (fun a _ =>
      (hop _).trans (mul_le_mul_of_nonneg_left (hsize _ (hp a)) hk))
    _ = (Fintype.card A : ℝ) * (K * M) := by simp
    _ ≤ _ := hbudget



theorem SqMxSparsePair {ι G J : Type*} [Fintype ι] [AddCommGroup G] [Fintype J]
    {Z : G →+ (J → UnitAddCircle)} {P : G → Prop} {H D : ℤ} {m : ℕ}
    {x y : G} {w : ι → G} {a : ι → ℤ}
    (hsp : SqMxSparse (Option (Option ι)) Z P H m)
    (hx : P x) (hy : P y) (hw : ∀ j, P (w j))
    (hd : |D| ≤ H) (ha : ∀ j, |a j| ≤ H)
    (hr : D • (x - y) = ∑ j, a j • w j) :
    ∃ E : Finset J, E.card ≤ m ∧ ∀ u ∉ E,
      (D : ℝ) * (SqMxLift (Z x) u - SqMxLift (Z y) u) =
        ∑ j, (a j : ℝ) * SqMxLift (Z (w j)) u := by
  let z : Option (Option ι) → G
    | none => x
    | some none => y
    | some (some j) => w j
  let l : Option (Option ι) → ℤ
    | none => D
    | some none => -D
    | some (some j) => -a j
  have hz : ∀ i, P (z i) := by
    rintro (_ | (_ | j))
    · exact hx
    · exact hy
    · exact hw j
  have hl : ∀ i, |l i| ≤ H := by
    rintro (_ | (_ | j))
    · exact hd
    · simpa only [l, abs_neg] using hd
    · simpa only [l, abs_neg] using ha j
  have he : ∑ i, l i • z i = 0 := by
    rw [Fintype.sum_option, Fintype.sum_option]
    simp only [l, z, neg_smul, Finset.sum_neg_distrib, ← hr, smul_sub]
    abel
  refine ⟨_, hsp z l hz hl he, ?_⟩
  intro u hu
  have hu' := not_not.mp (mt SqMxSupportMem.mpr hu)
  rw [SqMxCombineApply, Fintype.sum_option, Fintype.sum_option] at hu'
  simp only [l, z, Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at hu'
  rw [mul_sub]
  linarith

end




section
open Finset
open scoped Classical BigOperators

variable {G J : Type} [AddCommGroup G] [Fintype J] {k : ℕ}

def sqMIsolate (π : G →+ UnitAddCircle) (Z : G →+ (J → UnitAddCircle))
    (m : ℕ) (u : ℝ) : Prop :=
  ∀ c : G, π c = 0 → ∀ E : Finset J, E.card ≤ m → (∀ j ∉ E, ‖Z c j‖ ≤ u) → c = 0

lemma sqMSparseExact {π : G →+ UnitAddCircle} {Z : G →+ (J → UnitAddCircle)}
    {P : G → Prop} {m : ℕ} {v : ℝ} {D H : ℤ}
    (hsp : SqMxSparse (Option (Option (Fin k))) Z P H m)
    (hiso : sqMIsolate π Z m ((k:ℝ)*v*(1/2))) (hv : 0 ≤ v) (hv' : v ≤ 1)
    {x y : G} {w : Fin k → G} {a : Fin k → ℤ}
    (hx : P x) (hy : P y) (hw : ∀ j, P (w j)) (he : π (x-y)=0)
    (hd : D ≠ 0) (hD : |D| ≤ H) (ha : ∀ i, |(a i:ℝ)| ≤ v * |(D:ℝ)|)
    (hrel : D • (x-y) = ∑ j, a j • w j) : x=y := by
  have ha' (j : Fin k) : |a j| ≤ H := by
    refine le_trans ?_ hD
    exact_mod_cast (ha j).trans (mul_le_of_le_one_left (abs_nonneg _) hv')
  obtain ⟨E,hE,hnear⟩ := SqMxSparsePair hsp hx hy hw hD ha' hrel
  apply sub_eq_zero.mp
  apply hiso _ he E hE
  intro j hj
  have hh := SqMxScaleBound hd hv (by norm_num : (0:ℝ) ≤ 1/2) ha
    (w:=fun i => SqMxLift (Z (w i)) j) (fun i => SqMxCenterHalf _) (hnear _ hj)
  rw [Fintype.card_fin] at hh
  have h1 := (SqMxModNorm _).trans hh
  simp only [SqMxLift,map_sub,SqMxCenterMod] at h1
  rwa [map_sub,Pi.sub_apply]

lemma sqMFrameSparse {S : Finset (Fin k → ℤ)} {a : Fin k → G} {s : G}
    {π : G →+ UnitAddCircle} {Z : G →+ (J → UnitAddCircle)}
    {P : G → Prop} {m W : ℕ} {v : ℝ} {D H : ℤ}
    {w : Fin k → Fin k → ℤ} {p : (Fin k → ℤ) → Fin k → ℤ}
    {χ : (Fin k → ℤ) → G} {e : (Fin k → ℤ) → ℤ}
    (hf : SqMxFrame S H D w p)
    (h : sqMCorrected S a s π W χ e)
    (hd : sqMDetect π s (((k:ℤ)+1)*H*W))
    (hp : ∀ x ∈ S, P (χ x))
    (hsp : SqMxSparse (Option (Option (Fin k))) Z P H m)
    (hiso : sqMIsolate π Z m ((k:ℝ)*v*(1/2))) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    sqMFrameNear a s W S D p v := by
  have hd' : sqMDetect π s (((Fintype.card (Fin k):ℤ)+1)*H*W) := by simpa using hd
  have hh (x : Fin k → ℤ) (hx : x ∈ S) :
      D • χ x = ∑ i, p x i • χ (w i) :=
    sqMCorrectedExact h hd' hx hf.2.2.1 hf.2.1
      (fun i => ((hf.2.2.2 x hx).1 i).trans hf.2.1) (hf.2.2.2 x hx).2
  intro x hx y hy ha
  have he := sqMSparseExact hsp hiso hv hv' (hp x hx) (hp y hy)
    (w:=χ ∘ w) (fun i => hp _ (hf.2.2.1 i))
    (by rw [map_sub,h.pure x hx,h.pure y hy,sub_zero]) hf.1 hf.2.1
    (a:=fun j => p x j - p y j) ha (SqMxSubtractRelations (hh x hx) (hh y hy))
  refine ⟨e x-e y, (abs_sub _ _).trans ?_, ?_⟩
  · have := h.bounded x hx
    have := h.bounded y hy
    omega
  · rw [h.split x hx,h.split y hy,he,sub_smul]
    abel
end



section
open Finset
open scoped Classical

variable {G J I K : Type} [AddCommGroup G] [Fintype J]

lemma sqMIsolateOfRobust {π : G →+ UnitAddCircle} {Z : G →+ (J → UnitAddCircle)}
    {m : ℕ} {u C L : ℝ} {R : I → J → ℤ} {A : K → J → ℤ}
    (hrob : SqAnRobust R m C) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hsmall : L * (C * (Fintype.card J * u^2)) < 1)
    (hres : ∀ c, π c = 0 → ∀ i, SqAnDot (R i) (Z c) = 0)
    (hker : ∀ c, π c = 0 → ∀ i, SqAnDot (A i) (Z c) = 0)
    (hsize : ∀ i, ∑ j, (A i j : ℝ)^2 ≤ L)
    (hinv : ∀ x : J → ℝ, (∀ i, SqAnDot (A i) x = 0) → x = 0)
    (hdet : ∀ c, π c = 0 → Z c = 0 → c = 0) :
    sqMIsolate π Z m u := by
  intro c hπ E hE h
  have hm : SqAnMass (Z c) ≤ C * (Fintype.card J * u^2) := by
    refine (hrob _ (hres c hπ) E hE).trans (mul_le_mul_of_nonneg_left ?_ hc)
    calc
      _ ≤ ∑ _j ∈ Eᶜ, u^2 :=
        sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) (h j (mem_compl.mp hj)) _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ Eᶜ) (sq_nonneg _)
  have he : SqMxLift (Z c) = 0 := by
    apply hinv
    intro i
    obtain ⟨n,hn⟩ := SqMxRowIntegral _ _ (hker c hπ i)
    have hlt : (n:ℝ)^2 < 1 := by
      rw [← hn]
      have hmass : ∑ j, (SqMxLift (Z c) j)^2 = SqAnMass (Z c) := by
        exact sum_congr rfl fun j _ => by rw [SqMxLift, ← sq_abs, SqMxCenterAbs]
      refine lt_of_le_of_lt (sum_mul_sq_le_sq_mul_sq _ _ _) ?_
      rw [hmass]
      exact lt_of_le_of_lt (mul_le_mul (hsize _) hm
        (sum_nonneg fun _ _ => sq_nonneg _) hl) hsmall
    have hz : n = 0 := SqMxIntegralNear (by nlinarith [sq_abs (n:ℝ)])
    rw [SqAnDot_apply,hn,hz,Int.cast_zero]
  apply hdet c hπ
  funext j
  have hh := congrArg (fun x : J → ℝ => SqMxMod (x j)) he
  simpa only [SqMxLift,SqMxCenterMod,Pi.zero_apply,map_zero] using hh

end




section
open Finset Matrix
open scoped BigOperators Classical

variable {J : Type} [Fintype J] [DecidableEq J] {m q r d : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ}

def sqMDotChar (a : J → UnitAddCircle) : (J → ℤ) →+ UnitAddCircle where
  toFun w := SqAnDot w a
  map_zero' := by simp [SqAnDot]
  map_add' x y := by simp [SqAnDot,add_smul,sum_add_distrib]

lemma sqMDotChar_annihilates {a : J → UnitAddCircle}
    (ha : ∀ i, SqAnDot (A i) a = 0) :
    SqTwRows A ≤ (sqMDotChar a).toIntLinearMap.ker := by
  intro x hx
  obtain ⟨w,rfl⟩ := SqTwRows_mem.mp hx
  change SqAnDot (w ᵥ* A) a = 0
  have he : SqAnDot (w ᵥ* A) a = ∑ i, w i • SqAnDot (A i) a := by
    simp only [SqAnDot,vecMul,dotProduct,sum_smul,mul_smul,Finset.smul_sum]
    rw [sum_comm]
  simp [he,ha]

lemma sqMCodeChar_lift {a : J → UnitAddCircle} (ha : ∀ i, SqAnDot (A i) a = 0) :
    ∃ b : SqTwQuot A →+ UnitAddCircle,
      ∀ w : J → ℤ, b (Submodule.Quotient.mk w) = SqAnDot w a :=
  ⟨((SqTwRows A).liftQ (sqMDotChar a).toIntLinearMap (sqMDotChar_annihilates ha)).toAddMonoidHom,
    fun _ => rfl⟩

def sqMCodeBase (h : SqTwKills A m ρ) (q : ℕ) : sqMCode h q →+ SqTwQuot A :=
  AddMonoidHom.mk' (fun x => x.val.1) (fun _ _ => rfl)

def sqMCodePi (h : SqTwKills A m ρ) (q : ℕ) : (sqMCode h q →+ UnitAddCircle) →+ UnitAddCircle :=
  AddMonoidHom.mk' (fun c => c (sqMCodeY h q)) (fun _ _ => rfl)

def sqMCodeZ (h : SqTwKills A m ρ) (q : ℕ) :
    (sqMCode h q →+ UnitAddCircle) →+ (J → UnitAddCircle) :=
  AddMonoidHom.mk' (fun c => c ∘ sqMCodeU h q) (fun _ _ => rfl)

lemma sqMCode_zero {h : SqTwKills A m ρ} (c : sqMCode h q →+ UnitAddCircle)
    (hy : sqMCodePi h q c = 0) (hz : sqMCodeZ h q c = 0) : c = 0 :=
  sqMCodeMap_injective h q c 0 (fun i => congrFun hz i) hy

lemma sqMCode_rel {h : SqTwKills A m ρ} (c : sqMCode h q →+ UnitAddCircle)
    (hy : sqMCodePi h q c = 0) (w : J → ℤ) (hw : w ∈ SqTwRows A) :
    SqAnDot w (sqMCodeZ h q c) = 0 := by
  have hv : (m:ℤ) ∣ w ⬝ᵥ SqMdRep ρ m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ←sqMCode_eval h w]
    have he : (Submodule.Quotient.mk w : SqTwQuot A) = 0 :=
      Submodule.Quotient.mk_eq_zero _ |>.mpr hw
    rw [he,map_zero]
  obtain ⟨z,hz⟩ := hv
  have he := (sqMCodeMap_zero h q w (-(q:ℤ)*z)).mpr ⟨hw,by rw [hz];ring⟩
  have hc := congrArg c he
  rw [sqMCodeMap_char,map_zero,show c (sqMCodeY h q) = 0 from hy,smul_zero,add_zero] at hc
  exact hc

lemma sqMCode_rows {h : SqTwKills A m ρ} (c : sqMCode h q →+ UnitAddCircle)
    (hy : sqMCodePi h q c = 0) (j : J) : SqAnDot (A j) (sqMCodeZ h q c) = 0 :=
  sqMCode_rel c hy _ (SqTwRows_row A j)

end




section
open Finset Matrix
open scoped BigOperators Classical

variable {J : Type} [Fintype J] [DecidableEq J] {m q r d H : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {ε η : ℝ}

def sqMCodeFreq (h : SqTwKills A m ρ) (q : ℕ) (ε : ℝ)
    (a : SqTwQuot A →+ UnitAddCircle) (n : ℤ) : sqMCode h q →+ UnitAddCircle :=
  a.comp (sqMCodeBase h q) + n • sqMLabel (sqMCodeL h q) ε

def sqMCodeChange (h : SqTwKills A m ρ) (he : q = d*r) :
    (sqMCode h q →+ UnitAddCircle) →+ (sqMCode h r →+ UnitAddCircle) :=
  AddMonoidHom.mk' (fun c => c.comp (sqMPullInc (SqTwProjection h) he)) (fun _ _ => rfl)

lemma sqMCodeChange_label (h : SqTwKills A m ρ) (he : q = d*r) (hs : η = d*ε) :
    sqMCodeChange h he (sqMLabel (sqMCodeL h q) ε) = sqMLabel (sqMCodeL h r) η := by
  apply AddMonoidHom.ext
  intro x
  change ((d:ℤ) * sqMCodeL h r x) • (ε:UnitAddCircle) =
    sqMCodeL h r x • (η:UnitAddCircle)
  rw [← AddCircle.coe_zsmul,← AddCircle.coe_zsmul,zsmul_eq_mul,zsmul_eq_mul,hs]
  push_cast
  ring_nf

lemma sqMCodeChange_freq (h : SqTwKills A m ρ) (he : q = d*r) (hs : η = d*ε)
    (a : SqTwQuot A →+ UnitAddCircle) (n : ℤ) :
    sqMCodeChange h he (sqMCodeFreq h q ε a n) = sqMCodeFreq h r η a n := by
  rw [sqMCodeFreq,sqMCodeFreq,map_add,map_zsmul,sqMCodeChange_label h he hs]
  rfl

lemma sqMCodeFreq_apply (h : SqTwKills A m ρ) (q : ℕ) (ε : ℝ)
    (a : SqTwQuot A →+ UnitAddCircle) (n : ℤ) (x : sqMCode h q) :
    sqMCodeFreq h q ε a n x =
      a x.val.1 + (↑((n:ℝ)*(sqMCodeL h q x:ℝ)*ε):UnitAddCircle) := by
  rw [sqMCodeFreq,AddMonoidHom.add_apply,AddMonoidHom.zsmul_apply,sqMLabelApply,
    ←AddCircle.coe_zsmul,←AddCircle.coe_zsmul,zsmul_eq_mul,zsmul_eq_mul,←mul_assoc]
  rfl

lemma sqMCodePi_scalar (h : SqTwKills A m ρ) (q : ℕ) (hs : m*ε = 1/(H:ℝ)) :
    sqMCodePi h q (sqMLabel (sqMCodeL h q) ε) = SqMxMod (1/H) := by
  change (m:ℤ) • (ε:UnitAddCircle) = _
  rw [←AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_natCast,hs]
  rfl

lemma sqMCodePi_grid (h : SqTwKills A m ρ) (q : ℕ) (hs : m*ε = 1/(H:ℝ))
    (hH : 0 < H) (a : SqTwQuot A →+ UnitAddCircle) (n : ℤ) :
    H • sqMCodePi h q (sqMCodeFreq h q ε a n) = 0 := by
  rw [sqMCodeFreq,map_add,map_zsmul,sqMCodePi_scalar h q hs]
  have he : sqMCodePi h q (a.comp (sqMCodeBase h q)) = 0 := map_zero a
  rw [he,zero_add,smul_comm]
  change n • (H • SqMdRoot H) = 0
  rw [SqMdRoot_kill hH,smul_zero]

end





section
open Finset Matrix
open scoped BigOperators Classical

variable {J Γ : Type} [Fintype J] [DecidableEq J] [AddCommGroup Γ]
    {m q H : ℕ} {ρ : J → ℤ} {A : Matrix J J ℤ} {ε : ℝ}
    {v : J → Γ} {e g : Γ} {f : Γ →+ UnitAddCircle}

def sqMCodeRel (h : SqTwKills A m ρ) (q : ℕ) (v : J → Γ) (e g : Γ)
    (f : Γ →+ UnitAddCircle) : Prop :=
  ∀ i, ∃ z : ℤ, sqMCodeMap h q (A i,z) = 0 ∧ f (SqAnForm v e g (A i) z 0) = 0

def sqMCodeLifted (h : SqTwKills A m ρ) (q : ℕ) (v : J → Γ) (e g : Γ)
    (f : Γ →+ UnitAddCircle) (c : sqMCode h q →+ UnitAddCircle) : Prop :=
  ∀ w z k, f (SqAnForm v e g w z k) = c (sqMCodeMap h q (w,z))

lemma sqMCodeForm_eval (f : Γ →+ UnitAddCircle) (v : J → Γ) (e g : Γ)
    (hf : f g = 0) (w : J → ℤ) (z k : ℤ) :
    f (SqAnForm v e g w z k) = SqAnDot w (f ∘ v) + z • f e := by
  rw [SqAnForm,map_add,map_add,sqMMapDot,map_zsmul,map_zsmul,hf,smul_zero,add_zero]

lemma sqMCodeSplit_aux {h : SqTwKills A m ρ} (hr : sqMCodeRel h q v e g f)
    (hf : f g = 0) (c : sqMCode h q →+ UnitAddCircle) (he : f e = c (sqMCodeY h q)) :
    ∃ a : SqTwQuot A →+ UnitAddCircle,
      sqMCodeLifted h q v e g f (a.comp (sqMCodeBase h q)+c) := by
  let δ := (f ∘ v) - (c ∘ sqMCodeU h q)
  have heq (w : J → ℤ) (z k : ℤ) :
      f (SqAnForm v e g w z k) - c (sqMCodeMap h q (w,z)) = SqAnDot w δ := by
    rw [sqMCodeForm_eval f v e g hf,sqMCodeMap_char,he,add_sub_add_right_eq_sub]
    simp [δ,SqAnDot,smul_sub,sum_sub_distrib]
  have ha (i : J) : SqAnDot (A i) δ = 0 := by
    obtain ⟨z,hz,hz'⟩ := hr i
    rw [←heq (A i) z 0,hz,hz',map_zero,sub_zero]
  obtain ⟨a,hb⟩ := sqMCodeChar_lift ha
  refine ⟨a,fun w z k => ?_⟩
  rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply]
  change _ = a (Submodule.Quotient.mk w) + _
  rw [hb,←heq w z k,sub_add_cancel]

lemma sqMCodeSplit {h : SqTwKills A m ρ} (hr : sqMCodeRel h q v e g f)
    (hf : f g = 0) (hs : m*ε = 1/(H:ℝ)) (hH : 0 < H) (hy : H • f e = 0) :
    ∃ (a : SqTwQuot A →+ UnitAddCircle) (n : ℤ),
      sqMCodeLifted h q v e g f (sqMCodeFreq h q ε a n) := by
  obtain ⟨n,hn⟩ := SqMdGrid_exists hH hy
  have he : f e = ((n.val:ℤ) • sqMLabel (sqMCodeL h q) ε) (sqMCodeY h q) := by
    rw [←hn,AddMonoidHom.zsmul_apply,natCast_zsmul]
    exact congrArg (n.val • ·) (sqMCodePi_scalar h q hs).symm
  obtain ⟨a,ha⟩ := sqMCodeSplit_aux hr hf _ he
  exact ⟨a,n.val,ha⟩

end


section
open Finset

open scoped Classical BigOperators

abbrev SqAnTower.SampleAt (T : SqAnTower) (A : Type) (q B j i : ℕ) :=
  sqMDraws (SqMdDraw A B) (SqAnUnused T.K (T.N j)) q × Fin (T.N j i)

abbrev SqAnTower.atLevel (T : SqAnTower) (A : Type) (q B j i : ℕ) :
    T.SampleAt A q B j i → T.Sample A q B j :=
  sqMAt (Fin q → SqMdDraw A B) T.K (T.N j) i

abbrev SqAnTower.Pop (T : SqAnTower) (A : Type) (q B j : ℕ) :=
  SqAnPop A (Fin q) (SqAnLevelDraw T.Q T.R (T.index j)) B

abbrev SqAnTower.shuffle (T : SqAnTower) {j : ℕ} (hj : j < T.J) (A : Type) (q B : ℕ) :
    T.Sample A q B j ≃ T.Pop A q B j :=
  SqAnSampleMap A q B (SqAnTower.digits hj)

variable {T : SqAnTower} {j i m q B : ℕ} {A W : Type}

theorem SqAnTower.shuffle_probability (T : SqAnTower) (hj : j < T.J)
    [Fintype W] [DecidableEq W] [Fintype A] (P : (W → T.Pop A q B j) → Prop) :
    SqAnProb (fun x : W → T.Sample A q B j => P (fun k => T.shuffle hj A q B (x k))) =
      SqAnProb P :=
  SqAnSample_probability (N:=T.N j) (SqAnTower.digits hj) P

theorem SqAnTower.atLevel_mean (T : SqAnTower) (A : Type) [Fintype A] (q B j : ℕ) :
    sqMDisintegrate T.K (T.atLevel A q B j) :=
  sqMSampleAverage (N:=T.N j) (fun i _ => T.N_pos j i)

theorem SqAnTower.atLevel_values (T : SqAnTower) (j : ℕ) (i : Fin T.L)
    (w : T.SampleAt A q B j i.val) :
    let x := T.atLevel A q B j i.val w
    x.1.1 = w.1.1 ∧ x.2 = i ∧ x.1.2 i = w.2 := by
  obtain ⟨hl,hr⟩ := sqMAtValue (A:=Fin q → SqMdDraw A B) (N:=T.N j) i w
  exact ⟨hl,Fin.ext (sqMAtLevel (N:=T.N j) (Nat.le_of_lt_succ i.isLt) w),hr⟩

theorem SqAnTower.atLevel_index (T : SqAnTower) (j : ℕ) (hi : i ≤ T.K)
    (w : T.SampleAt A q B j i) :
    (T.atLevel A q B j i w).2.val = i :=
  sqMAtLevel (N:=T.N j) hi w

theorem SqAnTower.atLevel_word (T : SqAnTower) (j : ℕ) (hi : i ≤ T.K)
    (w : T.SampleAt A q B j i) :
    (T.atLevel A q B j i w).1.1 = w.1.1 :=
  (T.atLevel_values j ⟨i,Nat.lt_succ_of_le hi⟩ w).1

theorem SqAnTower.atLevel_label (T : SqAnTower) (j m : ℕ) (ρ : A → ℤ)
    (i : Fin T.L) (w : T.SampleAt A q B j i.val) :
    T.localLabel j m ρ i (T.atLevel A q B j i.val w) =
      (m:ℤ)*T.start (T.index j i) + (T.localRatio j i:ℤ)*SqMdEval (SqMdRep ρ m) w.1.1 +
        (m:ℤ)*w.2.val := by
  obtain ⟨hl,_,hr⟩ := T.atLevel_values j i w
  rw [T.localLabel_eq,hl,hr]

theorem SqAnTower.atLevel_affine (T : SqAnTower) (j : ℕ) (hi : i ≤ T.K)
    {G : Type*} [AddCommGroup G] (U : A → G) (z : G) (w : T.SampleAt A q B j i) :
    let x := T.atLevel A q B j i w
    SqMdEval U x.1.1 + (T.start (T.index j x.2) + (x.1.2 x.2).val) • z =
      T.start (T.level j i) • z + SqMdEval U w.1.1 + w.2.val • z := by
  let l : Fin T.L := ⟨i,Nat.lt_succ_of_le hi⟩
  obtain ⟨hl,he,hr⟩ := T.atLevel_values j l w
  dsimp only
  rw [he,hl,hr,add_smul,add_left_comm,← add_assoc]
  rfl

end


section
open Finset

open scoped Classical BigOperators

variable {A : Type} {q B : ℕ}

def SqAnTower.digit (T : SqAnTower) (j : ℕ) (w : T.Sample A q B j) :=
  T.start (T.index j w.2) + (w.1.2 w.2).val

def SqAnTower.raw (T : SqAnTower) (j : ℕ) (w : T.Sample A q B j) : ℤ :=
  (T.localStep j w.2:ℤ) * T.digit j w

def SqAnTower.norm (T : SqAnTower) (j s : ℕ) (w : T.Sample A q B j) : ℤ :=
  if s ≤ T.index j w.2 then (T.ratio s (T.index j w.2):ℤ) * T.digit j w else 0

def SqAnTower.weight (T : SqAnTower) (j : ℕ) (i l : Fin T.L) :=
  T.ratio (T.index j i) (T.index j l)

variable {j i l s m : ℕ}

theorem SqAnTower.weight_refl (T : SqAnTower) (j : ℕ) (i : Fin T.L) :
    T.weight j i i = 1 := T.ratio_refl _

theorem SqAnTower.weight_chain (T : SqAnTower) (j : ℕ) (i l : Fin T.L)
    (hs : s ≤ T.index j i) (hi : i.val ≤ l.val) :
    T.ratio s (T.index j l) = T.ratio s (T.index j i) * T.weight j i l :=
  T.ratio_chain hs ((T.index_mono j i l).mpr hi)

theorem SqAnTower.divided_origin (T : SqAnTower) (hs : s ≤ i) (hi : i ≤ T.V) :
    T.R i/T.Q s = T.ratio s i * T.start i := by
  rw [← SqAnTower.start_mul hi,← T.ratio_mul hs,mul_assoc,Nat.mul_div_cancel_left _ (T.Q_pos _)]

theorem SqAnTower.norm_eq (T : SqAnTower) (j s : ℕ) (w : T.Sample A q B j)
    (hs : s ≤ T.index j w.2) :
    T.norm j s w = (T.ratio s (T.index j w.2):ℤ) * T.digit j w :=
  ite_eq_left hs

theorem SqAnTower.norm_chain (T : SqAnTower) (j : ℕ) (w : T.Sample A q B j)
    (hs : s ≤ i) (hi : i ≤ T.index j w.2) :
    T.norm j s w = (T.ratio s i:ℤ)*T.norm j i w := by
  rw [T.norm_eq _ _ _ (hs.trans hi),T.norm_eq _ _ _ hi,T.ratio_chain hs hi,
    Nat.cast_mul,mul_assoc]

theorem SqAnTower.norm_mul (T : SqAnTower) (j : ℕ) (w : T.Sample A q B j)
    (hs : s ≤ T.index j w.2) :
    (T.Q s:ℤ)*T.norm j s w = T.raw j w := by
  rw [T.norm_eq _ _ _ hs,← mul_assoc,← Nat.cast_mul,T.ratio_mul hs]
  rfl

theorem SqAnTower.shuffle_raw (T : SqAnTower) (hj : j < T.J) (w : T.Sample A q B j) :
    SqAnRawScalar T.Q T.R (T.index j) (T.shuffle hj A q B w).2 = T.raw j w := by
  rw [SqAnPermute_raw (N:=fun i : Fin T.L => T.N j i.val) (SqAnTower.digits hj) w]
  change (T.R (T.index j w.2):ℤ) + ((w.1.2 w.2).val * T.Q (T.index j w.2):ℕ) = _
  rw [← SqAnTower.start_mul (SqAnTower.index_valid hj w.2).le]
  unfold SqAnTower.raw SqAnTower.digit SqAnTower.localStep
  push_cast
  ring

theorem SqAnTower.shuffle_norm (T : SqAnTower) (hj : j < T.J) (s : ℕ)
    (w : T.Sample A q B j) :
    SqAnNormScalar T.Q T.R (T.index j) s (T.shuffle hj A q B w).2 = T.norm j s w := by
  by_cases hs : s ≤ T.index j w.2
  · rw [SqAnPermute_norm (N:=fun i : Fin T.L => T.N j i.val) (SqAnTower.digits hj) w s hs,
      T.divided_origin hs (SqAnTower.index_valid hj w.2).le,T.norm_eq _ _ _ hs]
    change ((T.ratio s (T.index j w.2)*T.start (T.index j w.2):ℕ):ℤ) +
      ((w.1.2 w.2).val * T.ratio s (T.index j w.2):ℕ) = _
    unfold SqAnTower.digit
    push_cast
    ring
  exact (SqAnNormScalar_skipped (v:=T.index j) _ (lt_of_not_ge hs)).trans
    (ite_eq_right hs).symm

theorem SqAnTower.localLabel_raw (T : SqAnTower) (hj : j < T.J) (m : ℕ) (ρ : A → ℤ)
    (w : T.Sample A q B j) :
    (T.localStep j w.2:ℤ)*T.localLabel j m ρ w.2 w =
      (m:ℤ)*T.raw j w + (T.Q T.V:ℤ)*SqMdEval (SqMdRep ρ m) w.1.1 := by
  rw [T.localLabel_mul hj,← SqAnTower.start_mul (SqAnTower.index_valid hj w.2).le,
    Nat.cast_mul,SqAnTower.raw,SqAnTower.digit,Nat.cast_add,mul_add (T.localStep j w.2:ℤ)]

theorem SqAnTower.localLabel_norm (T : SqAnTower) (hj : j < T.J) (m : ℕ) (ρ : A → ℤ)
    (w : T.Sample A q B j) (hs : s ≤ T.index j w.2) :
    (T.ratio s (T.index j w.2):ℤ)*T.localLabel j m ρ w.2 w =
      (m:ℤ)*T.norm j s w + (T.ratio s T.V:ℤ)*SqMdEval (SqMdRep ρ m) w.1.1 := by
  have hp : (T.Q s:ℤ) ≠ 0 := by exact_mod_cast (T.Q_pos s).ne'
  apply mul_left_cancel₀ hp
  rw [← mul_assoc,← Nat.cast_mul,T.ratio_mul hs,T.localLabel_raw hj,mul_add,
    mul_left_comm (T.Q s:ℤ),T.norm_mul j w hs,← mul_assoc,← Nat.cast_mul,
    T.ratio_mul (hs.trans (SqAnTower.index_valid hj w.2).le)]

end


section
open Finset

open scoped Classical BigOperators

variable {A : Type} {q B j m s : ℕ}

noncomputable def SqAnTower.phase (_T : SqAnTower) (m : ℕ) (ρ : A → ℤ) (i : A) : ℝ :=
  (SqMdRep ρ m i:ℝ)/m

theorem SqAnTower.phase_bound (T : SqAnTower) (hm : 0 < m) (ρ : A → ℤ) (i : A) :
    |T.phase m ρ i| ≤ 1 := by
  rw [SqAnTower.phase,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m),div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast SqMdRep_bound ρ hm i

theorem SqAnTower.phase_mul (T : SqAnTower) (hm : 0 < m) (ρ : A → ℤ) :
    (m:ℝ) • T.phase m ρ = fun i => (SqMdRep ρ m i:ℝ) := by
  ext i
  exact mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)

variable [Fintype A]

theorem SqAnTower.phase_dot (T : SqAnTower) (hm : 0 < m) (ρ u : A → ℤ) :
    (m:ℝ)*SqAnDot u (T.phase m ρ) = ((SqAnDot u (SqMdRep ρ m):ℤ):ℝ) := by
  rw [← SqAnDot_scale,T.phase_mul hm]
  simp only [SqAnDot,zsmul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_id]

theorem SqAnTower.phase_integral (T : SqAnTower) (hm : 0 < m) (ρ u : A → ℤ)
    (hu : (m:ℤ) ∣ SqAnDot u ρ) :
    ∃ b : ℤ, SqAnDot u (T.phase m ρ) = b := by
  have hd : (m:ℤ) ∣ SqAnDot u ρ - SqAnDot u (SqMdRep ρ m) := by
    rw [← SqAnDot_sub]
    apply Finset.dvd_sum
    intro i _
    rw [Pi.sub_apply,zsmul_eq_mul]
    refine dvd_mul_of_dvd_right ?_ _
    rw [SqMdRep,Int.emod_def,sub_sub_cancel]
    exact dvd_mul_right _ _
  have he := dvd_sub hu hd
  rw [sub_sub_cancel] at he
  obtain ⟨b,hb⟩ := he
  refine ⟨b,mul_left_cancel₀ (by positivity : (m:ℝ) ≠ 0) ?_⟩
  rw [T.phase_dot hm,hb,Int.cast_mul,Int.cast_natCast]

theorem SqAnTower.phase_relations (T : SqAnTower) (hm : 0 < m) (ρ : A → ℤ)
    {I : Type*} (R : I → A → ℤ) (hr : SqTwKills (Matrix.of R) m ρ) :
    ∃ b : I → ℤ, ∀ i, SqAnDot (R i) (T.phase m ρ) = (b i:ℝ) := by
  have he (i : I) := T.phase_integral hm ρ (R i)
    (by simpa only [SqAnDot,zsmul_eq_mul,Int.cast_id,Matrix.mulVec,dotProduct,
      Matrix.of_apply] using hr i)
  choose b hb using he
  exact ⟨b,hb⟩

theorem SqAnTower.localLabel_real (T : SqAnTower) (hj : j < T.J) (hm : 0 < m)
    (ρ : A → ℤ) (w : T.Sample A q B j) (hs : s ≤ T.index j w.2) :
    (m:ℝ)*SqAnPhysical (T.phase m ρ) (T.ratio s T.V) (SqAnWord w.1.1) (T.norm j s w) =
      (T.ratio s (T.index j w.2):ℝ)*T.localLabel j m ρ w.2 w := by
  rw [SqAnPhysical,SqAnDot_scale,mul_add,mul_left_comm (m:ℝ),T.phase_dot hm,SqAnWord_eval]
  exact_mod_cast (T.localLabel_norm hj m ρ w hs).symm

theorem SqAnTower.shuffle_real (T : SqAnTower) (hj : j < T.J) (hm : 0 < m)
    (ρ : A → ℤ) (w : T.Sample A q B j) (hs : s ≤ T.index j w.2) :
    let x := T.shuffle hj A q B w
    (m:ℝ)*SqAnPhysical (T.phase m ρ) (SqAnSteps T.Q s (T.V-s)) (SqAnWord x.1)
      (SqAnNormScalar T.Q T.R (T.index j) s x.2) =
      (T.ratio s (T.index j w.2):ℝ)*T.localLabel j m ρ w.2 w := by
  dsimp only
  rw [T.shuffle_norm hj,T.ratio_end (hs.trans (SqAnTower.index_valid hj w.2).le)]
  exact T.localLabel_real hj hm ρ w hs

end


section

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {B X Y : Finset G}


lemma SqTr_pad (h0 : (0 : G) ∈ B) {m n : ℕ} (hmn : m ≤ n) : m • B ⊆ n • B := by
  induction n, hmn using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih =>
    rw [succ_nsmul]
    intro x hx
    exact mem_add.mpr ⟨x, ih hx, 0, h0, add_zero _⟩

lemma SqTr_one_pad (h0 : (0 : G) ∈ B) {n : ℕ} (hn : 1 ≤ n) : B ⊆ n • B := by
  simpa only [one_smul] using (SqTr_pad h0 hn)

lemma SqTr_sumset {n : ℕ} {x : G} :
    x ∈ n • B ↔ ∃ f : Fin n → G, (∀ i, f i ∈ B) ∧ ∑ i, f i = x := by
  rw [Finset.mem_nsmul]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun i => f i, fun i => (f i).property, by simpa only [List.sum_ofFn] using hf⟩
  · rintro ⟨f, hf, he⟩
    exact ⟨fun i => ⟨f i, hf i⟩, by simpa only [List.sum_ofFn] using he⟩

lemma SqTr_power_into {i r N : ℕ} (h0 : (0 : G) ∈ B) (hi : r * i ≤ N)
    (f : Fin r → G) (hf : ∀ j, f j ∈ i • B) : ∑ j, f j ∈ N • B := by
  apply SqTr_pad h0 hi
  rw [mul_smul]
  exact SqTr_sumset.mpr ⟨f, hf, rfl⟩



lemma SqTr_slow_growth (h0 : (0 : G) ∈ B) {L N : ℕ} (hl : L + 1 ≤ N)
    (hg : ((N • B).card : ℝ) < (1001 / 1000 : ℝ)^L * (B.card : ℝ)) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ L ∧
      (((i • B) + B).card : ℝ) ≤ (1001 / 1000 : ℝ) * (i • B).card := by
  by_contra! h
  have grow (n : ℕ) (hn : n ≤ L) :
      (1001 / 1000 : ℝ)^n * (B.card : ℝ) ≤ (((n + 1) • B).card : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      refine (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans ?_
      rw [succ_nsmul B (n + 1)]
      exact (h (n + 1) (by omega) hn).le
  have hcard : (((L + 1) • B).card : ℝ) ≤ (N • B).card := by
    exact_mod_cast card_le_card (SqTr_pad h0 hl)
  exact hg.not_ge ((grow L le_rfl).trans hcard)

lemma SqTrFourier_sub (h : X ⊆ Y) (χ : G →+ UnitAddCircle) :
    ‖SqTrFourier Y id χ - SqTrFourier X id χ‖ ≤ (Y.card : ℝ) - X.card := by
  have he : SqTrFourier Y id χ - SqTrFourier X id χ = SqTrFourier (Y \ X) id χ :=
    (sum_sdiff_eq_sub h).symm
  rw [he, ← Nat.cast_sub (card_le_card h), ← card_sdiff_of_subset h]
  exact SqTrFourier_bound _ _ _

lemma SqTrFourier_translate (X : Finset G) (χ : G →+ UnitAddCircle) (b : G) :
    SqTrFourier (X.image (· + b)) id χ = SqTrFourier X id χ * SqTrExp (χ b) := by
  rw [SqTrFourier, sum_image (add_left_injective b).injOn, SqTrFourier, sum_mul]
  exact sum_congr rfl fun x _ => by simp only [id_eq, map_add χ, SqTrExp_add]

lemma SqTrFourier_translate_bound (X B : Finset G) (h0 : (0 : G) ∈ B)
    (χ : G →+ UnitAddCircle) {b : G} (hb : b ∈ B) :
    ‖SqTrFourier X id χ‖ * ‖SqTrExp (χ b) - 1‖ ≤
      2 * (((X + B).card : ℝ) - X.card) := by
  have h1 : X ⊆ X + B := fun x hx => mem_add.mpr ⟨x, hx, 0, h0, add_zero _⟩
  have h2 : X.image (· + b) ⊆ X + B := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact add_mem_add hy hb
  have e := SqTrFourier_sub h2 χ
  rw [card_image_of_injective X (add_left_injective b), norm_sub_rev] at e
  rw [← norm_mul, mul_sub, mul_one, ← SqTrFourier_translate, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (SqTrFourier (X + B) id χ) _).trans
    (add_le_add e (SqTrFourier_sub h1 χ))



lemma SqTrFourier_packet (hX : X.Nonempty) (h0 : (0 : G) ∈ B)
    (hslow : ((X + B).card : ℝ) ≤ (1001 / 1000 : ℝ) * X.card)
    (χ : G →+ UnitAddCircle) (hχ : (X.card : ℝ) / 2 ≤ ‖SqTrFourier X id χ‖)
    {b : G} (hb : b ∈ B) : ‖χ b‖ ≤ 1 / 1000 := by
  have hx : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hc := SqTr_chord_bound (χ b)
  have he := (mul_le_mul hχ hc (by positivity) (norm_nonneg _)).trans
    (SqTrFourier_translate_bound X B h0 χ hb)
  apply le_of_mul_le_mul_left _ hx
  linarith only [he, hslow]

end





section

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {B X U : Finset G}
    {ε : ℝ} {r N L : ℕ}

theorem SqTr_packet_slow (B X U T : Finset G) (h0 : (0 : G) ∈ B) (hX : X.Nonempty)
    (hx : X ⊆ U) (hf : ∀ f : Fin (r + 1) → G, (∀ i, f i ∈ X) → ∑ i, f i ∈ U)
    (hslow : ((X + B).card : ℝ) ≤ (1001 / 1000 : ℝ) * X.card)
    (hε : 0 ≤ ε) (hrel : (U.card : ℝ) ≤ ε * ((2 : ℝ)^r)^2 * X.card) :
    ∃ (P : SqTrLaw) (ψ : P.ι → G →+ UnitAddCircle),
      1 - ε ≤ P.prob P.good ∧
      (∀ a ∈ P.good, ∀ b ∈ B, ‖ψ a b‖ ≤ 1 / 1000) ∧
      ∀ z ∈ T, z ∉ U - U → P.moment (fun a => ψ a z) = 0 := by
  classical
  obtain ⟨Ω, A, ha, χ, ho⟩ := SqTr_orthogonal_sample (U + insert 0 T - U)
  have horth : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∑ a ∈ A, SqTrExp (χ a (x - y)) = 0 := by
    intro x h y k hne
    exact ho _ (sub_mem_sub (mem_add.mpr ⟨x, h, 0, mem_insert_self _ _, add_zero _⟩) k)
      (sub_ne_zero.mpr hne)
  let w (a : Ω) := SqTrMass X (r + 1) (χ a)
  have hw (a : Ω) : 0 ≤ w a := SqTrMass_nonneg _ _ _
  have hp : 0 < ∑ a ∈ A, w a := by
    have hpos : (0 : ℝ) < A.card * ((X.card : ℝ)^(r+1))^2 := by
      have := ha.card_pos
      have := hX.card_pos
      positivity
    have h := hpos.trans_le (SqTrMass_lower A χ X U (r + 1) hf horth)
    exact pos_of_mul_pos_right h (Nat.cast_nonneg _)
  let good (a : Ω) := (X.card : ℝ) / 2 ≤ ‖SqTrFourier X id (χ a)‖
  let Good := A.filter good
  let Bad := A.filter fun a => ¬ good a
  have ht : ∑ a ∈ Bad, w a ≤ ε * ∑ a ∈ A, w a := by
    apply SqTrMass_tail A χ X U r (hX.mono hx) hx hf horth hε hrel Bad (filter_subset _ _)
    intro a h
    exact (not_le.mp (mem_filter.mp h).2).le
  have hgood : (1 - ε) * ∑ a ∈ A, w a ≤ ∑ a ∈ Good, w a := by
    have he : (∑ a ∈ Good, w a) + ∑ a ∈ Bad, w a = ∑ a ∈ A, w a :=
      sum_filter_add_sum_filter_not A good w
    linarith only [ht, he]
  have hnear (a : Ω) (h : a ∈ Good) (b : G) (hb : b ∈ B) : ‖χ a b‖ ≤ 1 / 1000 :=
    SqTrFourier_packet hX h0 hslow (χ a) (mem_filter.mp h).2 hb
  let Z := T.filter fun z => z ∉ U - U
  have hm (z : G) (hz : z ∈ Z) : ∑ a ∈ A, (w a : ℂ) * SqTrExp (χ a z) = 0 := by
    obtain ⟨ht', hz'⟩ := mem_filter.mp hz
    refine SqTrMass_vanish A χ X U (r + 1) hf z (fun x hx' y hy' =>
      ho _ (sub_mem_sub (add_mem_add hx' (mem_insert_of_mem ht')) hy') ?_)
    intro he
    apply hz'
    exact mem_sub.mpr ⟨y, hy', x, hx', sub_eq_iff_eq_add'.mpr (sub_eq_zero.mp he).symm⟩
  obtain ⟨P, ψ, h1, h2, h3⟩ := SqTr_law_of_weights (filter_subset good A) w hw hp hgood
    χ B Z hnear hm
  exact ⟨P, ψ, h1, h2, fun z hz hn => h3 z (mem_filter.mpr ⟨hz, hn⟩)⟩



theorem SqTr_packet (B T : Finset G) (h0 : (0 : G) ∈ B) (hl : L + 1 ≤ N)
    (hr : (r + 1) * L ≤ N) (hε : 0 ≤ ε)
    (hg : ((N • B).card : ℝ) < (1001 / 1000 : ℝ)^L * (B.card : ℝ))
    (hrel : ((N • B).card : ℝ) ≤ ε * ((2 : ℝ)^r)^2 * B.card) :
    ∃ (P : SqTrLaw) (ψ : P.ι → G →+ UnitAddCircle),
      1 - ε ≤ P.prob P.good ∧
      (∀ a ∈ P.good, ∀ b ∈ B, ‖ψ a b‖ ≤ 1 / 1000) ∧
      ∀ z ∈ T, z ∉ (N • B) - (N • B) → P.moment (fun a => ψ a z) = 0 := by
  obtain ⟨i, hi, hi', hs⟩ := SqTr_slow_growth h0 hl hg
  have hx := SqTr_one_pad h0 hi
  refine SqTr_packet_slow (r := r) B (i • B) (N • B) T h0 ⟨0, hx h0⟩
    (SqTr_pad h0 (by omega)) (SqTr_power_into h0 ((Nat.mul_le_mul_left _ hi').trans hr))
    hs hε (hrel.trans ?_)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hx)) (by positivity)

end


section
open Finset
open scoped Pointwise Classical

variable {G D J : Type*} [AddCommGroup G] [AddCommGroup D] [Fintype J]
    {π : G →+ D} {F : G →+ (J → ℤ)} {K : Finset G} {W N : ℕ}

noncomputable def SqTrBox (J : Type*) [Fintype J] (W : ℕ) : Finset (J → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(W : ℤ)) W

lemma SqTrBox_mem {x : J → ℤ} : x ∈ SqTrBox J W ↔ ∀ j, |x j| ≤ (W:ℤ) := by
  simp only [SqTrBox, Fintype.mem_piFinset, mem_Icc, abs_le]

lemma SqTrBox_zero (J : Type*) [Fintype J] (W : ℕ) : 0 ∈ SqTrBox J W :=
  SqTrBox_mem.mpr fun _ => by simp

lemma SqTrBox_card (J : Type*) [Fintype J] (W : ℕ) :
    (SqTrBox J W).card = (2 * W + 1)^Fintype.card J := by
  rw [SqTrBox, Fintype.card_piFinset, prod_const, card_univ, Int.card_Icc]
  congr 1
  omega

lemma SqTrBox_sum (u : Fin N → J → ℤ) (h : ∀ i, u i ∈ SqTrBox J W) :
    ∑ i, u i ∈ SqTrBox J (N * W) := by
  apply SqTrBox_mem.mpr
  intro j
  rw [Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun i _ => SqTrBox_mem.mp (h i) j)

lemma SqTrBox_sub {x y : J → ℤ} (hx : x ∈ SqTrBox J W) (hy : y ∈ SqTrBox J W) :
    x - y ∈ SqTrBox J (2 * W) := by
  refine SqTrBox_mem.mpr fun j => ?_
  rw [Pi.sub_apply, Nat.cast_mul, Nat.cast_ofNat, two_mul]
  exact (abs_sub _ _).trans (add_le_add (SqTrBox_mem.mp hx j) (SqTrBox_mem.mp hy j))


noncomputable def SqTrGrid (π : G →+ D) (F : G →+ (J → ℤ)) (K : Finset G) (W : ℕ) :
    Finset (D × (J → ℤ)) :=
  (K ×ˢ SqTrBox J W).image fun p => (π p.1, F p.1 + p.2)

lemma SqTrGrid_mem {x : D × (J → ℤ)} :
    x ∈ SqTrGrid π F K W ↔ ∃ y ∈ K, ∃ z ∈ SqTrBox J W, (π y, F y + z) = x := by
  simp only [SqTrGrid, mem_image, mem_product, Prod.exists, and_assoc, exists_and_left]

lemma SqTrGrid_core (π : G →+ D) (F : G →+ (J → ℤ)) (h : (0 : G) ∈ K) {u : J → ℤ}
    (hu : u ∈ SqTrBox J W) : (0, u) ∈ SqTrGrid π F K W :=
  SqTrGrid_mem.mpr ⟨0, h, u, hu, by simp⟩

lemma SqTrGrid_zero (π : G →+ D) (F : G →+ (J → ℤ)) (h : (0 : G) ∈ K) (W : ℕ) :
    0 ∈ SqTrGrid π F K W := SqTrGrid_core π F h (SqTrBox_zero J W)

lemma SqTrGrid_center (π : G →+ D) (F : G →+ (J → ℤ)) {x : G} (h : x ∈ K) (W : ℕ) :
    (π x, F x) ∈ SqTrGrid π F K W := SqTrGrid_mem.mpr ⟨x, h, 0, SqTrBox_zero J W, by simp⟩

lemma SqTrGrid_min (π : G →+ D) (F : G →+ (J → ℤ)) (h : (0 : G) ∈ K) (W : ℕ) :
    (2 * W + 1)^Fintype.card J ≤ (SqTrGrid π F K W).card := by
  rw [← SqTrBox_card]
  exact card_le_card_of_injOn (fun u => (0, u)) (fun _ hu => SqTrGrid_core π F h hu)
    (fun _ _ _ _ he => congrArg Prod.snd he)

lemma SqTrGrid_sums {x : D × (J → ℤ)} (hx : x ∈ N • SqTrGrid π F K W) :
    ∃ y ∈ N • K, ∃ z ∈ SqTrBox J (N * W), (π y, F y + z) = x := by
  obtain ⟨f, hf, rfl⟩ := SqTr_sumset.mp hx
  choose g hg z hz he using fun i => SqTrGrid_mem.mp (hf i)
  refine ⟨∑ i, g i, SqTr_sumset.mpr ⟨g, hg, rfl⟩, ∑ i, z i, SqTrBox_sum z hz, ?_⟩
  rw [map_sum, map_sum, ← sum_add_distrib]
  apply Prod.ext
  · simp only [Prod.fst_sum]
    refine sum_congr rfl fun i _ => ?_
    exact congrArg Prod.fst (he i)
  · simp only [Prod.snd_sum]
    refine sum_congr rfl fun i _ => ?_
    exact congrArg Prod.snd (he i)



lemma SqTrGrid_collision {g : G} {u : J → ℤ}
    (h : (π g, F g - u) ∈ (N • SqTrGrid π F K W) - (N • SqTrGrid π F K W)) :
    ∃ y ∈ (N • K) - (N • K), π (g - y) = 0 ∧
      ∀ j, |F g j - u j - F y j| ≤ (2:ℤ) * N * W := by
  obtain ⟨x, hx, x', hx', he⟩ := mem_sub.mp h
  obtain ⟨y, hy, z, hz, rfl⟩ := SqTrGrid_sums hx
  obtain ⟨y', hy', z', hz', rfl⟩ := SqTrGrid_sums hx'
  refine ⟨y - y', sub_mem_sub hy hy', ?_, fun j => ?_⟩
  · have hh : π y - π y' = π g := congrArg Prod.fst he
    rw [map_sub, map_sub, hh, sub_self]
  · have hh : F y j + z j - (F y' j + z' j) = F g j - u j :=
      congrArg (fun p => p.2 j) he
    rw [← hh, map_sub, Pi.sub_apply, show F y j + z j - (F y' j + z' j) - (F y j - F y' j)
      = (z - z') j by rw [Pi.sub_apply]; ring]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
      SqTrBox_mem.mp (SqTrBox_sub hz hz') j

lemma SqTrGrid_volume {M d k : ℕ} (h : (0 : G) ∈ K) (hj : Fintype.card J ≤ k)
    (hπ : ((N • K).image π).card ≤ d)
    (hF : ∀ y ∈ N • K, ∀ j, |F y j| ≤ ((M * W : ℕ) : ℤ)) :
    (N • SqTrGrid π F K W).card ≤
      d * (M + N + 1)^k * (SqTrGrid π F K W).card := by
  have hh : N • SqTrGrid π F K W ⊆
      ((N • K).image π) ×ˢ SqTrBox J ((M + N) * W) := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := SqTrGrid_sums hx
    refine mem_product.mpr ⟨mem_image_of_mem _ hy, SqTrBox_mem.mpr fun j => ?_⟩
    simp only [Pi.add_apply, add_mul, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hF y hy j) (SqTrBox_mem.mp hz j))
  refine (card_le_card hh).trans ?_
  rw [card_product, SqTrBox_card, mul_assoc]
  refine Nat.mul_le_mul hπ ?_
  calc
    _ ≤ ((M + N + 1) * (2 * W + 1))^Fintype.card J :=
      Nat.pow_le_pow_left (by nlinarith) _
    _ = _ := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hj) (SqTrGrid_min π F h W)

end





section
open Finset
open scoped Classical

noncomputable def SqTrMod : ℝ →+ UnitAddCircle :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

lemma SqTrMod_apply (x : ℝ) : SqTrMod x = (x : UnitAddCircle) := rfl

lemma SqTr_mod_sum {I : Type*} (T : Finset I) (f : I → ℝ) :
    (↑(∑ i ∈ T, f i) : UnitAddCircle) = ∑ i ∈ T, (f i : UnitAddCircle) :=
  map_sum SqTrMod f T

lemma SqTr_unwrap_progression {x : ℝ} {H : ℕ} {b : ℝ} (hb : b ≤ 1 / 4) (hx : |x| ≤ b)
    (ht : ∀ n : ℕ, n ≤ H → ‖n • (x : UnitAddCircle)‖ ≤ b) :
    |x| * H ≤ b := by
  have aux (n : ℕ) (hn : n ≤ H) : |(n:ℝ) * x| ≤ b := by
    induction n with
    | zero => simpa using (abs_nonneg _).trans hx
    | succ n ih =>
      have he : |((↑(n+1:ℕ)):ℝ) * x| ≤ 1/2 := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact (abs_add_le _ _).trans (by linarith only [ih (by omega), hb, hx])
      have hh := ht (n+1) hn
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, SqTr_mod_eq he] at hh
      exact hh
  have h := aux H le_rfl
  rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm] at h

lemma SqTr_progression {x : UnitAddCircle} {H : ℕ} {b : ℝ} (hb : b ≤ 1 / 4) (hH : 1 ≤ H)
    (ht : ∀ n : ℕ, n ≤ H → ‖n • x‖ ≤ b) :
    ∃ r : ℝ, (r : UnitAddCircle) = x ∧ |r| * H ≤ b := by
  obtain ⟨r, hr, he⟩ := SqTr_center x
  refine ⟨r, hr, SqTr_unwrap_progression hb ?_ ?_⟩
  · rw [he]
    simpa using ht 1 hH
  · rw [hr]
    exact ht

variable {J : Type*} [Fintype J]

noncomputable def SqTrUnit (j : J) : J → ℤ := Pi.single j 1

lemma SqTrUnit_repr (v : J → ℤ) : ∑ j, v j • SqTrUnit j = v := by
  have he (j : J) : v j • SqTrUnit j = Pi.single j (v j) := by
    ext i
    by_cases h : i = j
    · simp [SqTrUnit, h]
    · simp [SqTrUnit, Pi.single_eq_of_ne h]
  simp_rw [he, Finset.univ_sum_single]

lemma SqTrUnit_box {H n : ℕ} (j : J) (hn : n ≤ H) :
    n • SqTrUnit j ∈ SqTrBox J H := by
  refine SqTrBox_mem.mpr fun i => ?_
  by_cases h : i = j
  · simpa [SqTrUnit, h] using hn
  · simp [SqTrUnit, Pi.single_eq_of_ne h]

noncomputable def SqTrPair (η : J → ℝ) (v : J → ℤ) : ℝ := ∑ j, η j * (v j : ℝ)

lemma SqTrPair_mod {η : J → ℝ} {χ : (J → ℤ) →+ UnitAddCircle}
    (h : ∀ j, (η j : UnitAddCircle) = χ (SqTrUnit j)) (v : J → ℤ) :
    χ v = (SqTrPair η v : UnitAddCircle) := by
  conv_lhs => rw [← SqTrUnit_repr v, map_sum]
  rw [SqTrPair, SqTr_mod_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_zsmul, ← h, ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_comm]

lemma SqTr_axes {H : ℕ} {b : ℝ} (hb : b ≤ 1 / 4) (hH : 1 ≤ H)
    (χ : (J → ℤ) →+ UnitAddCircle)
    (ht : ∀ j, ∀ n : ℕ, n ≤ H → ‖χ (n • SqTrUnit j)‖ ≤ b) :
    ∃ η : J → ℝ, (∀ j, |η j| * H ≤ b) ∧ ∀ v, χ v = (SqTrPair η v : UnitAddCircle) := by
  choose η he hη using fun j => SqTr_progression (x := χ (SqTrUnit j)) hb hH
    (fun n hn => by rw [← map_nsmul]; exact ht j n hn)
  exact ⟨η, hη, SqTrPair_mod he⟩

lemma SqTrPair_add (η : J → ℝ) (x y : J → ℤ) :
    SqTrPair η (x + y) = SqTrPair η x + SqTrPair η y := by
  simp [SqTrPair, mul_add, sum_add_distrib]

lemma SqTrPair_bound {W : ℕ} {η : J → ℝ} (hW : 0 < W) (hη : ∀ j, |η j| * W ≤ 1)
    (v : J → ℤ) : |SqTrPair η v| ≤ ∑ j, |(v j : ℝ) / W| := by
  have hp : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_div, abs_of_pos hp, le_div_iff₀ hp, mul_right_comm]
  exact mul_le_of_le_one_left (abs_nonneg _) (hη _)

end





section
open Finset
open scoped Classical

variable {I J : Type*} [Fintype I]

noncomputable def SqTrMark (f : I → J → ℤ) (x : I → ℝ) : J → ℤ :=
  fun j => round (∑ i, x i * (f i j : ℝ))

lemma SqTrMark_zero (f : I → J → ℤ) : SqTrMark f 0 = 0 := by
  ext j
  simp [SqTrMark]

lemma SqTrMark_error (f : I → J → ℤ) (x : I → ℝ) (j : J) :
    |(SqTrMark f x j : ℝ) - ∑ i, x i * (f i j : ℝ)| ≤ 1 / 2 := by
  rw [abs_sub_comm]
  exact abs_sub_round _

variable [Fintype J]

lemma SqTrMark_finite (f : I → J → ℤ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ T : Finset (J → ℤ), ∀ x : I → ℝ, (∀ i, |x i| ≤ a) → SqTrMark f x ∈ T := by
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / 2 + ∑ j, ∑ i, a * |(f i j : ℝ)|)
  refine ⟨SqTrBox J m, fun x hx => SqTrBox_mem.mpr fun j => ?_⟩
  suffices |(SqTrMark f x j : ℝ)| ≤ (m : ℝ) by exact_mod_cast this
  refine le_trans ?_ hm
  let y := ∑ i, x i * (f i j : ℝ)
  have he : |y| ≤ ∑ i, a * |(f i j : ℝ)| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)
  have hh : |(SqTrMark f x j : ℝ)| ≤ 1 / 2 + |y| := by
    simpa only [sub_add_cancel] using
      (abs_add_le ((SqTrMark f x j : ℝ) - y) y).trans
        (add_le_add_left (SqTrMark_error f x j) |y|)
  exact hh.trans (add_le_add le_rfl (he.trans (single_le_sum
    (f := fun l => ∑ i, a * |(f i l : ℝ)|) (fun _ _ => by positivity) (mem_univ j))))

lemma SqTrMark_pair {W : ℕ} (hW : 0 < W) (hJ : Fintype.card J ≤ W)
    {η : J → ℝ} (hη : ∀ j, |η j| * W ≤ 1 / 1000)
    (f : I → J → ℤ) (x : I → ℝ) :
    |SqTrPair η (SqTrMark f x) - ∑ i, x i * SqTrPair η (f i)| ≤ 1 / 1000 := by
  have hp : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have he : ∑ i, x i * SqTrPair η (f i) = ∑ j, η j * ∑ i, x i * (f i j : ℝ) := by
    simp only [SqTrPair, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he, SqTrPair, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (j : J) :
      |η j * (SqTrMark f x j : ℝ) - η j * ∑ i, x i * (f i j : ℝ)| ≤ 1 / 1000 / W := by
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((SqTrMark_error f x j).trans
      (by norm_num))).trans ((le_div_iff₀ hp).mpr (hη j))
  refine (sum_le_sum (s := univ) (fun j _ => h j)).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ, ← mul_div_assoc, div_le_iff₀ hp, mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJ) (by norm_num)

end





section
open Finset

variable {G J I : Type*} [AddCommGroup G] [Fintype I]

noncomputable def SqTr_round_basis (b : Module.Basis I ℤ G) (v : G →+ ℝ)
    (R : ℝ) : G →+ ℤ where
  toFun x := ∑ i, b.repr x i * round (R * v (b i))
  map_zero' := by simp
  map_add' x y := by simp [add_mul, sum_add_distrib]

lemma SqTr_round_error (b : Module.Basis I ℤ G) (v : G →+ ℝ) (R : ℝ) (x : G) :
    |(SqTr_round_basis b v R x : ℝ) - R * v x| ≤ ∑ i, |(b.repr x i : ℝ)| := by
  have he : v x = ∑ i, (b.repr x i:ℝ) * v (b i) := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    simp only [map_zsmul, zsmul_eq_mul]
  simp only [SqTr_round_basis, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_sum, Int.cast_mul]
  rw [he, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_left_comm R, ← mul_sub, abs_mul, abs_sub_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))



theorem SqTr_approx [Module.Finite ℤ G] [IsAddTorsionFree G]
    (S : Finset G) (v : J → G →+ ℝ) (C : ℝ) (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ (W : ℕ) (f : J → G →+ ℤ), 0 < W ∧ k ≤ W ∧
      ∀ j, ∀ x ∈ S, |(f j x:ℝ) / W - C * v j x| ≤ δ := by
  letI : HasUniqueDiv G := ⟨fun {_} hn {x y} =>
    eq_of_nsmul_eq_nsmul_of_addCommute hn (add_comm x y)⟩
  let b := Module.finBasis ℤ G
  let m (x : G) : ℝ := ∑ i, |(b.repr x i:ℝ)|
  obtain ⟨w, hw⟩ := exists_nat_ge ((∑ x ∈ S, m x) / δ)
  let W := w + k + 1
  have hW : 0 < W := by unfold W; omega
  have hW' : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have he : (∑ x ∈ S, m x) / δ ≤ W :=
    hw.trans (Nat.cast_le.mpr (by unfold W; omega))
  refine ⟨W, fun j => SqTr_round_basis b (v j) (C * W), hW, by unfold W; omega, ?_⟩
  intro j x hx
  rw [div_sub' hW'.ne', abs_div, abs_of_pos hW', div_le_iff₀ hW']
  refine le_trans ?_ ((single_le_sum (f := m)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hx).trans ((div_le_iff₀' hd).mp he))
  rw [← mul_assoc, mul_comm (W:ℝ) C]
  exact SqTr_round_error b (v j) (C * W) x


def SqTr_vector (f : J → G →+ ℤ) : G →+ (J → ℤ) where
  toFun x j := f j x
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

lemma SqTr_vector_apply (f : J → G →+ ℤ) (x : G) (j : J) : SqTr_vector f x j = f j x := rfl

end




section
open Finset
open scoped Pointwise Classical

variable {G I J : Type*} [AddCommGroup G] [Fintype I] [Fintype J]
    {u : I → G} {v : J → G →+ ℝ} {Z K : Finset G} {F : G →+ (J → ℤ)}
    {C a N M W k : ℕ}

structure SqTrMesh (v : J → G →+ ℝ) (u : I → G) (Z K : Finset G)
    (a C N M W : ℕ) (F : G →+ (J → ℤ)) : Prop where
  pos : 0 < W
  width : Fintype.card J ≤ W
  target : ∀ g ∈ Z, ∀ j, |(F g j:ℝ) / W - C * v j g| ≤ 1
  diff : ∀ y ∈ (N • K) - (N • K), ∀ j, |(F y j:ℝ) / W - C * v j y| ≤ 1
  size : ∀ y ∈ N • K, ∀ j, |F y j| ≤ (((C*M+1) * W : ℕ) : ℤ)
  rows : ∀ j, ((a:ℝ)+1) * ∑ i, |(F (u i) j:ℝ) / W - C * v j (u i)| ≤ 1

theorem SqTrMesh_exists [Module.Finite ℤ G] [IsAddTorsionFree G]
    (v : J → G →+ ℝ) (u : I → G) (Z K : Finset G) (a C N M : ℕ)
    (hv : ∀ y ∈ N • K, ∀ j, |v j y| ≤ M) :
    ∃ (W : ℕ) (F : G →+ (J → ℤ)), SqTrMesh v u Z K a C N M W F := by
  let T := (Z ∪ (N • K)) ∪ (((N • K) - (N • K)) ∪ (univ.image u))
  let m := ((a:ℝ)+1) * (Fintype.card I : ℝ)
  let δ := 1 / (m + 1)
  have hm : 0 ≤ m := by unfold m; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have h1 : δ ≤ 1 := (div_le_iff₀ (by positivity : 0 < m + 1)).mpr (by linarith)
  obtain ⟨W, f, hp, hw, hf⟩ := SqTr_approx T v C (Fintype.card J) hd
  refine ⟨W, SqTr_vector f, hp, hw, fun g hg j =>
    (hf j g (mem_union.mpr (.inl (mem_union.mpr (.inl hg))))).trans h1,
    fun y hy j => (hf j y (mem_union.mpr (.inr (mem_union.mpr (.inl hy))))).trans h1,
    ?_, ?_⟩
  · intro y hy j
    have h := (hf j y (mem_union.mpr (.inl (mem_union.mpr (.inr hy))))).trans h1
    have hl : |(f j y:ℝ) / W| ≤ (C:ℝ)*M + 1 := by
      have hh := abs_add_le ((f j y:ℝ) / W - C * v j y) (C * v j y)
      rw [sub_add_cancel, abs_mul (C:ℝ), abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) C)] at hh
      linarith only [hh,h,mul_le_mul_of_nonneg_left (hv y hy j) (Nat.cast_nonneg (α:=ℝ) C)]
    rw [abs_div, abs_of_pos ((Nat.cast_pos (α:=ℝ)).mpr hp), div_le_iff₀ (Nat.cast_pos.mpr hp)] at hl
    rw [SqTr_vector_apply]
    exact_mod_cast hl
  · intro j
    have ht (i : I) (_ : i ∈ (univ : Finset I)) :
        |(f j (u i):ℝ) / W - C * v j (u i)| ≤ δ :=
      hf j _ (mem_union.mpr (.inr (mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ i))))))
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ht) (by positivity)) ?_
    rw [sum_const, nsmul_eq_mul, card_univ, ← mul_assoc]
    change m * (1 / (m + 1)) ≤ 1
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith

noncomputable def SqTrEnvelope (u : I → G) (W : ℕ) (F : G →+ (J → ℤ)) (i : I) : ℝ :=
  ∑ j, |(F (u i) j:ℝ) / W|

lemma SqTrMesh.row_sum (h : SqTrMesh v u Z K a C N M W F)
    (hv : ∀ j, ∑ i, |v j (u i)| ≤ 1) (j : J) :
    ∑ i, |(F (u i) j:ℝ) / W| ≤ (C:ℝ)+1 := by
  have he : ∑ i, |(F (u i) j:ℝ) / W - C * v j (u i)| ≤ 1 :=
    (le_mul_of_one_le_left (by positivity) (by simp : (1:ℝ) ≤ (a:ℝ)+1)).trans (h.rows j)
  calc
    _ ≤ ∑ i, (C * |v j (u i)| + |(F (u i) j:ℝ) / W - C * v j (u i)|) := by
      refine sum_le_sum fun i _ => ?_
      have hh := abs_add_le ((C:ℝ) * v j (u i)) ((F (u i) j:ℝ) / W - C * v j (u i))
      rwa [add_sub_cancel, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) C)] at hh
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg _) (hv j)) he

lemma SqTrMesh.envelope (h : SqTrMesh v u Z K a C N M W F)
    (hj : Fintype.card J ≤ k) (hv : ∀ j, ∑ i, |v j (u i)| ≤ 1) :
    ∑ i, SqTrEnvelope u W F i ≤ (k:ℝ) * (C + 1 : ℝ) := by
  unfold SqTrEnvelope
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun j _ => h.row_sum hv j)).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)

lemma SqTrMesh.weighted (h : SqTrMesh v u Z K a C N M W F)
    {x : I → ℝ} (hx : ∀ i, |x i| ≤ (a:ℝ)/2) (j : J) :
    |(SqTrMark (F ∘ u) x j:ℝ) / W - C * ∑ i, x i * v j (u i)| ≤ 2 := by
  let y := ∑ i, x i * (F (u i) j : ℝ)
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr h.pos
  have h1 : |(SqTrMark (F ∘ u) x j:ℝ) / W - y / W| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact (SqTrMark_error (F ∘ u) x j).trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans
      (by exact_mod_cast h.pos : (1:ℝ) ≤ W))
  have h2 : |y / W - C * ∑ i, x i * v j (u i)| ≤ 1 := by
    unfold y
    rw [sum_div, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h.rows j))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (C:ℝ), mul_div_assoc, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [hx i, Nat.cast_nonneg (α:=ℝ) a]) (abs_nonneg _)
  have hh := abs_add_le ((SqTrMark (F ∘ u) x j:ℝ) / W - y / W)
    (y / W - C * ∑ i, x i * v j (u i))
  rw [sub_add_sub_cancel] at hh
  linarith only [h1,h2,hh]

end


section
open Finset
open scoped Pointwise Classical


def SqTrFactor (k N : ℕ) : ℕ := (2*N+4)*(4*2^k)

lemma SqTrFactor_cast (k N : ℕ) :
    (SqTrFactor k N:ℝ) = (2*N+4)*(4*(2:ℝ)^k) := by
  unfold SqTrFactor
  push_cast
  rfl

lemma SqTr_gap_scalar {k N W : ℕ} (hW : 0 < W)
    {g y u : ℤ} {s t z : ℝ}
    (hg : |(g:ℝ) / W - SqTrFactor k N * s| ≤ 1)
    (hy : |(y:ℝ) / W - SqTrFactor k N * t| ≤ 1)
    (hu : |(u:ℝ) / W - SqTrFactor k N * z| ≤ 2)
    (he : |g - u - y| ≤ (2:ℤ) * N * W) :
    |s - z - t| ≤ 1 / (4 * (2:ℝ)^k) := by
  have hp : (0:ℝ) < W := Nat.cast_pos.mpr hW
  have hh : |(g:ℝ) / W - (u:ℝ) / W - (y:ℝ) / W| ≤ 2 * (N:ℝ) := by
    rw [← sub_div, ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact_mod_cast he
  have hC : (0:ℝ) < SqTrFactor k N := by rw [SqTrFactor_cast]; positivity
  apply le_of_mul_le_mul_left _ hC
  rw [← abs_of_pos hC, ← abs_mul, abs_of_pos hC]
  have hfac : (SqTrFactor k N:ℝ) * (1 / (4 * 2^k)) = 2 * (N:ℝ) + 4 := by
    rw [SqTrFactor_cast]
    field_simp
  rw [hfac, abs_le]
  obtain ⟨hl,hr⟩ := abs_le.mp hh
  obtain ⟨gl,gr⟩ := abs_le.mp hg
  obtain ⟨yl,yr⟩ := abs_le.mp hy
  obtain ⟨ul,ur⟩ := abs_le.mp hu
  constructor <;> linarith only [hl,hr,gl,gr,yl,yr,ul,ur]

variable {G D I J : Type*} [AddCommGroup G] [AddCommGroup D] [Fintype I] [Fintype J]
    {u : I → G} {v : J → G →+ ℝ} {Z K : Finset G} {F : G →+ (J → ℤ)}
    {π : G →+ D} {a N M W k : ℕ}


def SqTrSeparated (π : G →+ D) (v : J → G →+ ℝ) (u : I → G) (K : Finset G)
    (N k : ℕ) (g : G) (x : I → ℝ) : Prop :=
  ∀ y ∈ (N • K) - (N • K), π (g - y) = 0 →
    ∃ j, 1 / (4 * (2:ℝ)^k) < |v j g - ∑ i, x i * v j (u i) - v j y|

lemma SqTrMesh.outside (h : SqTrMesh v u Z K a (SqTrFactor k N) N M W F)
    {g : G} (hg : g ∈ Z) {x : I → ℝ} (hx : ∀ i, |x i| ≤ (a:ℝ)/2)
    (hs : SqTrSeparated π v u K N k g x) :
    (π g, F g - SqTrMark (F ∘ u) x) ∉
      (N • SqTrGrid π F K W) - (N • SqTrGrid π F K W) := by
  intro hc
  obtain ⟨y, hy, he, hj⟩ := SqTrGrid_collision hc
  obtain ⟨j, hgap⟩ := hs y hy he
  exact hgap.not_ge (SqTr_gap_scalar h.pos (h.target g hg j)
    (h.diff y hy j) (h.weighted hx j) (hj j))

end




section
open Finset

structure SqTrSpectrum (G I : Type*) [AddCommGroup G] where
  law : SqTrLaw
  theta : law.ι → G →+ UnitAddCircle
  lift : law.ι → I → ℝ
  cap : I → ℝ

variable {G I : Type*} [AddCommGroup G] [Fintype I] {u : I → G} {ε B : ℝ}
    {s : SqTrSpectrum G I} {g : G} {x : I → ℝ}

structure SqTrSpectrum.Accurate (s : SqTrSpectrum G I) (u : I → G) (ε B : ℝ) : Prop where
  mass : 1 - ε ≤ s.law.prob s.law.good
  cap_nonneg : ∀ i, 0 ≤ s.cap i
  total : ∑ i, s.cap i ≤ B
  lifts : ∀ a ∈ s.law.good, ∀ i, s.theta a (u i) = (s.lift a i : UnitAddCircle)
  bound : ∀ a ∈ s.law.good, ∀ i, |s.lift a i| ≤ s.cap i

lemma SqTrSpectrum.Accurate.energy (h : s.Accurate u ε B) {a : s.law.ι}
    (ha : a ∈ s.law.good) : ∑ i, ‖s.theta a (u i)‖ ≤ B := by
  refine le_trans (sum_le_sum (g := s.cap) fun i _ => ?_) h.total
  rw [h.lifts a ha i]
  exact (SqTr_mod_le _).trans (h.bound a ha i)



def SqTrSpectrum.Zero (s : SqTrSpectrum G I) (g : G) (x : I → ℝ) : Prop :=
  ∃ q : s.law.ι → UnitAddCircle,
    (x = 0 → ∀ a, q a = 0) ∧
    (∀ a ∈ s.law.good, ‖q a - (↑(∑ i, x i * s.lift a i) : UnitAddCircle)‖ ≤ 1 / 1000) ∧
    s.law.moment (fun a => s.theta a g - q a) = 0

lemma SqTrSpectrum.Zero.unshifted (h : s.Zero g 0) : s.law.moment (fun a => s.theta a g) = 0 := by
  obtain ⟨q, hq, _, he⟩ := h
  simpa only [hq rfl, sub_zero] using he

lemma SqTrSpectrum.Zero.contradiction (h : s.Zero g x) (hg : 3 / 4 ≤ s.law.prob s.law.good)
    (ht : ∀ a ∈ s.law.good,
      ‖s.theta a g - (↑(∑ i, x i * s.lift a i) : UnitAddCircle)‖ ≤ 1 / 32) : False := by
  obtain ⟨q, _, hq, he⟩ := h
  refine (s.law.moment_ne_zero hg _ ?_) he
  intro a ha
  have hh := norm_sub_le_norm_sub_add_norm_sub (s.theta a g)
    (↑(∑ i, x i * s.lift a i) : UnitAddCircle) (q a)
  have hq' := hq a ha
  rw [norm_sub_rev] at hq'
  linarith only [hh, hq', ht a ha]



lemma SqTrSpectrum.Accurate.trim (h : s.Accurate u ε B) (T : Finset I) (δ : ℝ) :
    ∃ U ⊆ T, ((T.card:ℝ) - U.card) * δ ≤ B ∧
      ∀ a ∈ s.law.good, ∀ i ∈ U, |s.lift a i| ≤ δ := by
  classical
  let U := T.filter fun i => s.cap i ≤ δ
  have hu : U ⊆ T := filter_subset _ _
  refine ⟨U, hu, ?_, fun a ha i hi => (h.bound a ha i).trans (mem_filter.mp hi).2⟩
  rw [← Nat.cast_sub (card_le_card hu), ← card_sdiff_of_subset hu, ← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (f := s.cap) (subset_univ (T \ U))
    (fun i _ _ => h.cap_nonneg i)).trans h.total)
  refine sum_le_sum fun i hi => ?_
  obtain ⟨ht, hn⟩ := mem_sdiff.mp hi
  exact le_of_not_ge (fun he => hn (mem_filter.mpr ⟨ht, he⟩))

end





section
open Finset
open scoped Pointwise Classical

def SqTrPrice (k N d M : ℕ) : ℕ :=
  d * (SqTrFactor k N * M + 1 + N + 1)^k

def SqTrCost (k N : ℕ) : ℝ := (k:ℝ) * (SqTrFactor k N + 1 : ℝ)

def SqTrBudget (k N d M : ℕ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∃ L r : ℕ, L + 1 ≤ N ∧ (r+1)*L ≤ N ∧
    (SqTrPrice k N d M : ℝ) < (1001 / 1000 : ℝ)^L ∧
    (SqTrPrice k N d M : ℝ) ≤ ε * ((2:ℝ)^r)^2

variable {G D I J : Type*} [AddCommGroup G] [AddCommGroup D] [Fintype I] [Fintype J]
    {u : I → G} {v : J → G →+ ℝ} {Z K : Finset G} {F : G →+ (J → ℤ)}
    {π : G →+ D} {a N M W k d : ℕ} {ε : ℝ}

lemma SqTrMesh.packet (h : SqTrMesh v u Z K a (SqTrFactor k N) N M W F)
    (hj : Fintype.card J ≤ k) (h0 : (0:G) ∈ K) (hπ : ((N • K).image π).card ≤ d)
    (hc : SqTrBudget k N d M ε) :
    ∃ (P : SqTrLaw) (χ : P.ι → (D × (J → ℤ)) →+ UnitAddCircle),
      1 - ε ≤ P.prob P.good ∧
      (∀ r ∈ P.good, ∀ b ∈ SqTrGrid π F K W, ‖χ r b‖ ≤ 1 / 1000) ∧
      ∀ g ∈ Z, ∀ x : I → ℝ, (∀ i, |x i| ≤ (a:ℝ)/2) →
        SqTrSeparated π v u K N k g x →
        P.moment (fun r => χ r (π g, F g - SqTrMark (F ∘ u) x)) = 0 := by
  let B := SqTrGrid π F K W
  obtain ⟨hε, L, r, hL, hr, h1, h2⟩ := hc
  have hg : ((N • B).card:ℝ) ≤ (SqTrPrice k N d M:ℝ) * B.card := by
    exact_mod_cast SqTrGrid_volume h0 hj hπ h.size
  obtain ⟨T, ht⟩ := SqTrMark_finite (F ∘ u) (by positivity : 0 ≤ (a:ℝ)/2)
  let Y := (Z ×ˢ T).image fun p => (π p.1, F p.1 - p.2)
  have hz : (0 : D × (J → ℤ)) ∈ B := SqTrGrid_zero π F h0 W
  have hp : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr ⟨_, hz⟩
  obtain ⟨P, χ, hm, hb, he⟩ := SqTr_packet B Y hz hL hr hε
    (hg.trans_lt (mul_lt_mul_of_pos_right h1 hp))
    (hg.trans (mul_le_mul_of_nonneg_right h2 hp.le))
  refine ⟨P, χ, hm, hb, fun g hgz x hx hs => he _ ?_ (h.outside hgz hx hs)⟩
  exact mem_image.mpr ⟨(g, SqTrMark (F ∘ u) x), mem_product.mpr ⟨hgz, ht _ hx⟩, rfl⟩

lemma SqTr_grid_coefficients {P : SqTrLaw} {χ : P.ι → (D × (J → ℤ)) →+ UnitAddCircle}
    (h0 : (0:G) ∈ K) (hW : 0 < W)
    (hb : ∀ r ∈ P.good, ∀ b ∈ SqTrGrid π F K W, ‖χ r b‖ ≤ 1 / 1000) :
    ∃ η : P.ι → J → ℝ, ∀ r ∈ P.good,
      (∀ j, |η r j| * W ≤ 1 / 1000) ∧
      ∀ z, χ r (0, z) = (SqTrPair (η r) z : UnitAddCircle) := by
  have h (r : P.ι) : ∃ y : J → ℝ, r ∈ P.good →
      (∀ j, |y j| * W ≤ 1 / 1000) ∧
      ∀ z, χ r (0, z) = (SqTrPair y z : UnitAddCircle) := by
    by_cases hr : r ∈ P.good
    · obtain ⟨η, hη, he⟩ := SqTr_axes (J := J) (b := 1/1000) (by norm_num) hW
        ((χ r).comp (AddMonoidHom.inr D (J → ℤ))) (fun j n hn =>
          hb r hr _ (SqTrGrid_core π F h0 (SqTrUnit_box j hn)))
      exact ⟨η, fun _ => ⟨hη, he⟩⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  exact Classical.skolem.mp h

noncomputable def SqTr_grid_spectrum (π : G →+ D) (F : G →+ (J → ℤ)) (u : I → G)
    (W : ℕ) (P : SqTrLaw) (χ : P.ι → (D × (J → ℤ)) →+ UnitAddCircle)
    (η : P.ι → J → ℝ) : SqTrSpectrum G I where
  law := P
  theta r := (χ r).comp (π.prod F)
  lift r i := SqTrPair (η r) (F (u i))
  cap := SqTrEnvelope u W F

lemma SqTr_grid_zero {P : SqTrLaw} {χ : P.ι → (D × (J → ℤ)) →+ UnitAddCircle}
    {η : P.ι → J → ℝ} (hW : 0 < W) (hJ : Fintype.card J ≤ W)
    (hη : ∀ r ∈ P.good, (∀ j, |η r j| * W ≤ 1 / 1000) ∧
      ∀ z, χ r (0, z) = (SqTrPair (η r) z : UnitAddCircle))
    {g : G} {x : I → ℝ}
    (he : P.moment (fun r => χ r (π g, F g - SqTrMark (F ∘ u) x)) = 0) :
    (SqTr_grid_spectrum π F u W P χ η).Zero g x := by
  let z := SqTrMark (F ∘ u) x
  refine ⟨fun r => χ r (0, z), ?_, ?_, ?_⟩
  · intro hx r
    simp only [z, hx, SqTrMark_zero]
    exact map_zero (χ r)
  · intro r hr
    change ‖χ r (0, z) - (↑(∑ i, x i * SqTrPair (η r) (F (u i))) : UnitAddCircle)‖ ≤ _
    rw [(hη r hr).2, ← AddCircle.coe_sub]
    exact (SqTr_mod_le _).trans (SqTrMark_pair hW hJ (hη r hr).1 (F ∘ u) x)
  · change P.moment (fun r => χ r (π g, F g) - χ r (0, z)) = 0
    have hh : (π g, F g) - ((0, z) : D × (J → ℤ)) = (π g, F g - z) := by
      rw [Prod.mk_sub_mk, sub_zero]
    simp_rw [← map_sub, hh]
    exact he



theorem SqTr_grid_law [Module.Finite ℤ G] [IsAddTorsionFree G]
    (π : G →+ D) (v : J → G →+ ℝ) (u : I → G) (Z K : Finset G) (a : ℕ)
    (hu : ∀ i, π (u i) = 0) (hj : Fintype.card J ≤ k)
    (hv : ∀ j, ∑ i, |v j (u i)| ≤ 1) (h0 : (0:G) ∈ K)
    (hπ : ((N • K).image π).card ≤ d) (hM : ∀ y ∈ N • K, ∀ j, |v j y| ≤ M)
    (hc : SqTrBudget k N d M ε) :
    ∃ s : SqTrSpectrum G I, s.Accurate u ε (SqTrCost k N) ∧
      (∀ r ∈ s.law.good, ∀ y ∈ K, ‖s.theta r y‖ ≤ 1 / 1000) ∧
      ∀ g ∈ Z, ∀ x : I → ℝ, (∀ i, |x i| ≤ (a:ℝ)/2) →
        SqTrSeparated π v u K N k g x → s.Zero g x := by
  obtain ⟨W, F, h⟩ := SqTrMesh_exists v u Z K a (SqTrFactor k N) N M hM
  obtain ⟨P, χ, hm, hb, he⟩ := h.packet hj h0 hπ hc
  obtain ⟨η, hη⟩ := SqTr_grid_coefficients h0 h.pos hb
  refine ⟨SqTr_grid_spectrum π F u W P χ η,
    ⟨hm, fun _ => sum_nonneg fun _ _ => abs_nonneg _, h.envelope hj hv, ?_, ?_⟩,
    fun r hr y hy => hb r hr _ (SqTrGrid_center π F hy W),
    fun g hg x hx hs => SqTr_grid_zero h.pos h.width hη (he g hg x hx hs)⟩
  · intro r hr i
    change χ r (π (u i), F (u i)) = (SqTrPair (η r) (F (u i)) : UnitAddCircle)
    rw [hu, (hη r hr).2]
  · intro r hr i
    exact SqTrPair_bound h.pos (η := η r)
      (fun j => ((hη r hr).1 j).trans (by norm_num)) (F (u i))

end
