import Mathlib

-- CDef
section
/-! Congruence modulo the varying prime, with a single finite type witness. -/
namespace CE
open Filter

/-- There is a fixed finitely generated ring which contains the quotients
by the primes for all sufficiently large indices. -/
def Vanish {H : Type} [CommRing H] (P : ℕ → ℕ) (x : ℕ → H) : Prop :=
  ∃ A : Subalgebra ℤ H, A.FG ∧
    ∀ᶠ n in atTop, ∃ y ∈ A, x n = (P n : H) * y

def Cong {H : Type} [CommRing H] (P : ℕ → ℕ) (x y : ℕ → H) : Prop :=
  Vanish P (fun n => x n - y n)

def Bounded {H : Type} [CommRing H] (x : ℕ → H) : Prop :=
  ∃ A : Subalgebra ℤ H, A.FG ∧ ∀ᶠ n in atTop, x n ∈ A

end CE

end

-- CMods
section
namespace CE
open Filter
noncomputable section
open scoped Classical
variable {H K I : Type} [CommRing H] [CommRing K]
variable {P : ℕ → ℕ} {x y z w : ℕ → H}

theorem Bounded.const (a : H) : Bounded (fun _ => a) :=
  ⟨_, Subalgebra.fg_adjoin_finset (R := ℤ) {a},
    Eventually.of_forall (fun _ => Algebra.subset_adjoin (Finset.mem_singleton_self _))⟩

theorem Bounded.int (c : ℕ → ℤ) : Bounded (fun n => (c n:H)) :=
  ⟨⊥, Subalgebra.fg_bot, Eventually.of_forall (fun _ => Subalgebra.intCast_mem _ _)⟩

theorem Bounded.pow (hx : Bounded x) (p : ℕ → ℕ) :
    Bounded (fun n => x n ^ p n) := by
  obtain ⟨A,ha,h⟩ := hx
  exact ⟨A,ha,h.mono (fun _ hy => A.pow_mem hy _)⟩

theorem Bounded.add (hx : Bounded x) (hy : Bounded y) :
    Bounded (fun n => x n + y n) := by
  obtain ⟨A,ha,h⟩ := hx
  obtain ⟨B,hb,k⟩ := hy
  refine ⟨_,ha.sup hb,?_⟩
  filter_upwards [h,k] with n h1 h2
  exact (A ⊔ B : Subalgebra ℤ H).add_mem
    ((show A ≤ A ⊔ B from le_sup_left) h1) ((show B ≤ A ⊔ B from le_sup_right) h2)

theorem Bounded.neg (hx : Bounded x) : Bounded (fun n => -x n) := by
  obtain ⟨A,ha,h⟩ := hx
  exact ⟨A,ha,h.mono (fun _ hy => A.neg_mem hy)⟩

theorem Bounded.sub (hx : Bounded x) (hy : Bounded y) :
    Bounded (fun n => x n - y n) := by simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem Bounded.mul (hx : Bounded x) (hy : Bounded y) :
    Bounded (fun n => x n * y n) := by
  obtain ⟨A,ha,h⟩ := hx
  obtain ⟨B,hb,k⟩ := hy
  refine ⟨_,ha.sup hb,?_⟩
  filter_upwards [h,k] with n h1 h2
  exact (A ⊔ B : Subalgebra ℤ H).mul_mem
    ((show A ≤ A ⊔ B from le_sup_left) h1) ((show B ≤ A ⊔ B from le_sup_right) h2)

theorem Bounded.sum (s : Finset I) (f : I → ℕ → H) (h : ∀ i ∈ s, Bounded (f i)) :
    Bounded (fun n => ∑ i ∈ s, f i n) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Bounded.const (0:H))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Bounded.prod (s : Finset I) (f : I → ℕ → H) (h : ∀ i ∈ s, Bounded (f i)) :
    Bounded (fun n => ∏ i ∈ s, f i n) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Bounded.const (1:H))
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Vanish.of_eq_zero (h : ∀ᶠ n in atTop, x n = 0) : Vanish P x := by
  exact ⟨⊥,Subalgebra.fg_bot,h.mono fun _ e =>
    ⟨0,zero_mem _,e.trans (mul_zero _).symm⟩⟩

theorem Vanish.add (hx : Vanish P x) (hy : Vanish P y) :
    Vanish P (fun n => x n + y n) := by
  obtain ⟨A,ha,h⟩ := hx
  obtain ⟨B,hb,k⟩ := hy
  refine ⟨_,ha.sup hb,?_⟩
  filter_upwards [h,k] with n h1 h2
  obtain ⟨a,h1,he⟩ := h1
  obtain ⟨b,h2,hf⟩ := h2
  exact ⟨a+b,(A ⊔ B : Subalgebra ℤ H).add_mem
    ((show A ≤ A ⊔ B from le_sup_left) h1) ((show B ≤ A ⊔ B from le_sup_right) h2),
    by rw [he,hf,mul_add]⟩

theorem Vanish.neg (hx : Vanish P x) : Vanish P (fun n => -x n) := by
  obtain ⟨A,ha,h⟩ := hx
  refine ⟨A,ha,?_⟩
  filter_upwards [h] with n h1
  obtain ⟨a,h1,he⟩ := h1
  exact ⟨-a,A.neg_mem h1,by rw [he,mul_neg]⟩

theorem Vanish.sub (hx : Vanish P x) (hy : Vanish P y) :
    Vanish P (fun n => x n - y n) := by simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem Vanish.mul (hx : Vanish P x) (hy : Bounded y) :
    Vanish P (fun n => x n * y n) := by
  obtain ⟨A,ha,h⟩ := hx
  obtain ⟨B,hb,k⟩ := hy
  refine ⟨_,ha.sup hb,?_⟩
  filter_upwards [h,k] with n h1 h2
  obtain ⟨a,h1,he⟩ := h1
  exact ⟨a*y n,(A ⊔ B : Subalgebra ℤ H).mul_mem
    ((show A ≤ A ⊔ B from le_sup_left) h1) ((show B ≤ A ⊔ B from le_sup_right) h2),
    by rw [he,mul_assoc]⟩

theorem Vanish.sum (s : Finset I) (f : I → ℕ → H) (h : ∀ i ∈ s, Vanish P (f i)) :
    Vanish P (fun n => ∑ i ∈ s, f i n) := by
  induction s using Finset.induction_on with
  | empty => apply Vanish.of_eq_zero; simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Cong.refl (P : ℕ → ℕ) (x : ℕ → H) : Cong P x x :=
  Vanish.of_eq_zero (Eventually.of_forall fun _ => sub_self _)

theorem Cong.symm (h : Cong P x y) : Cong P y x := by
  simpa only [Cong,neg_sub] using (Vanish.neg h)

theorem Cong.trans (h : Cong P x y) (k : Cong P y z) : Cong P x z := by
  simpa only [Cong,sub_add_sub_cancel] using (Vanish.add h k)

theorem Cong.vanish (h : Cong P x y) (k : Vanish P y) : Vanish P x := by
  simpa only [sub_add_cancel] using (Vanish.add h k)

theorem Cong.mul (h : Cong P x y) (k : Cong P z w) (hy : Bounded y) (hz : Bounded z) :
    Cong P (fun n => x n * z n) (fun n => y n * w n) := by
  have hv := (Vanish.mul h hz).add (Vanish.mul k hy)
  have he : (fun n => (x n-y n)*z n+(z n-w n)*y n) = fun n => x n*z n-y n*w n := by
    funext n; ring
  rw [he] at hv
  exact hv

end
end CE

end

-- CSaturate
section
namespace CE
open Filter
noncomputable section
open scoped Classical
variable {R H : Type} [CommRing R] [Field H]
variable {P : ℕ → ℕ}

/-- The integer torsion in a fixed principal quotient has bounded exponent. -/
theorem torsion [IsNoetherianRing R] (g : R) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ n : ℕ, n ≠ 0 → ∀ x : R, g ∣ (n:R) * x → g ∣ (m:R) * x := by
  let J : Ideal R := {
    carrier := {x | ∃ n : ℕ, n ≠ 0 ∧ g ∣ (n:R) * x}, add_mem' := by
      rintro a b ⟨n,hn,ha⟩ ⟨m,hm,hb⟩
      refine ⟨n*m,mul_ne_zero hn hm,?_⟩
      rw [Nat.cast_mul,mul_add]
      apply dvd_add
      · rw [mul_comm (n:R),mul_assoc]; exact dvd_mul_of_dvd_right ha _
      · rw [mul_assoc]; exact dvd_mul_of_dvd_right hb _
    zero_mem' := ⟨1,one_ne_zero,by simp⟩
    smul_mem' := by
      rintro a b ⟨n,hn,hb⟩
      exact ⟨n,hn,by rw [smul_eq_mul,mul_left_comm]; exact dvd_mul_of_dvd_right hb _⟩ }
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian (J : Submodule R R)
  have hx : ∀ x ∈ s, ∃ n : ℕ, n ≠ 0 ∧ g ∣ (n:R) * x := fun x hx =>
    (show x ∈ J by rw [← hs]; exact Submodule.subset_span hx)
  choose! n hn hd using hx
  let m := ∏ i ∈ s, n i
  refine ⟨m,Finset.prod_ne_zero_iff.mpr hn,?_⟩
  intro l hl x h
  have ha : x ∈ J := ⟨l,hl,h⟩
  clear h
  rw [← hs] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    have htt : (n x:R) ∣ (m:R) := Nat.cast_dvd_cast (Finset.dvd_prod_of_mem n hx)
    exact dvd_trans (hd x hx) (mul_dvd_mul_right htt x)
  | zero => simp
  | add x y _ _ hu hv => rw [mul_add]; exact dvd_add hu hv
  | smul a x _ hu => rw [smul_eq_mul,mul_left_comm]; exact dvd_mul_of_dvd_right hu _

theorem saturate [IsDomain R] [IsNoetherianRing R] (g : R) (hg : g ≠ 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (x : R) (k : ℕ), (p:R) ∣ g^k * x → (p:R) ∣ x := by
  obtain ⟨m,hm,ht⟩ := torsion g
  filter_upwards [eventually_gt_atTop m] with p hgt hp
  have hc : IsCoprime (p:ℤ) (m:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm) hgt)
  have hc' : IsCoprime (p:R) (m:R) := by simpa using hc.map (algebraMap ℤ R)
  have h1 (x : R) (h : (p:R) ∣ g*x) : (p:R) ∣ x := by
    obtain ⟨y,he⟩ := h
    have hd := ht p hp.ne_zero y ⟨x,he.symm⟩
    obtain ⟨z,hz⟩ := hd
    apply hc'.dvd_of_dvd_mul_left
    refine ⟨z,mul_left_cancel₀ hg ?_⟩
    rw [mul_left_comm g (m:R),he,mul_left_comm (m:R),hz,mul_left_comm]
  intro x k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_assoc]; exact fun h => ih (h1 _ h)

theorem clear_integral {K : Type} [Field K] [Algebra K H] (O : Subalgebra K H)
    (hO : ∀ x : H, x ∉ O → x⁻¹ ∈ O)
    (A B : Subalgebra ℤ H) (ha : A.FG) (hb : B.FG) (hbo : B ≤ O.restrictScalars ℤ) :
    ∃ D : Subalgebra ℤ H, D.FG ∧ D ≤ O.restrictScalars ℤ ∧ B ≤ D ∧
      ∃ g ∈ D, g ≠ 0 ∧ ∀ y ∈ A, ∃ k : ℕ, g^k * y ∈ D := by
  obtain ⟨s,rfl⟩ := ha
  let d := fun x : H => if x ∈ O then (1:H) else x⁻¹
  let a := fun x : H => d x * x
  have hd0 (x : H) : d x ≠ 0 := by
    unfold d; split
    · exact one_ne_zero
    · rename_i h; exact inv_ne_zero (fun he => h (he ▸ O.zero_mem))
  have hd (x : H) : d x ∈ O := by
    unfold d; split
    · exact O.one_mem
    · exact hO _ ‹_›
  have ha (x : H) : a x ∈ O := by
    unfold a d; split
    · simpa using (show x ∈ O from ‹_›)
    · rename_i h
      rw [inv_mul_cancel₀ (show x ≠ 0 from fun he => h (he ▸ O.zero_mem))]
      exact O.one_mem
  let t := s.image d ∪ s.image a
  let D := B ⊔ Algebra.adjoin ℤ (t : Set H)
  have hD : ∀ x ∈ t, x ∈ D := fun _ h =>
    (show Algebra.adjoin ℤ _ ≤ D from le_sup_right) (Algebra.subset_adjoin h)
  have hdd : ∀ x ∈ s, d x ∈ D := fun x hx =>
    hD _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  let g := ∏ x ∈ s, d x
  refine ⟨D,hb.sup (Subalgebra.fg_adjoin_finset t),sup_le hbo ?_,le_sup_left,g,
    D.prod_mem hdd,Finset.prod_ne_zero_iff.mpr (fun x _ => hd0 x),?_⟩
  · apply Algebra.adjoin_le
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx <;> obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    · exact hd _
    · exact ha _
  have hg : g ∈ D := D.prod_mem hdd
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    refine ⟨1,?_⟩
    rw [pow_one,show g = (∏ y ∈ s.erase x, d y) * d x from (Finset.prod_erase_mul _ d hx).symm,mul_assoc]
    exact D.mul_mem (D.prod_mem (fun _ h => hdd _ (Finset.mem_of_mem_erase h)))
      (hD (a x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  | algebraMap r => exact ⟨0,by simp⟩
  | add x y _ _ h k =>
    obtain ⟨i,h⟩ := h
    obtain ⟨j,k⟩ := k
    refine ⟨i+j,?_⟩
    rw [pow_add,mul_add,mul_comm _ (g^j),mul_assoc, mul_comm (g^j) (g^i),
      mul_assoc (g^i)]
    exact D.add_mem (D.mul_mem (D.pow_mem hg _) h) (D.mul_mem (D.pow_mem hg _) k)
  | mul x y _ _ h k =>
    obtain ⟨i,h⟩ := h
    obtain ⟨j,k⟩ := k
    refine ⟨i+j,?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact D.mul_mem h k

/-- Descent of congruences to a fixed finitely generated ring of integral elements. -/
theorem descend {K : Type} [Field K] [Algebra K H] (O : Subalgebra K H)
    (hO : ∀ x : H, x ∉ O → x⁻¹ ∈ O) (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop)
    (x : ℕ → H) (h : Vanish P x) (B : Subalgebra ℤ H) (hb : B.FG)
    (hbo : B ≤ O.restrictScalars ℤ) (hx : ∀ᶠ n in atTop, x n ∈ B) :
    ∃ D : Subalgebra ℤ H, D.FG ∧ D ≤ O.restrictScalars ℤ ∧ B ≤ D ∧
      ∀ᶠ n in atTop, ∃ y ∈ D, x n = (P n : H) * y := by
  obtain ⟨A,ha,h⟩ := h
  obtain ⟨D,hd,hdo,hbd,g,hg,hg0,hclear⟩ := clear_integral O hO A B ha hb hbo
  let : Algebra.FiniteType ℤ D := D.fg_iff_finiteType.mp hd
  let : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing ℤ D
  let g' : D := ⟨g,hg⟩
  have h0 : g' ≠ 0 := fun h => hg0 (congrArg D.val h)
  refine ⟨D,hd,hdo,hbd,?_⟩
  filter_upwards [h,hx,ht.eventually (saturate g' h0)] with n hn hxn hs
  obtain ⟨y,hy,he⟩ := hn
  obtain ⟨k,hk⟩ := hclear y hy
  let b : D := ⟨x n,hbd hxn⟩
  have hh : (P n:D) ∣ g'^k * b := by
    refine ⟨⟨g^k*y,hk⟩,?_⟩
    apply Subtype.ext
    change D.val (g'^k * b) = D.val ((P n:D) * ⟨g^k*y,hk⟩)
    rw [map_mul,map_pow,map_mul,map_natCast]
    exact (show g^k * x n = (P n:H) * (g^k*y) by rw [he,mul_left_comm])
  obtain ⟨a,ha⟩ := hs (hp n) b k hh
  refine ⟨a,a.2,?_⟩
  have he' := congrArg D.val ha
  rw [map_mul,map_natCast] at he'
  exact he'

end
end CE

end

-- CFull
section
namespace CE
open Filter
noncomputable section
open scoped Classical
variable {H : Type} [Field H] {S D : Subalgebra ℤ H} {P : ℕ → ℕ}

def Full (S : Subalgebra ℤ H) : Prop :=
  ∀ x : H, ∃ d ∈ S, d ≠ 0 ∧ d*x ∈ S

theorem Full.mono (h : Full S) (hle : S ≤ D) : Full D := by
  intro x
  obtain ⟨d,hd,h0,hx⟩ := h x
  exact ⟨d,hle hd,h0,hle hx⟩

theorem full_exists (H : Type) [Field H] [Algebra ℚ H] [Algebra.EssFiniteType ℚ H] :
    ∃ S : Subalgebra ℤ H, S.FG ∧ Full S := by
  obtain ⟨s,hs⟩ := IntermediateField.fg_top ℚ H
  let S := Algebra.adjoin ℤ (s : Set H)
  refine ⟨S, Subalgebra.fg_adjoin_finset _,?_⟩
  let : CharZero H := ⟨fun _ _ h => Nat.cast_injective (R := ℚ)
    ((algebraMap ℚ H).injective (by simpa using h))⟩
  intro x
  have hx : x ∈ IntermediateField.adjoin ℚ (s : Set H) := by rw [hs]; trivial
  induction hx using IntermediateField.adjoin_induction ℚ with
  | mem x hx => exact ⟨1,S.one_mem,one_ne_zero,by rw [one_mul]; exact Algebra.subset_adjoin hx⟩
  | algebraMap q =>
    have h0 : (q.den:H) ≠ 0 := by exact_mod_cast q.den_ne_zero
    refine ⟨(q.den:H),S.natCast_mem _,h0,?_⟩
    have hm := congrArg (algebraMap ℚ H) (Rat.num_div_den q)
    rw [← hm,map_div₀,map_natCast,map_intCast,mul_div_cancel₀ _ h0]
    exact S.intCast_mem _
  | add x y _ _ h k =>
    obtain ⟨a,ha,ha0,h⟩ := h
    obtain ⟨b,hb,hb0,k⟩ := k
    refine ⟨a*b,S.mul_mem ha hb,mul_ne_zero ha0 hb0,?_⟩
    rw [mul_add,mul_comm a b,mul_assoc,mul_comm b a,mul_assoc a]
    exact S.add_mem (S.mul_mem hb h) (S.mul_mem ha k)
  | inv x _ h =>
    by_cases h0 : x = 0
    · exact ⟨1,S.one_mem,one_ne_zero,by simp [h0]⟩
    obtain ⟨a,ha,ha0,h⟩ := h
    exact ⟨_,h,mul_ne_zero ha0 h0,by rw [mul_inv_cancel_right₀ h0]; exact ha⟩
  | mul x y _ _ h k =>
    obtain ⟨a,ha,ha0,h⟩ := h
    obtain ⟨b,hb,hb0,k⟩ := k
    refine ⟨a*b,S.mul_mem ha hb,mul_ne_zero ha0 hb0,?_⟩
    rw [mul_mul_mul_comm]
    exact S.mul_mem h k

theorem Full.clear (h : Full D) {A : Subalgebra ℤ H} (ha : A.FG) :
    ∃ g ∈ D, g ≠ 0 ∧ ∀ y ∈ A, ∃ k : ℕ, g^k * y ∈ D := by
  obtain ⟨s,rfl⟩ := ha
  choose d hd hd0 ha using h
  have hdd : ∀ x ∈ s, d x ∈ D := fun x _ => hd x
  let g := ∏ x ∈ s, d x
  refine ⟨g,D.prod_mem hdd,Finset.prod_ne_zero_iff.mpr (fun x _ => hd0 x),?_⟩
  have hg : g ∈ D := D.prod_mem hdd
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    refine ⟨1,?_⟩
    rw [pow_one,show g = (∏ y ∈ s.erase x, d y) * d x from (Finset.prod_erase_mul _ d hx).symm,mul_assoc]
    exact D.mul_mem (D.prod_mem (fun _ h => hdd _ (Finset.mem_of_mem_erase h)))
      (ha x)
  | algebraMap r => exact ⟨0,by simp⟩
  | add x y _ _ h k =>
    obtain ⟨i,h⟩ := h
    obtain ⟨j,k⟩ := k
    refine ⟨i+j,?_⟩
    rw [pow_add,mul_add,mul_comm _ (g^j),mul_assoc, mul_comm (g^j) (g^i),
      mul_assoc (g^i)]
    exact D.add_mem (D.mul_mem (D.pow_mem hg _) h) (D.mul_mem (D.pow_mem hg _) k)
  | mul x y _ _ h k =>
    obtain ⟨i,h⟩ := h
    obtain ⟨j,k⟩ := k
    refine ⟨i+j,?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact D.mul_mem h k

theorem Full.descend (h : Full S) (hs : S.FG)
    (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop)
    {x : ℕ → H} (hx : ∀ᶠ n in atTop, x n ∈ S) (hv : Vanish P x) :
    ∀ᶠ n in atTop, ∃ y ∈ S, x n = (P n:H)*y := by
  obtain ⟨A,ha,hv⟩ := hv
  obtain ⟨g,hg,hg0,hclear⟩ := h.clear ha
  let : Algebra.FiniteType ℤ S := S.fg_iff_finiteType.mp hs
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  let g' : S := ⟨g,hg⟩
  have h0 : g' ≠ 0 := fun h => hg0 (congrArg S.val h)
  filter_upwards [hv,hx,ht.eventually (saturate g' h0)] with n hn hxn hs
  obtain ⟨y,hy,he⟩ := hn
  obtain ⟨k,hk⟩ := hclear y hy
  let b : S := ⟨x n,hxn⟩
  have hh : (P n:S) ∣ g'^k * b := by
    refine ⟨⟨g^k*y,hk⟩,?_⟩
    apply Subtype.ext
    change S.val (g'^k * b) = S.val ((P n:S) * ⟨g^k*y,hk⟩)
    rw [map_mul,map_pow,map_mul,map_natCast]
    exact (show g^k * x n = (P n:H) * (g^k*y) by rw [he,mul_left_comm])
  obtain ⟨a,ha⟩ := hs (hp n) b k hh
  refine ⟨a,a.2,?_⟩
  have he' := congrArg S.val ha
  rw [map_mul,map_natCast] at he'
  exact he'

end
end CE

end

-- CScale
section
namespace CE
open Filter Topology
noncomputable section
open scoped Classical
variable {H : Type} [Field H] {v : AbsoluteValue H ℝ}

def Gap (v : AbsoluteValue H ℝ) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∀ a : H, Real.log (v a) ≤ 0 ∨ τ ≤ Real.log (v a)

/-- There is room to scale the differential operators in a strict test.
For a discrete value group use a maximizing chart with no loss. -/
theorem choose_scale {z : ℝ} (hz : z < 1) (v : AbsoluteValue H ℝ) (k : ℕ) :
    ∃ (a : H) (c : ℝ), a ≠ 0 ∧ z < v a ^ k ∧ 1 ≤ c ∧
      (c = 1 → Gap v) ∧
      ((a = 1 ∧ c = 1 ∧ Gap v) ∨ (v a * c < 1 ∧ v a * c * c ≤ 1)) := by
  by_cases h : Gap v
  · exact ⟨1,1,one_ne_zero,by simpa using hz,le_rfl,fun _ => h,.inl ⟨rfl,rfl,h⟩⟩
  have hp : ∀ᶠ t : ℝ in 𝓝 0, z < (Real.exp t)⁻¹ ^ k := by
    have hc : ContinuousAt (fun t : ℝ => (Real.exp t)⁻¹ ^ k) 0 := by fun_prop (disch := positivity)
    exact hc.eventually (lt_mem_nhds (by simpa using hz))
  obtain ⟨τ,hτ,hp⟩ := Metric.eventually_nhds_iff.mp hp
  unfold Gap at h
  push Not at h
  obtain ⟨x,hpos,hlt⟩ := h τ hτ
  have hv : 1 < v x := by
    by_contra! hn
    exact hpos.not_ge (Real.log_nonpos (v.nonneg _) hn)
  have hh := hp (y := Real.log (v x)) (by rwa [Real.dist_eq,sub_zero,abs_of_pos hpos])
  rw [Real.exp_log (zero_lt_one.trans hv),← map_inv₀] at hh
  have h1 : v (x⁻¹) < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv
  have hc : ∀ᶠ c : ℝ in 𝓝[>] 1, v (x⁻¹)*c*c < 1 := by
    have ht : ContinuousAt (fun c => v (x⁻¹)*c*c) 1 := by fun_prop
    exact (ht.eventually (gt_mem_nhds (by simpa using h1))).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,hc,hg⟩ := (hc.and (show ∀ᶠ c : ℝ in 𝓝[>] 1, 1 < c from self_mem_nhdsWithin)).exists
  have hne : x ≠ 0 := by intro he; rw [he,map_zero] at hv; exact one_pos.not_gt hv
  have hn := mul_nonneg (v.nonneg (x⁻¹)) (zero_le_one.trans hg.le)
  exact ⟨x⁻¹,c,inv_ne_zero hne,hh,hg.le,fun he => (hg.ne' he).elim,
    .inr ⟨(le_mul_of_one_le_right hn hg.le).trans_lt hc,hc.le⟩⟩

theorem nontrivial_of_gap_test {x y : H} (hy : y ≠ 0) {C : ℝ} (hc : 1 ≤ C)
    (h : v y * C < v x) :
    ∃ s : H, 0 < v s ∧ v s < 1 := by
  have hl : v y < v x := (le_mul_of_one_le_right (v.nonneg _) hc).trans_lt h
  have h0 := (v.pos hy).trans hl
  refine ⟨y/x,?_,?_⟩
  · rw [map_div₀]; exact div_pos (v.pos hy) h0
  rw [map_div₀]; exact (div_lt_one h0).mpr hl

theorem weight_one {I : Type} [Fintype I] (t : I → H) (v : AbsoluteValue H ℝ) :
    1 ≤ ∏ i, max 1 (v (t i)) ^ 2 :=
  Finset.one_le_prod₀ (fun _ _ => one_le_pow₀ (le_max_left ..))

end
end CE

end

-- CParam
section
namespace CE
open Filter
noncomputable section
open scoped Classical
variable {F H I : Type} [Field F] [Field H] [CharZero F] [CharZero H]
  [Algebra ℚ F] [Algebra F H] [Algebra ℚ H] {v : AbsoluteValue H ℝ} {t : I → F}

def trivialOn (v : AbsoluteValue H ℝ) (F : Type) [Field F] [Algebra F H] : Prop :=
  ∀ a : F, a ≠ 0 → v (algebraMap F H a) = 1

omit [Algebra ℚ F] [Algebra ℚ H] [CharZero F] [CharZero H] in
theorem small_scalar (h : ¬ trivialOn v F) : ∃ a : F, a ≠ 0 ∧ v (algebraMap F H a) < 1 := by
  unfold trivialOn at h
  push Not at h
  obtain ⟨a,ha,h⟩ := h
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨a,ha,h⟩
  exact ⟨a⁻¹,inv_ne_zero ha,by rw [map_inv₀,map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩

omit [Algebra ℚ F] [CharZero F] [CharZero H] in
theorem integral_base (hv : IsNonarchimedean v)
    (hQ : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1)
    (hi : ∀ i, v (algebraMap F H (t i)) ≤ 1) :
    ∀ a ∈ Algebra.adjoin ℤ (Set.range t), v (algebraMap F H a) ≤ 1 := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hi i
  | algebraMap a =>
    by_cases h : a = 0
    · simp [h]
    have e := hQ (a:ℚ) (by exact_mod_cast h)
    rw [map_intCast] at e
    simpa using e.le
  | add _ _ _ _ h k => rw [map_add]; exact (hv _ _).trans (max_le h k)
  | mul _ _ _ _ h k =>
    rw [map_mul,map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) h).trans k

omit [CharZero F] [CharZero H] in
theorem small_polynomial (hv : IsNonarchimedean v)
    (hQ : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1)
    (ht : IsTranscendenceBasis ℚ t) (hi : ∀ i, v (algebraMap F H (t i)) ≤ 1)
    (h : ¬ trivialOn v F) :
    ∃ d ∈ Algebra.adjoin ℤ (Set.range t), d ≠ 0 ∧ v (algebraMap F H d) < 1 := by
  let : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hz : IsTranscendenceBasis ℤ t := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℤ ℚ).mpr ht
  let R := Algebra.adjoin ℤ (Set.range t)
  let : Algebra.IsAlgebraic R F := hz.isAlgebraic
  obtain ⟨a,ha,hv'⟩ := small_scalar h
  have halg := Algebra.IsAlgebraic.isAlgebraic (R := R) a
  obtain ⟨b,hb,d,hd,he⟩ := halg.exists_ne_zero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero ha)
  have hbi : v (algebraMap F H b) ≤ 1 := by
    clear he
    induction hb using Algebra.adjoin_induction with
    | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact hv'.le
    | algebraMap x => exact integral_base hv hQ hi x.val x.property
    | add _ _ _ _ h k => rw [map_add]; exact (hv _ _).trans (max_le h k)
    | mul _ _ _ _ h k =>
      rw [map_mul,map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) h).trans k
  refine ⟨d,d.2,fun h => hd (Subtype.ext h),?_⟩
  change v (algebraMap F H (algebraMap R F d)) < 1
  rw [← he,map_mul,map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _) hbi).trans_lt hv'

omit [CharZero F] [CharZero H] in
theorem multiplier (hv : IsNonarchimedean v)
    (hQ : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1)
    (ht : IsTranscendenceBasis ℚ t) (r s : H) (htr : trivialOn v F → v r ≤ 1 ∧ v s ≤ 1) :
    ∃ A ∈ Algebra.adjoin ℤ (Set.range t), A ≠ 0 ∧
      ∀ B ∈ Algebra.adjoin ℤ (Set.range t),
      (∀ i, v (algebraMap F H (t i)) ≤ 1) →
        v (algebraMap F H (A*B) * r) ≤ 1 ∧ v (algebraMap F H (A*B) * s) ≤ 1 := by
  let D := Algebra.adjoin ℤ (Set.range t)
  by_cases hi : ∀ i, v (algebraMap F H (t i)) ≤ 1
  case neg => exact ⟨1,D.one_mem,one_ne_zero,fun _ _ h => (hi h).elim⟩
  have hu : ∃ A ∈ D, A ≠ 0 ∧ v (algebraMap F H A * r) ≤ 1 ∧ v (algebraMap F H A * s) ≤ 1 := by
    by_cases h : trivialOn v F
    · exact ⟨1,D.one_mem,one_ne_zero,by simpa using htr h⟩
    obtain ⟨d,hd,h0,hv'⟩ := small_polynomial hv hQ ht hi h
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg _) hv'
    have hp (x : H) : ∀ᶠ n : ℕ in atTop, v (algebraMap F H (d^n) * x) ≤ 1 := by
      have hh := hlim.mul_const (v x)
      rw [zero_mul] at hh
      simpa only [map_mul,map_pow] using (hh.eventually (ge_mem_nhds one_pos))
    obtain ⟨n,hr,hs⟩ := ((hp r).and (hp s)).exists
    exact ⟨d^n,D.pow_mem hd _,pow_ne_zero n h0,hr,hs⟩
  obtain ⟨A,hA,h0,hr,hs⟩ := hu
  refine ⟨A,hA,h0,fun B hB _ => ?_⟩
  have h := integral_base hv hQ hi B hB
  have hh (x : H) (hx : v (algebraMap F H A * x) ≤ 1) :
      v (algebraMap F H (A*B) * x) ≤ 1 := by
    rw [mul_comm A B,map_mul (algebraMap F H),mul_assoc,map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) h).trans hx
  exact ⟨hh r hr,hh s hs⟩

end
end CE

end
