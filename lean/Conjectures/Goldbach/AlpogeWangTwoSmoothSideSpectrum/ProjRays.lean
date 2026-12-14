import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjDelta

/- ProjRays -/
section SourceProjRays

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

def oriented (v : ZPoint) : Prop := 0 < v.2 ∨ (v.2 = 0 ∧ 0 < v.1)

def timesZ (m : ℤ) (u : ZPoint) : ZPoint := (m*u.1,m*u.2)

def rays (T : ℝ) (M L : ℕ) : Finset ZPoint :=
  ((Icc (-(⌊T/L⌋₊:ℤ)) (⌊T/L⌋₊:ℤ)) ×ˢ
    (Icc (-(⌊T/M⌋₊:ℤ)) (⌊T/M⌋₊:ℤ))).filter (fun v => prim v ∧ oriented v)

def rayLength (M L : ℕ) (u : ZPoint) : ℝ :=
  max ((L:ℝ) * |(u.1:ℝ)|) ((M:ℝ) * |(u.2:ℝ)|)

def centerBox (P : ℕ) (v : ZPoint) : Prop :=
  4*v.1.natAbs ≤ P ∧ 4*v.2.natAbs ≤ P

def lineRange (P : ℕ) (u : ZPoint) : Finset ℕ :=
  (Icc 1 P).filter fun m : ℕ => centerBox P (timesZ m u)

end

end WangSieve

end SourceProjRays

/- ProjOriginDef -/
section SourceProjOriginDef

namespace WangSieve

open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius ComplexConjugate

noncomputable section

def ampSize (β T A : ℝ) : ℝ := A + T^2 * (max 1 (T^4/A))^(β-1)

def origError (T : ℝ) (M L : ℕ) (I : Finset ℕ) (F : Family) (R : ℕ → ZPoint → ℝ) : ℝ :=
  ∑ t ∈ I, ∑ s ∈ I, ∑ u ∈ rays (4*T^2) M L,
    (∑ e ∈ (Nat.lcm t s).divisors, (μ e:ℝ) * R e u) *
      (F t (red t u) * conj (F s (red s u))).re

def OriginEstimate (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (T : ℝ) (M L : ℕ), 1 ≤ T → 2 ≤ M → 2 ≤ L → 4*T^2 ≤ (M:ℝ)*L →
    ∀ I : Finset ℕ, (∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) →
    ∀ F : Family, NewOn I F → ∀ R : ℕ → ZPoint → ℝ,
    (∀ e : ℕ, 1 ≤ e → ∀ u ∈ rays (4*T^2) M L,
      |R e u| ≤ 100000 * min 1 ((M:ℝ)*L / ((e:ℝ)*rayLength M L u))) →
    |origError T M L I F R| ≤
      C * (T*(M:ℝ)*L)^ε * ampSize β T ((M:ℝ)*L) * ∑ t ∈ I, rowEnergy t (F t)

end

end WangSieve

end SourceProjOriginDef

/- ProjRamDef -/
section SourceProjRamDef

namespace WangSieve

open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

def meanArc {q : ℕ} [NeZero q] (F : RPoint q → ℂ) (u : ZPoint) (d : ℕ) : ℂ :=
  pavg (fun x => F x * (congrKernel d ((crossP (red q u) x).val : ℤ) : ℂ))

def ramCoef (q d b : ℕ) : ℝ :=
  (μ (q/(d*b)):ℝ) * d * b * psi q / psi d

def ramSel (m d b : ℕ) : ℝ :=
  if b ∣ m ∧ Nat.Coprime (m/b) d then 1 else 0

def ramMean (d b : ℕ) : ℝ := (d.totient:ℝ) / ((d:ℝ)*b)

def RamanujanExpansion : Prop :=
  ∀ (q : ℕ) [NeZero q] (F : RPoint q → ℂ), Layer F → ∀ u : ZPoint, prim u →
    ∀ m : ℕ, fft F (scaleP (m:ZMod q) (red q u)) =
      ∑ d ∈ q.divisors, ∑ b ∈ (q/d).divisors,
        ((ramCoef q d b * ramSel m d b:ℝ):ℂ) * meanArc F u d

def RamanujanAverage : Prop :=
  ∀ (q : ℕ) [NeZero q] (F : RPoint q → ℂ), Layer F → ∀ u : ZPoint, prim u →
    (∑ d ∈ q.divisors, ∑ b ∈ (q/d).divisors,
      ((ramCoef q d b * ramMean d b:ℝ):ℂ) * meanArc F u d) =
      (q.totient:ℂ) * F (red q u)

end

end WangSieve

end SourceProjRamDef

/- ProjSliceDef -/
section SourceProjSliceDef

namespace WangSieve

open Finset RPoint
open scoped Classical ComplexConjugate

noncomputable section

def RPoint.join (h m : ℕ) (x : RPoint h) (y : RPoint m) : RPoint (h*m) :=
  if hc : h.Coprime m then
    ((ZMod.chineseRemainder hc).symm (x.1,y.1), (ZMod.chineseRemainder hc).symm (x.2,y.2))
  else 0

def RPoint.slice {h m : ℕ} (F : RPoint (h*m) → ℂ) (x : RPoint h) : RPoint m → ℂ :=
  fun y => F (RPoint.join h m x y)

def pairProd {t s q : ℕ} (ht : t ∣ q) (hs : s ∣ q) (F : RPoint t → ℂ) (G : RPoint s → ℂ) :
    RPoint q → ℂ := fun v => F (shrink ht v) * conj (G (shrink hs v))

def PairLayer : Prop :=
  ∀ {t s q : ℕ} [NeZero q] (ht : t ∣ q) (hs : s ∣ q), q ∣ t*s →
    ∀ (F : RPoint t → ℂ) (G : RPoint s → ℂ),
    Layer F → Layer G → Layer (pairProd ht hs F G)

def PairZero : Prop :=
  ∀ {t s q d : ℕ} [NeZero t] [NeZero s] [NeZero q]
    (ht : t ∣ q) (hs : s ∣ q), d ∣ q →
    (¬ t ∣ Nat.lcm s d ∨ ¬ s ∣ Nat.lcm t d) →
    ∀ (F : RPoint t → ℂ) (G : RPoint s → ℂ),
    Top F → Top G → ∀ u : ZPoint, meanArc (pairProd ht hs F G) u d = 0

def SliceNew : Prop :=
  ∀ {h m : ℕ} [NeZero h] [NeZero m], h.Coprime m →
    ∀ F : RPoint (h*m) → ℂ, Top F → ∀ x : RPoint h, Top (RPoint.slice F x)

def SliceEnergy : Prop :=
  ∀ {h m : ℕ} [NeZero h] [NeZero m], h.Coprime m →
    ∀ F : RPoint (h*m) → ℂ, Top F →
      pavg (fun x : RPoint h => (energy (RPoint.slice F x):ℂ)) = (energy F:ℂ)

def PairSlice : Prop :=
  ∀ {h m n k j : ℕ} [NeZero h] [NeZero m] [NeZero n] [NeZero k]
    (_hk : h.Coprime k) (hm : m ∣ k) (hn : n ∣ k) (hj : j ∣ h),
    ∀ (F : RPoint (h*m) → ℂ) (G : RPoint (h*n) → ℂ), Top F → Top G →
    ∀ u : ZPoint, prim u →
      meanArc (pairProd (Nat.mul_dvd_mul_left h hm) (Nat.mul_dvd_mul_left h hn) F G) u (j*k) =
        pavg (fun x : RPoint h =>
          arc (red j u) (shrink hj x) *
          (RPoint.slice F x (red m u) * conj (RPoint.slice G x (red n u))))

end

end WangSieve

end SourceProjSliceDef

/- ProjRayBasic -/
section SourceProjRayBasic

namespace WangSieve

open Finset RPoint
open scoped Classical
noncomputable section

variable {T : ℝ} {M L P q m n : ℕ} {u v : ZPoint}

lemma oriented.ne_zero (h : oriented u) : u ≠ 0 := by
  rintro rfl
  simp [oriented] at h

lemma oriented.not_neg (h : oriented u) : ¬ oriented (-u) := by
  simp only [oriented,Prod.fst_neg,Prod.snd_neg] at *
  omega

lemma oriented.or_neg (h : u ≠ 0) : oriented u ∨ oriented (-u) := by
  have hu : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    by_contra! hg
    exact h (Prod.ext hg.1 hg.2)
  simp only [oriented,Prod.fst_neg,Prod.snd_neg]
  omega

lemma oriented_times_iff {k : ℤ} (hk : 0 < k) : oriented (timesZ k u) ↔ oriented u := by
  simp only [oriented,timesZ,mul_pos_iff_of_pos_left hk,mul_eq_zero,hk.ne',false_or]

lemma timesZ_red (q m : ℕ) (u : ZPoint) :
    red q (timesZ m u) = scaleP (m:ZMod q) (red q u) := by
  simp [red,timesZ,scaleP]

lemma red_neg (q : ℕ) (u : ZPoint) : red q (-u) = -red q u := by
  simp [red]

lemma prim.gcd_times {k : ℤ} (hu : prim u) :
    (timesZ k u).1.gcd (timesZ k u).2 = k.natAbs := by
  simp only [timesZ,Int.gcd_mul_left,Int.isCoprime_iff_gcd_eq_one.mp hu,mul_one]

lemma prim.gcd_times_nat (hu : prim u) (m : ℕ) :
    (timesZ m u).1.gcd (timesZ m u).2 = m := by
  rw [hu.gcd_times,Int.natAbs_natCast]

lemma prim.times_inj (hu : prim u) (hv : prim v) (hm : 0 < m)
    (h : timesZ m u = timesZ n v) : u = v ∧ m = n := by
  have e : m = n := (hu.gcd_times_nat m).symm.trans (h ▸ hv.gcd_times_nat n)
  subst n
  have h0 : (m:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  exact ⟨Prod.ext (mul_left_cancel₀ h0 (congrArg Prod.fst h))
    (mul_left_cancel₀ h0 (congrArg Prod.snd h)),rfl⟩

lemma prim.eq_of_oriented_det (hu : prim u) (hv : prim v) (hou : oriented u)
    (hov : oriented v) (hd : det u v = 0) : u = v := by
  obtain ⟨r,s,h⟩ := hu
  let k := r*v.1 + s*v.2
  have he : timesZ k u = v := by
    unfold det at hd
    apply Prod.ext
    · change (r*v.1+s*v.2)*u.1 = v.1
      linear_combination v.1 * h + s * hd
    · change (r*v.1+s*v.2)*u.2 = v.2
      linear_combination v.2 * h - r * hd
  have hk : k.natAbs = 1 := by
    rw [← prim.gcd_times (k:=k) (u:=u) ⟨r,s,h⟩,he]
    exact Int.isCoprime_iff_gcd_eq_one.mp hv
  rcases (show k = 1 ∨ k = -1 by omega) with hk|hk
  · simpa [hk,timesZ] using he
  · have ee : -u = v := by change (-u.1,-u.2) = v; simpa [hk,timesZ] using he
    exact (hou.not_neg (ee.symm ▸ hov)).elim

lemma oriented.primitive_decomp (hu : oriented u) :
    ∃ v : ZPoint, ∃ m : ℕ, prim v ∧ oriented v ∧ 0 < m ∧ u = timesZ m v := by
  let m := u.1.gcd u.2
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => hu.ne_zero
    (Prod.ext (Int.gcd_eq_zero_iff.mp h).1 (Int.gcd_eq_zero_iff.mp h).2))
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left u.1 u.2
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right u.1 u.2
  have he : u = timesZ m (a,b) := Prod.ext ha hb
  refine ⟨(a,b),m,?_,(oriented_times_iff (by positivity : (0:ℤ) < m)).mp (he ▸ hu),hm,he⟩
  change IsCoprime a b
  rw [Int.isCoprime_iff_gcd_eq_one]
  have e : m = m * a.gcd b := calc
    m = ((m:ℤ)*a).gcd ((m:ℤ)*b) := congrArg₂ Int.gcd ha hb
    _ = _ := by rw [Int.gcd_mul_left,Int.natAbs_natCast]
  exact Nat.eq_of_mul_eq_mul_left hm (e.symm.trans (Nat.mul_one _).symm)

lemma mem_rays_iff (hT : 0 ≤ T) (hm : 0 < M) (hl : 0 < L) :
    u ∈ rays T M L ↔ prim u ∧ oriented u ∧ rayLength M L u ≤ T := by
  have h (n : ℤ) (D : ℕ) (hd : 0 < D) :
      n ∈ Icc (-(⌊T/D⌋₊:ℤ)) (⌊T/D⌋₊:ℤ) ↔ (D:ℝ)*|(n:ℝ)| ≤ T := by
    rw [show n ∈ Icc (-(⌊T/D⌋₊:ℤ)) (⌊T/D⌋₊:ℤ) ↔ n.natAbs ≤ ⌊T/D⌋₊
      by rw [mem_Icc]; omega,Nat.le_floor_iff (by positivity),le_div_iff₀ (by positivity),
      Nat.cast_natAbs,Int.cast_abs,mul_comm]
  rw [rays,mem_filter,mem_product,h _ _ hl,h _ _ hm,rayLength,max_le_iff]
  tauto

lemma shape_rays (hT : 0 ≤ T) (hm : 0 < M) (hl : 0 < L) :
    Shape (2*T^2/((M:ℝ)*L)) (rays T M L) := by
  have hr (u) (hu : u ∈ rays T M L) := (mem_rays_iff hT hm hl).mp hu
  refine ⟨fun u hu => (hr u hu).1,fun u hu v hv =>
    (hr u hu).1.eq_of_oriented_det (hr v hv).1 (hr u hu).2.1 (hr v hv).2.1,?_⟩
  intro u hu v hv
  have h (x y) (hx : x ∈ rays T M L) (hy : y ∈ rays T M L) :
      |(x.1:ℝ)*y.2| * ((M:ℝ)*L) ≤ T^2 := by
    have h₁ := (max_le_iff.mp (hr x hx).2.2).1
    have h₂ := (max_le_iff.mp (hr y hy).2.2).2
    rw [abs_mul,sq,show |(x.1:ℝ)| *|(y.2:ℝ)| *((M:ℝ)*L) =
      (L:ℝ)*|(x.1:ℝ)| *((M:ℝ)*|(y.2:ℝ)|) by ring]
    exact mul_le_mul h₁ h₂ (by positivity) hT
  rw [le_div_iff₀ (by positivity),det,Int.cast_sub,Int.cast_mul,Int.cast_mul,
    mul_comm (u.2:ℝ)]
  apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans
  rw [add_mul,two_mul]
  exact add_le_add (h u v hu hv) (h v u hv hu)

end
end WangSieve

end SourceProjRayBasic

/- ProjRayPoints -/
section SourceProjRayPoints

namespace WangSieve

open Finset RPoint
open scoped Classical
noncomputable section

variable {T : ℝ} {M L P q m n : ℕ} {u v : ZPoint}

def rayPoints (T : ℝ) (M L : ℕ) (B : ZPoint → Finset ℕ) : Finset ZPoint :=
  ((rays T M L).sigma B).image (fun p => timesZ p.2 p.1)

lemma mem_rayPoints {B : ZPoint → Finset ℕ} :
    v ∈ rayPoints T M L B ↔ ∃ u ∈ rays T M L, ∃ m ∈ B u, timesZ m u = v := by
  constructor
  · intro h
    obtain ⟨⟨u,m⟩,ht,rfl⟩ := mem_image.mp h
    obtain ⟨hu,hm⟩ := mem_sigma.mp ht
    exact ⟨u,hu,m,hm,rfl⟩
  · rintro ⟨u,hu,m,hm,rfl⟩
    exact mem_image.mpr ⟨⟨u,m⟩,mem_sigma.mpr ⟨hu,hm⟩,rfl⟩

lemma ray_facts (h : u ∈ rays T M L) : prim u ∧ oriented u := (mem_filter.mp h).2

lemma oriented_of_mem_rayPoints {B : ZPoint → Finset ℕ} (hb : ∀ u, ∀ m ∈ B u, 0 < m)
    (hv : v ∈ rayPoints T M L B) : oriented v := by
  obtain ⟨u,hu,m,hm,rfl⟩ := mem_rayPoints.mp hv
  exact (oriented_times_iff (Int.natCast_pos.mpr (hb u m hm))).mpr (ray_facts hu).2

lemma ray_of_prim_mem_rayPoints {B : ZPoint → Finset ℕ} (hv : v ∈ rayPoints T M L B)
    (hp : prim v) : v ∈ rays T M L := by
  obtain ⟨u,hu,m,hm,rfl⟩ := mem_rayPoints.mp hv
  have he := ((ray_facts hu).1.gcd_times_nat m).symm.trans
    (Int.isCoprime_iff_gcd_eq_one.mp hp)
  simpa [he,timesZ] using hu

lemma sum_rayPoints {R : Type} [AddCommMonoid R] (f : ZPoint → R)
    {B : ZPoint → Finset ℕ} (hb : ∀ u, ∀ m ∈ B u, 0 < m) :
    (∑ v ∈ rayPoints T M L B, f v) =
      ∑ u ∈ rays T M L, ∑ m ∈ B u, f (timesZ m u) := by
  unfold rayPoints
  rw [sum_image,sum_sigma]
  rintro ⟨u,m⟩ h ⟨v,n⟩ k he
  obtain ⟨hu,hm⟩ := mem_sigma.mp h
  obtain ⟨hv,_⟩ := mem_sigma.mp k
  obtain ⟨rfl,rfl⟩ := (ray_facts hu).1.times_inj (ray_facts hv).1 (hb u m hm) he
  rfl

def folded (A : Finset ZPoint) : Finset ZPoint := A ∪ A.image Neg.neg

lemma mem_folded {A : Finset ZPoint} : v ∈ folded A ↔ v ∈ A ∨ -v ∈ A := by
  rw [folded,mem_union,mem_image]
  constructor
  · rintro (h|⟨u,h,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨-v,h,neg_neg _⟩

lemma sum_folded {R : Type} [Ring R] (f : ZPoint → R) (he : ∀ v, f (-v) = f v)
    {A : Finset ZPoint} (ha : ∀ v ∈ A, oriented v) :
    (∑ v ∈ folded A, f v) = 2 * ∑ v ∈ A, f v := by
  have hd : Disjoint A (A.image Neg.neg) := by
    refine disjoint_left.mpr ?_
    intro v hv ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact (ha u hu).not_neg (ha _ hv)
  rw [folded,sum_union hd,sum_image neg_injective.injOn,two_mul]
  simp only [he]

end
end WangSieve

end SourceProjRayPoints
