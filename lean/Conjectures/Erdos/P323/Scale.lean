import Mathlib
import Conjectures.Erdos.P323.Flags
/-
Erdős 323. Peilin Liu and OpenAI Dot, adapted for Goldbach and v4.36.0.
https://github.com/peilinliu66-dev/number-theory-notes/tree/4806cba98f15e64781335a06422da12e14761411/Erdos323
Arithmetic Jacobian results by OpenAI Math, with community ports on Goldbach.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
Count and statement copyright 2025–2026 The Formal Conjectures Authors.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes include grouping files, expanding local abbreviations, making instances
explicit, updating proofs, and identifying the two counting functions.
-/
-- ShortFlagReach
section
noncomputable section
open Finset Module
open scoped Classical
namespace JSP269.ShortFlag
variable {m r j : ℕ} {B x y : Fin m → ℕ} {D T U : ℝ} {i : Fin m}

variable {C l : ℕ} {S : Finset (Fin m → ℕ)}
  {p : Fin l → (Fin m → ℕ) → ℕ}

def reaches (r j C : ℕ) (i : Fin m) (B : Fin m → ℕ) (D T U : ℝ)
    (S : Finset (Fin m → ℕ)) (p : Fin l → (Fin m → ℕ) → ℕ)
    (t : ℕ) (x : Fin m → ℕ) : Prop :=
  ∃ (w : Fin m → ℤ) (z a b : ℕ),
    0 < z * (w i).natAbs ∧ ((z * (w i).natAbs : ℕ) : ℝ) < U^(C+1) ∧
    a ∣ z ∧ x i * a = z * b ∧ U ^ t ≤ (b : ℝ) ∧
    b.Coprime (z * (w i).natAbs) ∧
    (∀ u : Fin l, t ≤ u.val → ∀ y ∈ S, b.Coprime (p u y)) ∧
    rat (change i (a^r) (b^r) w) ∈ flag r B D T x j

theorem start (hD : 1 ≤ D) (hT : 1 ≤ T) (hx : 0 < x i ∧ x i ≤ B i)
    (havoid : (B i:ℝ)*((B i:ℝ)*D) < U^(C+1))
    {w : Fin m → ℤ} (ha : w i ≠ 0) (he : (∑ u, (x u : ℤ)^r * w u) = 0)
    (hw : ∀ u, |(w u : ℝ)| ≤ (B u : ℝ) * D) :
    reaches r j C i B D T U S p 0 x := by
  refine ⟨w,x i,1,1,Nat.mul_pos hx.1 (Int.natAbs_pos.mpr ha),?_,one_dvd _,rfl,
    by simp, by simp, by simp, ?_⟩
  · rw [Nat.cast_mul]
    have hw' : ((w i).natAbs : ℝ) ≤ (B i : ℝ)*D := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact hw i
    exact lt_of_le_of_lt (mul_le_mul (Nat.cast_le.mpr hx.2) hw' (by positivity) (by positivity)) havoid
  · refine flag_mono hD hT r B x (Nat.zero_le j) ?_
    exact Submodule.subset_span ⟨w,by ext; simp [change,rat], he, by simpa using hw⟩

theorem step (hp : ∀ t x, x ∈ S → (p t x).Prime ∧ p t x ∣ x i ∧
      U ≤ (p t x : ℝ) ∧ (p t x : ℝ) ≤ T)
    (hsep : ∀ t t', t ≠ t' → ∀ x ∈ S, ∀ y ∈ S, p t x ≠ p t' y)
    (hU : 1 < U) (t : Fin l) (hx : x ∈ S)
    (hx' : reaches r j C i B D T U S p t x) :
    ∃ Z : ℕ, 0 < Z ∧ (Z : ℝ) < U^(C+1) ∧
      ∀ y ∈ S, stable r B D T y j → bone i (p t) x = bone i (p t) y →
      ¬ p t y ∣ Z → reaches r j C i B D T U S p (t.val+1) y := by
  obtain ⟨w,z,a,b,hz,hC,hd,he,hb,hc,hf,hv⟩ := hx'
  refine ⟨z * (w i).natAbs,hz,hC,?_⟩
  intro y hy hs heq hn
  obtain ⟨_,hdx,_,htx⟩ := hp t x hx
  obtain ⟨hpy,hdy,huy,hty⟩ := hp t y hy
  obtain ⟨hxy,ho⟩ := bone_eq hdx hdy heq
  have hca : b.Coprime a := hc.of_dvd_right (hd.trans (dvd_mul_right _ _))
  have hcx : b.Coprime (p t x) := hf t le_rfl x hx
  have hc' : b.Coprime (p t x * a) := hcx.mul_right hca
  refine ⟨w,z,p t x*a,p t y*b,hz,hC,?_,?_,?_,
    (hpy.coprime_iff_not_dvd.mpr hn).mul_left hc,?_,
    move_change r htx hty hxy ho hs hv⟩
  · apply hc'.symm.dvd_of_dvd_mul_right
    rw [← he]
    exact mul_dvd_mul hdx (dvd_refl _)
  · calc
      _ = y i * p t x * a := by ring
      _ = x i * p t y * a := by rw [hxy]
      _ = p t y * (x i * a) := by ring
      _ = _ := by rw [he]; ring
  · rw [pow_succ', Nat.cast_mul]
    exact mul_le_mul huy hb (pow_nonneg (le_trans zero_le_one hU.le) _) (by positivity)
  · intro u hu v hvs
    apply Nat.Coprime.mul_left _ (hf u (by omega) v hvs)
    exact (Nat.coprime_primes hpy (hp u v hvs).1).mpr
      (hsep t u (by omega) y hy v hvs)

theorem finish (hB : ∀ u, 1 ≤ B u) (hD : 1 ≤ D) (hT : 1 ≤ T) (hU : 1 < U)
    (hx : 0 < x i) (hj : j ≤ m)
    (hdet : (m.factorial : ℝ) * (∏ u, ((B u:ℝ) * (D * (T^r)^m))) <
            (U^l)^r * ((B i:ℝ)*(D*(T^r)^m))) :
    ¬ reaches r j C i B D T U S p l x := by
  rintro ⟨w,z,a,b,_,_,hd,_,hb,hc,_,hv⟩
  have hca : b.Coprime a := hc.of_dvd_right (hd.trans (dvd_mul_right _ _))
  have hcw : b.Coprime (w i).natAbs := hc.of_dvd_right (dvd_mul_left _ _)
  apply hdet.not_ge
  apply le_trans _ (final_bound hB hD hT hx hca hcw hj hv)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb r) (by positivity)

end JSP269.ShortFlag
end
end

-- ShortFlag
section
noncomputable section
open Finset Module
open scoped Classical
namespace JSP269.ShortFlag
variable {m r j : ℕ} {B x y : Fin m → ℕ} {D T U : ℝ} {i : Fin m}

variable {L C : ℕ} {S : Finset (Fin m → ℕ)}

def layer (r j C : ℕ) (i : Fin m) (B : Fin m → ℕ) (D T U : ℝ)
    (S : Finset (Fin m → ℕ)) (p : Fin (L+1) → (Fin m → ℕ) → ℕ)
    (t : ℕ) :=
  S.filter (fun x => stable r B D T x j ∧ reaches r j C i B D T U S p t x)

theorem fixed_axis {p : Fin (L+1) → (Fin m → ℕ) → ℕ}
    (hB : ∀ u, 1 ≤ B u) (hD : 1 ≤ D) (hT : 1 ≤ T) (hU : 1 < U)
    (hS : ∀ x ∈ S, ∀ u, 0 < x u ∧ x u ≤ B u) (hj : j ≤ m)
    (hp : ∀ t x, x ∈ S → (p t x).Prime ∧ p t x ∣ x i ∧
      U ≤ (p t x : ℝ) ∧ (p t x : ℝ) ≤ T)
    (hsep : ∀ t t', t ≠ t' → ∀ x ∈ S, ∀ y ∈ S, p t x ≠ p t' y)
    (hdet : (m.factorial : ℝ) * (∏ u, ((B u:ℝ) * (D * (T^r)^m))) <
            (U^(L+1))^r * ((B i:ℝ)*(D*(T^r)^m))) :
    ((layer r j C i B D T U S p 0).card : ℝ) * U ≤
      ((L:ℝ)+1)*C*(∏ u, (B u:ℝ)) := by
  let A := layer r j C i B D T U S p
  have stepBound (t : Fin (L+1)) :
      (((A t.val) \ (A (t.val+1))).card : ℝ) * U ≤ (C:ℝ) * (∏ u, (B u:ℝ)) := by
    have sub : (A t.val) \ (A (t.val+1)) ⊆ S :=
      sdiff_subset.trans (filter_subset _ _)
    refine peel (p := p t) (i := i) hU (fun x hx => hS x (sub hx))
      (fun x hx => ⟨(hp t x (sub hx)).1,(hp t x (sub hx)).2.1,(hp t x (sub hx)).2.2.1⟩) ?_
    intro x hx
    have hx' := mem_filter.mp (mem_sdiff.mp hx).1
    obtain ⟨Z,hZ,hC,hs⟩ := step hp hsep hU t hx'.1 hx'.2.2
    refine ⟨Z,hZ,hC,?_⟩
    intro y hy he
    by_contra hn
    obtain ⟨hy,hn'⟩ := mem_sdiff.mp hy
    obtain ⟨hys,hst,_⟩ := mem_filter.mp hy
    exact hn' (mem_filter.mpr ⟨hys,hst,hs y hys hst he hn⟩)
  have sumBound : ∀ t ≤ L+1, ((A 0).card : ℝ) * U ≤
      ((A t).card : ℝ) * U + (t:ℝ)*C*(∏ u, (B u:ℝ)) := by
    intro t ht
    induction t with
    | zero => simp
    | succ n ih =>
      have hle := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card_sdiff_add_card (s := A n) (t := A (n+1))))
        (le_trans zero_le_one hU.le)
      rw [Nat.cast_add,add_mul] at hle
      have hcost := stepBound ⟨n,ht⟩
      dsimp only at hcost
      refine (ih (by omega)).trans ?_
      rw [Nat.cast_succ]
      linear_combination hle + hcost
  have last : A (L+1) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,_,hfin⟩ := mem_filter.mp hx
    exact finish hB hD hT hU (hS x hx i).1 hj hdet hfin
  have h := sumBound (L+1) le_rfl
  rw [last,card_empty,Nat.cast_zero,zero_mul,zero_add,Nat.cast_succ] at h
  exact h

theorem count (i₀ : Fin m) (p : Fin (L+1) → (Fin m → ℕ) → Fin m → ℕ)
    (hB : ∀ i, 1 ≤ B i) (hD : 1 ≤ D) (hT : 1 ≤ T) (hU : 1 < U)
    (hS : ∀ x ∈ S, ∀ i, 0 < x i ∧ x i ≤ B i)
    (hp : ∀ t x, x ∈ S → ∀ i, i ≠ i₀ → (p t x i).Prime ∧ p t x i ∣ x i ∧
      U ≤ (p t x i : ℝ) ∧ (p t x i : ℝ) ≤ T)
    (hsep : ∀ t t', t ≠ t' → ∀ x ∈ S, ∀ y ∈ S, ∀ i, i ≠ i₀ → p t x i ≠ p t' y i)
    (hdet : ∀ i, i ≠ i₀ → (m.factorial : ℝ) * (∏ u, ((B u:ℝ) * (D * (T^r)^m))) <
      (U^(L+1))^r * ((B i:ℝ)*(D*(T^r)^m)))
    (havoid : ∀ i, i ≠ i₀ → (B i:ℝ)*((B i:ℝ)*D) < U^(C+1)) :
    ((S.filter (Bad r B D)).card : ℝ) * U ≤ (m:ℝ)*(m+1)*(L+1)*C*(∏ i, (B i:ℝ)) := by
  let A : Fin m × Fin (m+1) → Finset (Fin m → ℕ) := fun a =>
    if a.1 = i₀ then ∅ else layer r a.2.val C a.1 B D T U S (fun t x => p t x a.1) 0
  have bound (a : Fin m × Fin (m+1)) :
      ((A a).card : ℝ) * U ≤ ((L:ℝ)+1)*C*(∏ i, (B i:ℝ)) := by
    by_cases ha : a.1 = i₀
    · simp only [A,ite_eq_left ha,card_empty,Nat.cast_zero,zero_mul]
      positivity
    · simp only [A,ite_eq_right ha]
      exact fixed_axis hB hD hT hU hS (Nat.le_of_lt_succ a.2.isLt)
        (fun t x hx => hp t x hx a.1 ha)
        (fun t t' hne x hx y hy => hsep t t' hne x hx y hy a.1 ha) (hdet a.1 ha)
  have cover : S.filter (Bad r B D) ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨hx,w,hw,he,hb⟩ := mem_filter.mp hx
    obtain ⟨i,hi,ha⟩ := long_active i₀ (hS x hx i₀).1 hw he
    obtain ⟨j,hj⟩ := some_stable hD hT r B x
    refine mem_biUnion.mpr ⟨(i,j),mem_univ _,?_⟩
    simp only [A,ite_eq_right hi]
    exact mem_filter.mpr ⟨hx,hj,start hD hT (hS x hx i) (havoid i hi) ha he hb⟩
  have hsum : (S.filter (Bad r B D)).card ≤ ∑ a, (A a).card :=
    (card_le_card cover).trans card_biUnion_le
  calc
    _ ≤ ((∑ a, (A a).card : ℕ) : ℝ) * U :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsum) (le_trans zero_le_one hU.le)
    _ ≤ ∑ _a : Fin m × Fin (m+1), ((L:ℝ)+1)*C*(∏ i, (B i:ℝ)) := by
      rw [Nat.cast_sum,sum_mul]
      exact sum_le_sum fun a _ => bound a
    _ = _ := by simp [Fintype.card_prod]; ring

end JSP269.ShortFlag
end
end

-- ShortFlagScale
section
noncomputable section
open Finset Filter
open scoped Classical
namespace JSP269.ShortFlag
variable {m r k : ℕ} {η : ℝ}

structure Scale (m r : ℕ) (η : ℝ) where
  L : ℕ
  a : ℕ
  b : ℕ
  q : ℕ
  s : ℕ
  ha : 1 ≤ a
  hq : s < q
  hb : a + (L+1) ≤ b
  hsum : (L+1) * b < q
  loss : (s:ℝ) ≤ (q:ℝ) * η
  gain : q*m + (1+b*r*m)*m + 1 ≤ a*(L+1)*r + q + s

theorem scales (hm : 2 ≤ m) (hk : m ≤ k)
    (hη : 0 ≤ η) (hcrit : m = k → 0 < η) : Nonempty (Scale m (k-1) η) := by
  let r := k - 1
  let R := m + (1+2*r*m)*m + 1
  let S := if m = k then R else 0
  obtain ⟨t,ht⟩ := exists_nat_gt ((R:ℝ)/η)
  let L := R + t
  let n := L + 1
  let a := n*(n+1)
  let b := a+n
  let q := (n+1)*a
  have hn : 1 ≤ n := by unfold n; omega
  have hR : R ≤ n := by unfold n L; omega
  have hna : n ≤ a := Nat.le_mul_of_pos_right n (Nat.succ_pos _)
  have ha : 1 ≤ a := hn.trans hna
  have hs : S ≤ n := by unfold S; split <;> omega
  have hloss : (S:ℝ) ≤ ((n:ℝ)+1)*η := by
    unfold S
    split
    · next he =>
        have hgt := (div_lt_iff₀ (hcrit he)).mp ht
        have ht' : (t:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show t ≤ n+1 by unfold n L; omega)
        exact hgt.le.trans (mul_le_mul_of_nonneg_right ht' hη)
    · simp only [Nat.cast_zero]
      positivity
  have hg : n*m+R ≤ n*r+n+S := by
    by_cases h : m = k
    · have hr : m = r+1 := by unfold r; omega
      rw [show S = R by simp [S,h], hr, mul_add,mul_one]
    · have hr : m ≤ r := by unfold r; omega
      have := Nat.mul_le_mul_left n hr
      omega
  refine ⟨⟨L,a,b,q,S*a,ha,?_,le_rfl,?_,?_,?_⟩⟩
  · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hs) ha
  · change n*b < q
    unfold q b a
    nlinarith
  · unfold q
    push_cast
    exact (mul_le_mul_of_nonneg_right hloss (Nat.cast_nonneg a)).trans_eq (by ring)
  · have h1 : 1 + b*r*m ≤ a*(1+2*r*m) := by
      have h2 : b ≤ a*2 := by unfold b; omega
      have h3 := Nat.mul_le_mul_right m (Nat.mul_le_mul_right r h2)
      rw [mul_add,mul_one]
      calc
        _ ≤ a + (a * 2) * r * m := Nat.add_le_add ha h3
        _ = _ := by ring
    have h2 : a*m + (1+b*r*m)*m + 1 ≤ a*R := by
      calc
        _ ≤ a*m + (a*(1+2*r*m))*m + a :=
          Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right m h1) _) ha
        _ = _ := by unfold R; ring
    change q*m + (1+b*r*m)*m + 1 ≤ a*n*r + q + S*a
    calc
      _ = a*(n*m) + (a*m + (1+b*r*m)*m + 1) := by unfold q; ring
      _ ≤ a*(n*m) + a*R := Nat.add_le_add_left h2 _
      _ = a*(n*m+R) := by ring
      _ ≤ a*(n*r+n+S) := Nat.mul_le_mul_left a hg
      _ ≤ a*n*r + q + S*a := by unfold q; nlinarith

namespace Scale

variable (c : Scale m r η)

def lo (t : Fin (c.L+1)) := c.a + t.val
def hi (t : Fin (c.L+1)) := c.lo t + 1

theorem lo_lb (t) : c.a ≤ c.lo t := Nat.le_add_right _ _
theorem hi_ub (t) : c.hi t ≤ c.b :=
  le_trans (show c.hi t ≤ c.a+(c.L+1) by unfold hi lo; omega) c.hb
theorem sep (u v : Fin (c.L+1)) (h : u < v) : c.hi u ≤ c.lo v := by
  unfold hi lo; omega

theorem windows : ∑ t, c.hi t < c.q := by
  have hh := sum_le_card_nsmul univ c.hi c.b (fun t _ => c.hi_ub t)
  rw [card_univ,Fintype.card_fin,smul_eq_mul] at hh
  exact lt_of_le_of_lt hh c.hsum

def side (i₀ : Fin m) (J : ℕ) (i : Fin m) : ℕ :=
  if i = i₀ then 16^((c.q-c.s)*J) else 16^(c.q*J)

theorem side_pos (i₀ i : Fin m) (J : ℕ) : 0 < c.side i₀ J i := by
  unfold side
  split <;> positivity

theorem side_le (i₀ i : Fin m) (J : ℕ) : c.side i₀ J i ≤ 16^(c.q*J) := by
  unfold side
  split
  · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  · exact le_rfl

theorem side_long (i₀ : Fin m) (J : ℕ) (i : Fin m) (hi : i ≠ i₀) :
    c.side i₀ J i = 16^(c.q*J) := by simp [side,hi]

def base (J : ℕ) : ℝ := (16:ℝ)^J

theorem cast_pow (d J : ℕ) : ((16^(d*J) : ℕ):ℝ) = base J ^ d := by
  unfold base
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_comm,pow_mul]

theorem base_gt {J : ℕ} (hJ : 0 < J) : 1 < base J :=
  one_lt_pow₀ (by norm_num) hJ.ne'

theorem volume (i₀ : Fin m) (J : ℕ) :
    (∏ i, (c.side i₀ J i:ℝ)) * base J ^ c.s = base J ^ (c.q*m) := by
  have h (i : Fin m) :
      (c.side i₀ J i:ℝ) * (if i = i₀ then base J ^ c.s else 1) = base J^c.q := by
    by_cases hi : i = i₀
    · rw [side,ite_eq_left hi,ite_eq_left hi,cast_pow,← pow_add,Nat.sub_add_cancel c.hq.le]
    · rw [side,ite_eq_right hi,ite_eq_right hi,cast_pow,mul_one]
  have he := prod_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => h i)
  rw [prod_mul_distrib,prod_ite_eq',ite_eq_left (mem_univ _),
    prod_const,card_univ,Fintype.card_fin,← pow_mul] at he
  exact he

theorem det_growth (i₀ : Fin m) {J : ℕ} (hJ : 0 < J) (hfac : (m.factorial : ℝ) < base J)
    (i : Fin m) (hi : i ≠ i₀) :
    (m.factorial : ℝ) *
      (∏ u, (c.side i₀ J u:ℝ) * (base J * (((16^(c.b*J):ℕ):ℝ)^r)^m)) <
    (((16^(c.a*J):ℕ):ℝ)^(c.L+1))^r *
      ((c.side i₀ J i:ℝ) * (base J * (((16^(c.b*J):ℕ):ℝ)^r)^m)) := by
  have hz := base_gt hJ
  let e := 1+c.b*r*m
  have hE : base J * (((16^(c.b*J):ℕ):ℝ)^r)^m = base J ^ e := by
    unfold e
    rw [cast_pow,← pow_mul,← pow_mul,pow_add,pow_one,mul_assoc c.b]
  rw [hE,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul,
    c.side_long i₀ J i hi,cast_pow c.q,cast_pow c.a,← pow_mul,← pow_mul]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ base J ^ c.s by positivity)
  calc
    _ = (m.factorial : ℝ) * (((∏ u, (c.side i₀ J u:ℝ)) * base J ^ c.s) * base J ^ (e*m)) := by ring
    _ = (m.factorial : ℝ) * base J ^ (c.q*m + e*m) := by rw [c.volume,pow_add]
    _ < base J ^ (c.q*m + e*m + 1) := by
      rw [pow_succ,mul_comm (m.factorial : ℝ)]
      exact mul_lt_mul_of_pos_left hfac (by positivity)
    _ ≤ base J ^ (c.a*(c.L+1)*r + c.q + c.s + e) :=
      pow_le_pow_right₀ hz.le (le_trans c.gain (Nat.le_add_right _ _))
    _ = _ := by simp only [pow_add]; ring

theorem avoid_growth (i₀ : Fin m) {J : ℕ} (hJ : 0 < J)
    (i : Fin m) (hi : i ≠ i₀) :
    (c.side i₀ J i:ℝ)*((c.side i₀ J i:ℝ)*base J) <
      ((16^(c.a*J):ℕ):ℝ)^(3*c.q+1) := by
  rw [c.side_long i₀ J i hi,cast_pow,cast_pow,← pow_succ,← pow_add,← pow_mul]
  have h1 := Nat.le_mul_of_pos_left (3*c.q+1) c.ha
  have hq := c.hq
  exact pow_lt_pow_right₀ (base_gt hJ) (by omega)

theorem retained_volume (i₀ : Fin m) {J P : ℕ} (hJ : 0 < J) (hη : 0 ≤ η)
    (hlo : 16^(c.q*J) ≤ P) (hhi : P < 16^c.q * 16^(c.q*J)) :
    (P : ℝ)^((m:ℝ)-η) ≤ ((16:ℝ)^c.q)^m * (∏ i, (c.side i₀ J i:ℝ)) := by
  have hz := base_gt hJ
  have h1 : base J ^ c.q ≤ (P:ℝ) := (cast_pow c.q J) ▸ Nat.cast_le.mpr hlo
  have h2 : (P:ℝ) < (16:ℝ)^c.q * base J ^ c.q := by
    rw [← cast_pow]
    exact_mod_cast hhi
  have hP : 0 < (P:ℝ) := lt_of_lt_of_le (by positivity) h1
  have hh : base J ^ c.s ≤ (P:ℝ) ^ η := by
    rw [← Real.rpow_natCast]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hz.le c.loss) ?_
    rw [Real.rpow_natCast_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h1 hη
  rw [Real.rpow_sub hP,Real.rpow_natCast]
  refine (div_le_iff₀ (by positivity)).mpr ?_
  calc
    _ ≤ ((16:ℝ)^c.q * base J^c.q)^m := pow_le_pow_left₀ hP.le h2.le _
    _ = ((16:ℝ)^c.q)^m * (∏ i, (c.side i₀ J i:ℝ)) * base J ^ c.s := by
      rw [mul_pow,← pow_mul,← pow_mul,mul_assoc,c.volume]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

theorem radius (c : Scale m r η) {J P : ℕ} (hJ : 0 < J)
    (hhi : P < 16^c.q * 16^(c.q*J)) :
    (P : ℝ)^(1/(2*(c.q:ℝ))) ≤ base J := by
  have hz := base_gt hJ
  have hq : 0 < (c.q:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt c.hq)
  have hlo : (16:ℝ) ≤ base J := by
    simpa [base] using pow_le_pow_right₀ (show (1:ℝ) ≤ 16 by norm_num) hJ
  have h2 : (P:ℝ) < (16:ℝ)^c.q * base J ^ c.q := by
    rw [← cast_pow]
    exact_mod_cast hhi
  have h3 : (P:ℝ) ≤ base J ^ (2*c.q) := by
    rw [two_mul,pow_add]
    exact h2.le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hlo _) (by positivity))
  refine le_trans (Real.rpow_le_rpow (by positivity) h3 (by positivity)) ?_
  rw [← Real.rpow_natCast_mul (by positivity), Nat.cast_mul,Nat.cast_ofNat,
      mul_one_div_cancel (by positivity),Real.rpow_one]
end Scale
end JSP269.ShortFlag
end
end

