import Mathlib

noncomputable section
namespace ArtinTwo
open Matrix
open scoped MatrixGroups

abbrev Vec (s : ℕ) := Fin 2 → ZMod s
abbrev Mat (s : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod s)
abbrev GLQ (s : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod s)
abbrev SLQ (s : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod s)
abbrev Space (s r : ℕ) := GLQ s × (Fin r → Vec s)

variable {s r : ℕ} [Fact (Nat.Prime s)]

theorem twoFacts (hs : 5 ≤ s) :
    (2 : ZMod s) ≠ 0 ∧ (2 : ZMod s)^2 ≠ 1 := by
  have v2 : (2 : ZMod s).val = 2 := by
    simpa using (ZMod.val_natCast_of_lt (show 2 < s by omega))
  have v4 : ((2 : ZMod s)^2).val = 4 := by
    have e : (2:ZMod s)^2 = ((4:ℕ):ZMod s) := by ring
    rw [e, ZMod.val_natCast_of_lt (by omega)]
  constructor
  · intro e
    rw [e, ZMod.val_zero] at v2
    omega
  · intro e
    have v1 : (1:ZMod s).val = 1 := by
      simpa using (ZMod.val_natCast_of_lt (show 1 < s by omega))
    rw [e, v1] at v4
    omega

theorem transPower {i j : Fin 2} (h : i ≠ j) (c : ZMod s) (m : ℕ) :
    (SpecialLinearGroup.transvection h c)^m =
      SpecialLinearGroup.transvection h ((m:ZMod s) * c) := by
  induction m with
  | zero => simp [SpecialLinearGroup.transvection_coeff_zero]
  | succ m ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul]
    apply Subtype.ext
    exact Matrix.transvection_mul_transvection_same i j h _ _

theorem generate : Subgroup.closure {a : SLQ s | orderOf a = s} = ⊤ := by
  let K := Subgroup.closure {a : SLQ s | orderOf a = s}
  apply top_unique
  intro a _
  apply Matrix.SL2.transvection_induction (fun x => x ∈ K) _ _ a
  · intro i j h c
    by_cases hc : c = 0
    · rw [hc, SpecialLinearGroup.transvection_coeff_zero]
      exact K.one_mem
    apply Subgroup.subset_closure
    change orderOf (SpecialLinearGroup.transvection h c) = s
    apply orderOf_eq_prime
    · rw [transPower, ZMod.natCast_self, zero_mul, SpecialLinearGroup.transvection_coeff_zero]
    · intro e
      have he := congrArg (fun a : SLQ s => (a : Mat s) i j) e
      simp [SpecialLinearGroup.transvection_coe, h, hc] at he
  · exact fun _ _ => K.mul_mem

theorem fixedNeg (hs : 5 ≤ s) (v : Vec s) (h : (-1 : Mat s).mulVec v = v) :
    v = 0 := by
  rw [Matrix.neg_mulVec, Matrix.one_mulVec] at h
  ext i
  have e : -v i = v i := congrFun h i
  have h0 : (2:ZMod s)*v i = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact e
  exact (mul_eq_zero.mp h0).resolve_left (twoFacts hs).1

theorem vertical {H : Type} [Group H] [Fintype H]
    (G : Subgroup (H × GLQ s)) (cop : Nat.Coprime (Fintype.card H) s)
    (onto : Function.Surjective ((MonoidHom.snd H (GLQ s)).comp G.subtype))
    (a : SLQ s) : (1, SpecialLinearGroup.toGL a) ∈ G := by
  let φ : SLQ s →* H × GLQ s := (MonoidHom.inr H (GLQ s)).comp SpecialLinearGroup.toGL
  have inc : {x : SLQ s | orderOf x = s} ⊆ (G.comap φ : Set (SLQ s)) := by
    intro x hx
    change orderOf x = s at hx
    obtain ⟨⟨⟨h,b⟩,hb⟩,he⟩ := onto (SpecialLinearGroup.toGL x)
    change b = SpecialLinearGroup.toGL x at he
    subst b
    let m := (Fintype.card H)^s.totient
    have h1 : h^m = 1 := by
      obtain ⟨k,hk⟩ : Fintype.card H ∣ m :=
        dvd_pow_self _ (Nat.totient_pos.mpr (Fact.out : Nat.Prime s).pos).ne'
      rw [hk, pow_mul, pow_card_eq_one, one_pow]
    have hx1 : x^m = x := by
      rw [← pow_mod_orderOf, hx]
      have e : m % s = 1 := (show m % s = 1 % s from Nat.ModEq.pow_totient cop).trans
        (show 1 % s = 1 from Nat.mod_eq_of_lt (Fact.out : Nat.Prime s).one_lt)
      rw [e, pow_one]
    have hi := G.pow_mem hb m
    rw [Prod.pow_mk, h1, ← map_pow, hx1] at hi
    exact hi
  have htop : (⊤ : Subgroup (SLQ s)) ≤ G.comap φ := by
    rw [← generate]
    exact (Subgroup.closure_le _).mpr inc
  exact htop (Subgroup.mem_top a)

theorem joint (hs : 5 ≤ s) {H : Type} [Group H] [Fintype H]
    (G : Subgroup (H × GLQ s)) (cop : Nat.Coprime (Fintype.card H) s)
    (fst : Function.Surjective ((MonoidHom.fst H (GLQ s)).comp G.subtype))
    (snd : Function.Surjective ((MonoidHom.snd H (GLQ s)).comp G.subtype)) :
    (∀ a : SLQ s, (1, SpecialLinearGroup.toGL a) ∈ ⁅G, G⁆ ∧
      (1, SpecialLinearGroup.toGL a) ∈ G) ∧
    (∀ h ∈ commutator H, (h, (-1 : GLQ s)) ∈ ⁅G, G⁆) := by
  let φ : SLQ s →* H × GLQ s := (MonoidHom.inr H (GLQ s)).comp SpecialLinearGroup.toGL
  have inc : φ.range ≤ G := by
    rintro _ ⟨a,rfl⟩
    exact vertical G cop snd a
  have inc' : φ.range ≤ ⁅G,G⁆ := by
    have perfect : commutator (SLQ s) = ⊤ :=
      Matrix.SL2.commutator_eq_top (twoFacts hs).1 (twoFacts hs).2
    have eq := map_commutator_eq φ
    rw [perfect, Subgroup.map_top] at eq
    exact eq.le.trans (Subgroup.commutator_mono inc inc)
  refine ⟨fun a => ⟨inc' ⟨a,rfl⟩, inc ⟨a,rfl⟩⟩, ?_⟩
  intro h hh
  rw [← map_commutator_of_surjective fst] at hh
  obtain ⟨y,hy,rfl⟩ := hh
  let f := (MonoidHom.snd H (GLQ s)).comp G.subtype
  have hd : GeneralLinearGroup.det (f y) = 1 :=
    Group.Abelianization.commutator_le_ker (GeneralLinearGroup.det.comp f) hy
  have hm : GeneralLinearGroup.det (-1:GLQ s) = 1 := by
    apply Units.ext
    rw [GeneralLinearGroup.val_det_apply]
    change (-1:Mat s).det = 1
    simp [Matrix.det_neg]
  have hc : (f y)⁻¹ * (-1 : GLQ s) ∈
      (SpecialLinearGroup.toGL : SLQ s →* GLQ s).range := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker, map_mul, map_inv, hd, hm]
    simp
  obtain ⟨a,ha⟩ := hc
  have ha' : (1,(f y)⁻¹ * (-1 : GLQ s)) ∈ ⁅G,G⁆ := by
    rw [← ha]
    exact inc' ⟨a,rfl⟩
  have hy' : y.val ∈ ⁅G,G⁆ := by
    have eq := map_commutator_eq G.subtype
    rw [Subgroup.range_subtype] at eq
    rw [← eq]
    exact ⟨y,hy,rfl⟩
  have p := (⁅G,G⁆ : Subgroup _).mul_mem hy' ha'
  change (y.val.1 * 1, y.val.2 * ((y.val.2)⁻¹ * (-1 : GLQ s))) ∈ ⁅G,G⁆ at p
  rw [mul_one, mul_inv_cancel_left] at p
  exact p

def bottomFix (g : GLQ s) : Prop :=
  g.val 1 0 = 0 ∧ g.val 1 1 = 1

def subN (x : Space s r) : Prop :=
  bottomFix x.1 ∧ ∀ i, x.2 i 1 = 0

def rowTest (x : Space s r) (f : Vec s) : Prop :=
  (∀ v : Vec s, dotProduct f ((x.1.val - 1).mulVec v) = 0) ∧
  (∀ i, dotProduct f (x.2 i) = 0)

def good (x : Space s r) : Finset (Vec s) := by
  classical
  exact Finset.univ.filter fun f => f ≠ 0 ∧ rowTest x f

def normal (s r : ℕ) [Fact (Nat.Prime s)] : Finset (Space s r) := by
  classical
  exact Finset.univ.filter subN

def special (s r : ℕ) [Fact (Nat.Prime s)] : Finset (Space s r) := by
  classical
  exact Finset.univ.filter fun x => ∃ f : Vec s, f ≠ 0 ∧ rowTest x f

def rowKey (x : Space s r) : Vec s := (x.1⁻¹).val 1

def affine (x y : Space s r) : Space s r :=
  (x.1 * y.1, fun i => x.2 i + x.1.val.mulVec (y.2 i))

def rev (x : Space s r) : Space s r :=
  (x.1⁻¹, fun i => -((x.1⁻¹).val.mulVec (x.2 i)))

def shift (x y : Space s r) := affine (affine (rev x) y) x

theorem matCancel (g : GLQ s) (v : Vec s) :
    (g⁻¹).val.mulVec (g.val.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, show (g⁻¹).val * g.val = 1 from g.inv_val, Matrix.one_mulVec]

theorem matCancel' (g : GLQ s) (v : Vec s) :
    g.val.mulVec ((g⁻¹).val.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, show g.val * (g⁻¹).val = 1 from g.val_inv, Matrix.one_mulVec]

theorem key_ne (x : Space s r) : rowKey x ≠ 0 := by
  intro h
  let e : Vec s := fun _ => 1
  have h1 := congrFun (matCancel x.1 e) (1 : Fin 2)
  change dotProduct (rowKey x) (x.1.val.mulVec e) = 1 at h1
  rw [h, zero_dotProduct] at h1
  exact zero_ne_one h1

theorem fixed_iff (g : GLQ s) :
    bottomFix g ↔ ∀ v : Vec s, g.val.mulVec v 1 = v 1 := by
  constructor
  · rintro ⟨h0,h1⟩ v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1]
  · intro h
    have a := h ![1,0]
    have b := h ![0,1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a b
    exact ⟨a,b⟩

theorem test_iff (y : Space s r) (f : Vec s) :
    rowTest y f ↔ (∀ v, dotProduct f (y.1.val.mulVec v) = dotProduct f v) ∧
      (∀ i, dotProduct f (y.2 i) = 0) := by
  simp only [rowTest, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_eq_zero]

theorem shiftAct (x y : Space s r) (v : Vec s) :
    (shift x y).1.val.mulVec v 1 =
      dotProduct (rowKey x) (y.1.val.mulVec (x.1.val.mulVec v)) := by
  change (((x.1⁻¹).val * y.1.val * x.1.val).mulVec v) 1 = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rfl

theorem shiftTest (x y : Space s r) :
    shift x y ∈ normal s r ↔ rowKey x ∈ good y := by
  classical
  have a : bottomFix (shift x y).1 ↔
      ∀ v, dotProduct (rowKey x) (y.1.val.mulVec v) = dotProduct (rowKey x) v := by
    rw [fixed_iff]
    constructor
    · intro h v
      have g := h ((x.1⁻¹).val.mulVec v)
      rw [shiftAct, matCancel'] at g
      exact g
    · intro h v
      rw [shiftAct, h]
      exact congrFun (matCancel x.1 v) 1
  have b (i : Fin r) : (shift x y).2 i 1 =
      -dotProduct (rowKey x) (x.2 i) + dotProduct (rowKey x) (y.2 i) +
        dotProduct (rowKey x) (y.1.val.mulVec (x.2 i)) := by
    change _ + (((x.1⁻¹).val * y.1.val).mulVec (x.2 i)) 1 = _
    rw [← Matrix.mulVec_mulVec]
    rfl
  simp only [normal, good, Finset.mem_filter, Finset.mem_univ, true_and, subN, a,
    test_iff]
  rw [and_iff_right (key_ne x)]
  apply and_congr_right
  intro h
  apply forall_congr'
  intro i
  rw [b, h, add_right_comm, neg_add_cancel, zero_add]

def axis (s : ℕ) [Fact (Nat.Prime s)] : Finset (GLQ s) := by
  classical
  exact Finset.univ.filter bottomFix

def flat (s r : ℕ) [Fact (Nat.Prime s)] : Finset (Fin r → Vec s) := by
  classical
  exact Finset.univ.filter fun z => ∀ i, z i 1 = 0

def nz (s : ℕ) [Fact (Nat.Prime s)] : Finset (ZMod s) :=
  Finset.univ.erase 0

theorem nz_size : (nz s).card = s-1 := by
  simp [nz, Finset.card_erase_of_mem, ZMod.card]

theorem axis_size : (axis s).card = (s-1)*s := by
  classical
  let target := (nz s) ×ˢ (Finset.univ : Finset (ZMod s))
  have card : target.card = (s-1)*s := by
    rw [Finset.card_product, nz_size, Finset.card_univ, ZMod.card]
  rw [← card]
  apply Finset.card_bij (fun g _ => (g.val 0 0, g.val 0 1))
  · intro g hg
    obtain ⟨h0,h1⟩ := (Finset.mem_filter.mp hg).2
    have nd : g.val.det ≠ 0 := by
      rw [← GeneralLinearGroup.val_det_apply]
      exact Units.ne_zero _
    rw [Matrix.det_fin_two, h0, h1, mul_one, mul_zero, sub_zero] at nd
    exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨nd,Finset.mem_univ _⟩,Finset.mem_univ _⟩
  · intro g hg b hb eq
    obtain ⟨g0,g1⟩ := (Finset.mem_filter.mp hg).2
    obtain ⟨b0,b1⟩ := (Finset.mem_filter.mp hb).2
    have e := Prod.mk.inj eq
    apply Units.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact e.1
    · exact e.2
    · exact g0.trans b0.symm
    · exact g1.trans b1.symm
  · rintro ⟨a,b⟩ h
    have ha : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp h).1).1
    let A : Mat s := !![a,b;0,1]
    have hd : A.det ≠ 0 := by simp [A, Matrix.det_fin_two, ha]
    exact ⟨GeneralLinearGroup.mkOfDetNeZero A hd,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩

theorem flat_size : (flat s r).card = s^r := by
  classical
  let target := (Finset.univ : Finset (Fin r → ZMod s))
  have card : target.card = s^r := by
    simp [target,ZMod.card]
  rw [← card]
  apply Finset.card_bij (fun z _ i => z i 0)
  · exact fun _ _ => Finset.mem_univ _
  · intro a ha b hb eq
    funext i j
    fin_cases j
    · exact congrFun eq i
    · exact ((Finset.mem_filter.mp ha).2 i).trans ((Finset.mem_filter.mp hb).2 i).symm
  · intro a _
    exact ⟨fun i => ![a i,0], Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩, rfl⟩

theorem normal_size : (normal s r).card = s^(r+1) * (s-1) := by
  classical
  have eq : normal s r = (axis s) ×ˢ (flat s r) := by
    ext x
    simp only [normal,axis,flat,subN,Finset.mem_filter,Finset.mem_product,
      Finset.mem_univ,true_and]
  rw [eq, Finset.card_product, axis_size, flat_size, pow_succ]
  ring

theorem realize {f : Vec s} (hf : f ≠ 0) : ∃ g : GLQ s, g.val 1 = f := by
  have aux (a b : ZMod s) (h : a * f 1 - b * f 0 ≠ 0) :
      ∃ g : GLQ s, g.val 1 = f := by
    let A : Mat s := !![a,b;f 0,f 1]
    have hd : A.det ≠ 0 := by simpa [A,Matrix.det_fin_two] using h
    refine ⟨GeneralLinearGroup.mkOfDetNeZero A hd, ?_⟩
    change A 1 = f
    funext i
    fin_cases i <;> rfl
  by_cases h : f 0 = 0
  · have h1 : f 1 ≠ 0 := by
      intro eq
      apply hf
      funext i
      fin_cases i
      · exact h
      · exact eq
    exact aux 1 0 (by simp [h1])
  · exact aux 0 1 (by simp [h])

omit [Fact (Nat.Prime s)] in
theorem rowMul {a b : GLQ s} (h : a.val 1 = b.val 1) (g : GLQ s) :
    (a*g).val 1 = (b*g).val 1 := by
  change Matrix.vecMul (a.val 1) g.val = Matrix.vecMul (b.val 1) g.val
  rw [h]

theorem bottom_iff (a : GLQ s) : bottomFix a ↔ a.val 1 = (1 : GLQ s).val 1 := by
  constructor
  · rintro ⟨h,j⟩
    change a.val 1 = (1:Mat s) 1
    funext i
    fin_cases i
    · exact h
    · exact j
  · intro h
    change a.val 1 = (1:Mat s) 1 at h
    unfold bottomFix
    rw [h]
    simp

theorem fiber_count (r : ℕ) (f : Vec s) (hf : f ≠ 0) :
    ((Finset.univ : Finset (Space s r)).filter (fun x => rowKey x = f)).card =
      (normal s r).card * s^r := by
  classical
  obtain ⟨g,hg⟩ := realize hf
  let Q := (axis s) ×ˢ (Finset.univ : Finset (Fin r → Vec s))
  have qcard : Q.card = (normal s r).card * s^r := by
    unfold Q
    rw [Finset.card_product,axis_size,Finset.card_univ,normal_size]
    simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [pow_right_comm, pow_two, pow_succ]
    ring
  rw [← qcard]
  refine Finset.card_bij' (fun x _ => (x.1⁻¹ * g⁻¹, x.2))
    (fun y _ => ((y.1 * g)⁻¹,y.2)) ?_ ?_ ?_ ?_
  · intro x hx
    have h : (x.1⁻¹).val 1 = g.val 1 := ((Finset.mem_filter.mp hx).2 : rowKey x = f).trans hg.symm
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (bottom_iff _).mpr ?_⟩,Finset.mem_univ _⟩
    simpa only [mul_inv_cancel] using rowMul h g⁻¹
  · intro y hy
    have h := (bottom_iff y.1).mp (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (((y.1*g)⁻¹)⁻¹).val 1 = f
    rw [inv_inv, rowMul h, one_mul, hg]
  · intro x _
    exact Prod.ext (by simp) rfl
  · intro y _
    exact Prod.ext (by simp) rfl

theorem count_conjugators (y : Space s r) :
    ((Finset.univ : Finset (Space s r)).filter (fun x => shift x y ∈ normal s r)).card =
      (normal s r).card * s^r * (good y).card := by
  classical
  have pred : (Finset.univ.filter fun x => shift x y ∈ normal s r) =
      (Finset.univ.filter fun x => rowKey x ∈ good y) := by
    ext x
    simp only [Finset.mem_filter, shiftTest]
  rw [pred, ← Finset.sum_card_fiberwise_eq_card_filter]
  have q (f) (hf : f ∈ good y) := fiber_count r f (Finset.mem_filter.mp hf).2.1
  rw [Finset.sum_congr rfl q, Finset.sum_const, smul_eq_mul, mul_comm]

theorem oneColumn (y : Space s r) (h : y ≠ (1,0)) :
    ∃ u : Vec s, u ≠ 0 ∧ ∀ f ∈ good y, dotProduct f u = 0 := by
  classical
  by_contra miss
  apply h
  have zero (u : Vec s) (hu : ∀ f ∈ good y, dotProduct f u = 0) : u = 0 := by
    by_contra ne
    exact miss ⟨u,ne,hu⟩
  apply Prod.ext
  · apply Units.ext
    change y.1.val = (1:Mat s)
    apply Matrix.mulVec_injective
    funext v
    rw [← sub_eq_zero, ← Matrix.sub_mulVec]
    exact zero _ fun f hf => (Finset.mem_filter.mp hf).2.2.1 v
  · funext i
    exact zero _ fun f hf => (Finset.mem_filter.mp hf).2.2.2 i

theorem coordBound (S : Finset (Vec s)) (u : Vec s) (i j : Fin 2) (hi : u i ≠ 0)
    (ne : i ≠ j) (hn : ∀ f ∈ S, f ≠ 0)
    (he : ∀ f ∈ S, f i * u i + f j * u j = 0) : S.card ≤ s-1 := by
  have uniq (f g : Vec s) (hf : f i * u i + f j * u j = 0)
      (hg : g i * u i + g j * u j = 0) (h : f j = g j) : f = g := by
    rw [h] at hf
    have hi' : f i = g i := mul_right_cancel₀ hi (add_right_cancel (hf.trans hg.symm))
    funext k
    rcases (show k = i ∨ k = j by omega) with rfl|rfl
    · exact hi'
    · exact h
  rw [← nz_size (s:=s)]
  apply Finset.card_le_card_of_injOn (fun f => f j)
  · intro f hf
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro eq
    exact hn f hf (uniq f 0 (he f hf) (by simp) eq)
  · exact fun f hf g hg eq => uniq f g (he f hf) (he g hg) eq

theorem good_upper (y : Space s r) (h : y ≠ (1,0)) : (good y).card ≤ s-1 := by
  classical
  obtain ⟨u,hu,test⟩ := oneColumn y h
  have ne (f) (hf : f ∈ good y) : f ≠ 0 := (Finset.mem_filter.mp hf).2.1
  simp only [dotProduct, Fin.sum_univ_two] at test
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro h1
      apply hu
      funext i
      fin_cases i
      · exact h0
      · exact h1
    refine coordBound _ u 1 0 h1 one_ne_zero ne ?_
    exact fun f hf => (add_comm _ _).trans (test f hf)
  · exact coordBound _ u 0 1 h0 zero_ne_one ne test

theorem good_lower {y : Space s r} (h : y ∈ special s r) : s-1 ≤ (good y).card := by
  classical
  obtain ⟨f,hf,t⟩ := (Finset.mem_filter.mp h).2
  rw [← nz_size (s:=s)]
  apply Finset.card_le_card_of_injOn (fun c => c • f)
  · intro c hc
    have c0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, smul_ne_zero c0 hf, ?_, ?_⟩
    · intro v
      rw [smul_dotProduct, t.1 v, smul_zero]
    · intro i
      rw [smul_dotProduct, t.2 i, smul_zero]
  · intro a _ b _ eq
    change a • f = b • f at eq
    exact (smul_left_injective _ hf) eq

theorem full_good :
    good ((1,0) : Space s r) = (Finset.univ : Finset (Vec s)).erase 0 := by
  classical
  ext f
  simp [good,rowTest]

theorem in_special (y : Space s r) : y ∈ special s r ↔ (good y).Nonempty := by
  classical
  simp [special, Finset.Nonempty, good]

theorem vec_card : (Fintype.card (Vec s)) = s^2 := by
  simp [Vec,ZMod.card]

theorem prime_lb (s : ℕ) [Fact (Nat.Prime s)] : 2 ≤ s := (Fact.out : Nat.Prime s).two_le

theorem good_count (y : Space s r) :
    (good y).card = (s-1) * ((if y ∈ special s r then 1 else 0) +
      (if y = (1,0) then s else 0)) := by
  classical
  by_cases he : y = (1,0)
  · subst y
    have eq : (good ((1,0) : Space s r)).card = s^2 - 1 := by
      rw [full_good, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, vec_card]
    have hp := prime_lb s
    have pos : 0 < s^2-1 := by
      have h2 : 4 ≤ s^2 := by nlinarith
      omega
    have hs : ((1,0) : Space s r) ∈ special s r :=
      (in_special _).mpr (Finset.card_pos.mp (eq.symm ▸ pos))
    rw [eq, ite_eq_left hs, ite_eq_left rfl, Nat.sub_mul, one_mul]
    rw [show s*(1+s) = s+s^2 by ring]
    omega
  · rw [ite_eq_right he, add_zero]
    by_cases h : y ∈ special s r
    · rw [ite_eq_left h, mul_one]
      exact le_antisymm (good_upper y he) (good_lower h)
    · rw [ite_eq_right h,mul_zero]
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (mt (in_special y).mpr h))

def transport (g : GLQ s) (y : Space s r) : Space s r :=
  (g * y.1 * g⁻¹, fun i => g.val.mulVec (y.2 i))

theorem transport_inv (g : GLQ s) (y : Space s r) :
    transport g⁻¹ (transport g y) = y := by
  apply Prod.ext
  · change g⁻¹ * (g * y.1 * g⁻¹) * (g⁻¹)⁻¹ = y.1
    group
  · funext i
    exact matCancel g _

theorem transport_test (g : GLQ s) (y : Space s r) :
    transport g y ∈ normal s r ↔ g.val 1 ∈ good y := by
  have t : shift ((g⁻¹,0) : Space s r) y = transport g y := by
    simp [shift,affine,rev,transport]
  have h := shiftTest ((g⁻¹,0) : Space s r) y
  rw [t] at h
  simpa only [rowKey, inv_inv] using h

theorem count_at (r : ℕ) (f : Vec s) (hf : f ≠ 0) :
    ((Finset.univ : Finset (Space s r)).filter fun y => f ∈ good y).card =
    (normal s r).card := by
  obtain ⟨g,rfl⟩ := realize hf
  refine Finset.card_bij' (fun y _ => transport g y) (fun z _ => transport g⁻¹ z)
    ?_ ?_ (fun y _ => transport_inv g y) ?_
  · intro y hy
    exact (transport_test g y).mpr (Finset.mem_filter.mp hy).2
  · intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (transport_test g _).mp ?_⟩
    have e := transport_inv g⁻¹ z
    rw [inv_inv] at e
    rwa [e]
  · intro z _
    simpa only [inv_inv] using transport_inv g⁻¹ z

theorem total_by_row (s r : ℕ) [Fact (Nat.Prime s)] :
    (∑ y : Space s r, (good y).card) = (s^2 - 1) * (normal s r).card := by
  classical
  let V := (Finset.univ : Finset (Vec s)).erase 0
  have h (y : Space s r) : (good y).card =
      ∑ f ∈ V, if f ∈ good y then 1 else 0 := by
    have eq : V.filter (fun f => f ∈ good y) = good y := by
      ext f
      simp only [V, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        good, true_and]
      tauto
    rw [← Finset.card_filter, eq]
  have sumf (f : Vec s) (hf : f ∈ V) :
      (∑ y : Space s r, if f ∈ good y then (1:ℕ) else 0) = (normal s r).card := by
    rw [← Finset.card_filter]
    exact count_at r f (Finset.mem_erase.mp hf).1
  have card : V.card = s^2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, vec_card]
  simp_rw [h]
  rw [Finset.sum_comm, Finset.sum_congr rfl sumf, Finset.sum_const, smul_eq_mul, card]

theorem total_by_element (s r : ℕ) [Fact (Nat.Prime s)] :
    (∑ y : Space s r, (good y).card) = (s-1) * ((special s r).card + s) := by
  classical
  have card : (∑ y : Space s r, if y ∈ special s r then (1:ℕ) else 0) =
      (special s r).card := by
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp
  simp_rw [good_count]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, card]
  simp

theorem special_size : (special s r).card = (s^3-s)*s^r - s := by
  have hs := prime_lb s
  have aux := (total_by_element s r).symm.trans (total_by_row s r)
  rw [normal_size] at aux
  have eq : (special s r).card + s = (s^2 - 1) * s^(r+1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < s-1 by omega)
    exact aux.trans (by ring)
  have step : (s^2-1)*s = s^3-s := by
    rw [Nat.sub_mul, one_mul, ← pow_succ]
  rw [pow_succ s r, mul_comm (s^r), ← mul_assoc, step] at eq
  omega

end ArtinTwo
end

open ArtinTwo

theorem Conjectures.Erdos.EllipticArtinSl2PerfectnessAndBorelCharacter : (∀ (s : ℕ) [Fact (Nat.Prime s)],
let L := Matrix.GeneralLinearGroup (Fin 2) (ZMod s)
let V := Fin 2 → ZMod s
(5 ≤ s →
  let D := Matrix.SpecialLinearGroup (Fin 2) (ZMod s)
  commutator D = ⊤ ∧
  Subgroup.closure {a : D | orderOf a = s} = ⊤ ∧
  (∀ v : V, Matrix.mulVec (-1 : Matrix (Fin 2) (Fin 2) (ZMod s)) v = v → v = 0) ∧
  (∀ (H : Type) [Group H] [Fintype H] (G : Subgroup (H × L)),
    Nat.Coprime (Fintype.card H) s →
    Function.Surjective ((MonoidHom.fst H L).comp G.subtype) →
    Function.Surjective ((MonoidHom.snd H L).comp G.subtype) →
    (∀ a : D, (1, Matrix.SpecialLinearGroup.toGL a) ∈ ⁅G, G⁆ ∧
      (1, Matrix.SpecialLinearGroup.toGL a) ∈ G) ∧
    (∀ h ∈ commutator H, (h, (-1 : L)) ∈ ⁅G, G⁆))) ∧
(∀ r : ℕ, 1 ≤ r →
  let X := L × (Fin r → V)
  let mul := fun a b : X =>
    (a.1 * b.1, fun i => a.2 i + Matrix.mulVec a.1.val (b.2 i))
  let inv := fun a : X =>
    (a.1⁻¹, fun i => -(Matrix.mulVec (a.1⁻¹).val (a.2 i)))
  let allX := (Finset.univ : Finset X)
  let N := allX.filter fun a =>
    a.1.val 1 0 = 0 ∧ a.1.val 1 1 = 1 ∧ ∀ i, a.2 i 1 = 0
  let bad := fun a : X => ∃ f : V, f ≠ 0 ∧
    (∀ v : V, dotProduct f (Matrix.mulVec (a.1.val - 1) v) = 0) ∧
    (∀ i, dotProduct f (a.2 i) = 0)
  let C := @Finset.filter X bad (fun _ => Classical.propDecidable _) allX
  N.card = s^(r+1) * (s-1) ∧
  C.card = (s^3 - s) * s^r - s ∧
  ∀ σ : X, (allX.filter fun x => mul (mul (inv x) σ) x ∈ N).card =
    N.card * (s^r * (s-1)) * ((if σ ∈ C then 1 else 0) + (if σ = (1, 0) then s else 0)))) := by
  intro s hs L V
  constructor
  · intro h D
    exact ⟨Matrix.SL2.commutator_eq_top (twoFacts h).1 (twoFacts h).2,
      generate, fixedNeg h, fun _ _ _ G hc hfst hsnd => joint h G hc hfst hsnd⟩
  intro r _ X mul inv allX N bad C
  have hN : N = normal s r := by
    ext x
    simp only [N,allX,normal,subN,bottomFix,Finset.mem_filter,and_assoc]
  have hC : C = special s r := by
    have cmp (p : X → Prop) (d e : DecidablePred p) :
        @Finset.filter X p d allX = @Finset.filter X p e allX := by
      rw [Subsingleton.elim d e]
    exact cmp bad _ _
  simp only [hN,hC]
  refine ⟨normal_size,special_size,?_⟩
  intro y
  change ((Finset.univ : Finset (Space s r)).filter (fun x => shift x y ∈ normal s r)).card = _
  rw [count_conjugators, good_count]
  ring
