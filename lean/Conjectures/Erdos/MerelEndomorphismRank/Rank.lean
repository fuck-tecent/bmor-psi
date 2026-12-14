import Mathlib
import Conjectures.Erdos.MerelEndomorphismRank.Towers

namespace MerelTower.Gauge

open Filter
open scoped Topology

variable {G : Type} [AddCommGroup G] (D : Gauge G)

lemma isolate (n : ℕ) (hn : 0 < n) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ D.B t, n • x = (0 : G) → x = 0 := by
  have : Finite {x : G // n • x = 0} := D.fin n hn
  have hp := D.hb
  have lim : Tendsto (fun m : ℕ => 1 / D.b^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp)
  have h : ∀ᶠ m : ℕ in atTop, ∀ z : {x : G // n • x = 0},
      z.val ∈ D.B (1/D.b^m) → z.val = 0 := by
    apply eventually_all.mpr
    intro z
    by_cases hz : z.val = 0
    · exact Eventually.of_forall fun _ _ => hz
    obtain ⟨s,hs,h⟩ := D.sep z.val hz
    exact (lim.eventually (eventually_lt_nhds hs)).mono
      fun _ hu hv => (h (D.mono hu.le hv)).elim
  obtain ⟨m,hm⟩ := h.exists
  exact ⟨_,one_div_pos.mpr (pow_pos (zero_lt_one.trans hp) m),fun x hx he => hm ⟨x,he⟩ hx⟩

lemma torsion_free : HasUniqueDiv D.L where
  nsmul_right_injective n hn := by
    intro x y h
    change n • x = n • y at h
    let z := x-y
    have hz : n • z = 0 := by rw [show z = x-y from rfl,smul_sub,h,sub_self]
    obtain ⟨t,ht,hi⟩ := D.isolate n (Nat.pos_of_ne_zero hn)
    obtain ⟨m,hm⟩ := eventually_atTop.1 (D.decay z t ht)
    apply sub_eq_zero.mp
    change z = 0
    apply Subtype.ext
    funext i
    have hv : z.val (i+m) = 0 :=
      hi _ (hm _ (by omega)) (congrArg (fun v : D.L => v.val (i+m)) hz)
    change z.val i = 0
    rw [← D.shift z i m,hv,smul_zero]

def tail (t : ℝ) (n : ℕ) : Set D.L := {x | ∀ i ≥ n, x.val i ∈ D.B t}

def Safe (δ : ℝ) : Prop := 0 < δ ∧ δ ≤ D.r ∧ δ ≤ D.ρ ∧
  ∀ x ∈ D.B δ, ∀ y ∈ D.B δ, (3 : ℕ) • x = (3 : ℕ) • y → x = y

lemma safe_exists : ∃ δ, D.Safe δ := by
  obtain ⟨t,ht,hi⟩ := D.isolate 3 (by decide)
  let δ := min (min D.r D.ρ) (t / D.C)
  have hp : 0 < δ := lt_min (lt_min D.hr D.hρ) (div_pos ht D.hC)
  have hδ : δ ≤ D.ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hle : D.C*δ ≤ t := by
    rw [mul_comm]
    exact (le_div_iff₀ D.hC).mp (min_le_right _ _)
  refine ⟨δ,hp,(min_le_left _ _).trans (min_le_left _ _),hδ,?_⟩
  intro x hx y hy h
  apply sub_eq_zero.mp
  exact hi _ (D.mono hle (D.diff δ hp hδ _ hx _ hy)) (by rw [smul_sub,h,sub_self])

lemma at_tail {x : D.L} {m : ℕ} {δ : ℝ} (hs : D.Safe δ) (hx : x ∈ D.tail δ m)
    (a : ℕ) (n : ℕ) (hn : m+a ≤ n) : x.val n ∈ D.B (δ/D.b^a) := by
  induction a generalizing n with
  | zero => simpa using hx n (by omega)
  | succ a ih =>
    rcases n with _|n
    · omega
    have hp : 0 < D.b := zero_lt_one.trans D.hb
    have ht : 0 < δ / D.b ^ a := div_pos hs.1 (pow_pos hp a)
    obtain ⟨y,hy,he⟩ := D.lift _ ht ((D.shrink a δ hs.1.le).trans hs.2.1)
      _ (ih n (by omega))
    rw [div_div,← pow_succ] at hy
    have hmem := D.mono (D.shrink (a+1) _ hs.1.le) hy
    exact (hs.2.2.2 y hmem _ (hx _ (by omega)) (he.trans (D.step x n).symm)) ▸ hy

lemma finite_tail {δ : ℝ} (hs : D.Safe δ) (m : ℕ) : (D.tail δ m).Finite := by
  let T := {x : G // (3^m : ℕ) • x = 0}
  have : Finite T := D.fin (3^m) (show 0 < (3:ℕ)^m by positivity)
  let f : D.tail δ m → T := fun x => ⟨x.val.val m,D.killed _ _⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro x y h
  have he : x.val.val m = y.val.val m := congrArg Subtype.val h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  rcases le_total i m with hi|hi
  · have h₁ := D.shift x.val i (m-i)
    have h₂ := D.shift y.val i (m-i)
    rw [Nat.add_sub_of_le hi,he] at h₁
    rw [Nat.add_sub_of_le hi] at h₂
    exact h₁.symm.trans h₂
  · induction i, hi using Nat.le_induction with
    | base => exact he
    | succ i hi ih =>
      exact hs.2.2.2 _ (x.property _ (by omega)) _ (y.property _ (by omega))
        ((D.step x.val i).trans (ih.trans (D.step y.val i).symm))

lemma divide (m : ℕ) (x : D.L) (h : x.val m = 0) :
    ∃ y : D.L, (3^m : ℕ) • y = x ∧ ∀ n, y.val n = x.val (n+m) := by
  let v : ℕ → G := fun n => x.val (n+m)
  have hd : D.Decay v := by
    intro t ht
    obtain ⟨N,hN⟩ := eventually_atTop.1 (D.decay x _ ht)
    exact eventually_atTop.2 ⟨N,fun n hn => hN _ (by omega)⟩
  have hs (n : ℕ) : (3 : ℕ) • v (n+1) = v n := by
    change (3 : ℕ) • x.val (n+1+m) = x.val (n+m)
    rw [show n+1+m = n+m+1 by omega,D.step]
  let y : D.L := ⟨v,⟨hd,hs⟩,by change x.val (0+m) = 0; rwa [zero_add]⟩
  exact ⟨y,Subtype.ext (funext fun n => D.shift x n m),fun _ => rfl⟩

set_option maxHeartbeats 1200000 in
lemma finite : Module.Finite ℤ D.L := by
  classical
  obtain ⟨δ,hδ⟩ := D.safe_exists
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt D.C D.hb
  let T := {x : G // (3^(a+1) : ℕ) • x = 0}
  have : Finite T := D.fin (3^(a+1)) (show 0 < (3:ℕ)^(a+1) by positivity)
  choose v hv using fun x : T => D.complete (a+1) _ x.property
  have hp : 0 < δ := hδ.1
  have h₁ : 0 < δ / D.b ^ a := div_pos hp (pow_pos (zero_lt_one.trans D.hb) _)
  have limit : ∀ᶠ i in atTop, ∀ x : T, (v x).val i ∈ D.B (δ / D.b ^ a) :=
    eventually_all.mpr fun x => D.decay (v x) _ h₁
  obtain ⟨M,hM⟩ := eventually_atTop.1 limit
  let S := Set.range v ∪ D.tail δ M
  refine Module.Finite.of_fg_top (Submodule.fg_def.mpr
    ⟨S,(Set.finite_range _).union (D.finite_tail hδ M),eq_top_iff.mpr ?_⟩)
  have gen (m : ℕ) : ∀ x ∈ D.tail δ (M+m), x ∈ Submodule.span ℤ S := by
    induction m with
    | zero =>
      intro x hx
      exact Submodule.subset_span (Set.mem_union_right _ hx)
    | succ m ih =>
      intro x hx
      let z : T := ⟨_,D.killed x (a+1)⟩
      have hz : (x-v z).val (a+1) = 0 := by
        change x.val (a+1) - (v z).val (a+1) = 0
        exact sub_eq_zero.mpr (hv z).symm
      obtain ⟨y,he,hy⟩ := D.divide (a+1) (x - v z) hz
      have htail : y ∈ D.tail δ (M+m) := by
        intro n hn
        rw [hy]
        have hle : D.C*(δ/D.b^a) ≤ δ := by
          rw [← mul_div_assoc]
          exact (div_le_iff₀ (pow_pos (zero_lt_one.trans D.hb) _)).mpr
            (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ha.le hp.le)
        exact D.mono hle (D.diff _ h₁ ((D.shrink a _ hp.le).trans hδ.2.2.1)
          _ (D.at_tail hδ hx a _ (by omega)) _ (hM _ (by omega) z))
      have hu := (Submodule.span ℤ S).toAddSubgroup.nsmul_mem (ih y htail) (3^(a+1))
      rw [he] at hu
      have hw : v z ∈ Submodule.span ℤ S :=
        Submodule.subset_span (Set.mem_union_left _ (Set.mem_range_self z))
      simpa only [sub_add_cancel] using (Submodule.span ℤ S).add_mem hu hw
  intro x _
  obtain ⟨N,hN⟩ := eventually_atTop.1 (D.decay x δ hp)
  exact gen N x (fun i hi => hN i (by omega))

lemma rank {d : ℕ} (hc : Nat.card {x : G // (3 : ℕ) • x = 0} = 3^d) :
    Module.finrank ℤ D.L = d := by
  have := D.torsion_free
  have := D.finite
  let e : D.L →+ G := AddMonoidHom.mk' (fun x => x.val 1) (fun _ _ => rfl)
  have hj : e.ker = (nsmulAddMonoidHom (α := D.L) 3).range := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,_⟩ := D.divide 1 x hx
      refine ⟨y, ?_⟩
      change (3 : ℕ) • y = x
      simpa only [pow_one] using hy
    · rintro ⟨y,rfl⟩
      change (3 : ℕ) • y.val 1 = 0
      simpa only [pow_one] using D.killed y 1
  have hr : e.range = AddMonoidHom.ker (nsmulAddMonoidHom (α := G) 3) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      change (3 : ℕ) • x.val 1 = 0
      simpa only [pow_one] using D.killed x 1
    · intro hz
      exact D.complete 1 z (by rw [pow_one]; exact hz)
  have hi := AddSubgroup.index_ker e
  rw [hj,hr,AddSubgroup.index_range_nsmul] at hi
  exact (pow_right_strictMono₀ (by decide : 1 < (3 : ℕ))).injective (hi.trans hc)

end MerelTower.Gauge
