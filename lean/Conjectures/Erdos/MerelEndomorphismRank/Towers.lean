import Mathlib

namespace MerelTower

open Filter
open scoped Topology

structure Gauge (G : Type) [AddCommGroup G] where
  B : ℝ → Set G
  mono : Monotone B
  zero : ∀ t : ℝ, 0 < t → (0 : G) ∈ B t
  sep : ∀ x : G, x ≠ 0 → ∃ t : ℝ, 0 < t ∧ x ∉ B t
  cov : ∀ t : ℝ, 0 < t → ∃ F : Finset G, ∀ x : G, ∃ a ∈ F, x-a ∈ B t
  C : ℝ
  ρ : ℝ
  r : ℝ
  b : ℝ
  hC : 0 < C
  hρ : 0 < ρ
  hr : 0 < r
  hb : 1 < b
  diff : ∀ t : ℝ, 0 < t → t ≤ ρ → ∀ x ∈ B t, ∀ y ∈ B t, x-y ∈ B (C*t)
  div : ∀ n : ℕ, 1 ≤ n → Function.Surjective (fun x : G => n • x)
  lift : ∀ t : ℝ, 0 < t → t ≤ r → ∀ x ∈ B t, ∃ y ∈ B (t/b), (3 : ℕ) • y = x
  fin : ∀ n : ℕ, 1 ≤ n → Finite {x : G // n • x = 0}

namespace Gauge

variable {G : Type} [AddCommGroup G] (D : Gauge G)

def Decay (x : ℕ → G) : Prop := ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop, x n ∈ D.B t

lemma decay_sub {x y : ℕ → G} (hx : D.Decay x) (hy : D.Decay y) : D.Decay (x-y) := by
  intro t ht
  let δ := min D.ρ (t/D.C)
  have hd : 0 < δ := lt_min D.hρ (div_pos ht D.hC)
  have hle : D.C * δ ≤ t := by
    rw [mul_comm]
    exact (le_div_iff₀ D.hC).mp (min_le_right _ _)
  filter_upwards [hx δ hd,hy δ hd] with n u v
  exact D.mono hle (D.diff δ hd (min_le_left _ _) _ u _ v)

def threads : AddSubgroup (ℕ → G) :=
  AddSubgroup.ofSub {x | D.Decay x ∧ ∀ i, (3 : ℕ) • x (i+1) = x i}
    ⟨0, fun _ ht => Eventually.of_forall fun _ => D.zero _ ht,fun _ => smul_zero _⟩
    (fun x hx y hy => by
      change D.Decay (x + -y) ∧ ∀ i, (3 : ℕ) • (x + -y) (i+1) = (x + -y) i
      rw [← sub_eq_add_neg]
      refine ⟨D.decay_sub hx.1 hy.1, fun i => ?_⟩
      change (3 : ℕ) • (x (i+1) - y (i+1)) = x i - y i
      rw [smul_sub,hx.2,hy.2])

def L : AddSubgroup (ℕ → G) :=
  D.threads ⊓ (Pi.evalAddMonoidHom (fun _ : ℕ => G) 0).ker

lemma decay (x : D.L) : D.Decay x.val := x.property.1.1
lemma step (x : D.L) (n : ℕ) : (3 : ℕ) • x.val (n+1) = x.val n := x.property.1.2 n
lemma base (x : D.L) : x.val 0 = 0 := x.property.2

lemma shift (x : D.L) (n m : ℕ) : (3^m : ℕ) • x.val (n+m) = x.val n := by
  induction m with
  | zero => rw [pow_zero, one_smul, Nat.add_zero]
  | succ m ih =>
    rw [pow_succ, mul_smul, ← Nat.add_assoc, D.step, ih]

lemma killed (x : D.L) (n : ℕ) : (3^n : ℕ) • x.val n = 0 := by
  simpa only [zero_add,D.base] using D.shift x 0 n

lemma shrink (j : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    t/D.b^j ≤ t := div_le_self ht (one_le_pow₀ D.hb.le)

lemma small_lift (x : G) (hx : x ∈ D.B D.r) :
    ∃ y : D.threads, y.val 0 = x := by
  have hp : 0 < D.b := zero_lt_one.trans D.hb
  let U := fun n : ℕ => {z : G // z ∈ D.B (D.r/D.b^n)}
  have e (n : ℕ) (z : U n) : ∃ w : U (n+1), (3 : ℕ) • w.val = z.val := by
    obtain ⟨w,hw,h⟩ := D.lift _ (div_pos D.hr (pow_pos hp n))
      (D.shrink n _ D.hr.le) _ z.property
    exact ⟨⟨w,by rw [pow_succ,← div_div]; exact hw⟩,h⟩
  let Y : ∀ n : ℕ, U n := Nat.rec (motive := U) ⟨x,by simpa using hx⟩
    (fun n z => (e n z).choose)
  have lim : Tendsto (fun n : ℕ => D.r/D.b^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt D.hb)
  refine ⟨⟨fun n => (Y n).val, ?_,fun n => (e n (Y n)).choose_spec⟩,rfl⟩
  intro t ht
  exact (lim.eventually (eventually_lt_nhds ht)).mono fun n hn => D.mono hn.le (Y n).property

lemma all_lift (x : G) : ∃ y : D.threads, y.val 0 = x := by
  classical
  let R : AddSubgroup G := D.threads.map (Pi.evalAddMonoidHom (fun _ : ℕ => G) 0)
  have hR : D.B D.r ⊆ R := by
    intro z hz
    obtain ⟨y,hy⟩ := D.small_lift z hz
    exact ⟨y.val,y.property,hy⟩
  have hmem : x ∈ R := by
    obtain ⟨F,hF⟩ := D.cov D.r D.hr
    let k := F.card + 1
    obtain ⟨v,hv⟩ := D.div k.factorial (Nat.factorial_pos k) x
    change k.factorial • v = x at hv
    choose a ha hu using fun i : Fin k => hF (i.val • v)
    let box : Fin k → F := fun i => ⟨a i,ha i⟩
    have aux (i j : Fin k) (h : i < j) (he : a i = a j) : x ∈ R := by
      have hj := hR (hu j)
      have hi := hR (hu i)
      rw [he] at hi
      have hd : (j.val-i.val) • v ∈ R := by
        have := R.sub_mem hj hi
        rw [sub_sub_sub_cancel_right] at this
        have he' : (j.val-i.val) • v = j.val • v - i.val • v := by
          rw [eq_sub_iff_add_eq,← add_smul,Nat.sub_add_cancel (Fin.le_def.mp h.le)]
        rwa [he']
      obtain ⟨u,heq⟩ := Nat.dvd_factorial (show 0 < j.val - i.val by omega)
        (show j.val - i.val ≤ k by omega)
      rw [← hv,heq,mul_comm,mul_smul]
      exact R.nsmul_mem hd u
    by_contra h
    have inj : Function.Injective box := by
      intro i j he
      have he' : a i = a j := congrArg Subtype.val he
      rcases lt_trichotomy i j with h'|h'|h'
      · exact (h (aux i j h' he')).elim
      · exact h'
      · exact (h (aux j i h' he'.symm)).elim
    have hc := Fintype.card_le_of_injective box inj
    rw [Fintype.card_fin,Fintype.card_coe] at hc
    exact (Nat.not_succ_le_self F.card) hc
  obtain ⟨y,hy,he⟩ := hmem
  exact ⟨⟨y,hy⟩,he⟩

lemma complete (m : ℕ) (z : G) (hz : (3^m : ℕ) • z = 0) :
    ∃ x : D.L, x.val m = z := by
  obtain ⟨y,hy⟩ := D.all_lift z
  let u : ℕ → G := fun i => if i < m then (3^(m-i) : ℕ) • z else y.val (i-m)
  have hr (i : ℕ) (h : m ≤ i) : u i = y.val (i-m) := ite_eq_right (not_lt.mpr h)
  have hl (i : ℕ) (h : i ≤ m) : u i = (3^(m-i) : ℕ) • z := by
    rcases h.eq_or_lt with rfl|h'
    · rw [hr _ le_rfl,Nat.sub_self,hy,pow_zero,one_smul]
    · exact ite_eq_left h'
  have hdec : D.Decay u := by
    intro t ht
    obtain ⟨N,hN⟩ := eventually_atTop.1 (y.property.1 t ht)
    exact eventually_atTop.2 ⟨N+m, fun i hi => by
      rw [hr i (by omega)]
      exact hN _ (by omega)⟩
  have hs (i : ℕ) : (3 : ℕ) • u (i+1) = u i := by
    by_cases hi : i < m
    · rw [hl _ hi,hl _ hi.le,show m-i = m-(i+1)+1 by omega,pow_succ',mul_smul]
    · rw [hr _ (by omega),hr _ (by omega),show i+1-m = i-m+1 by omega,y.property.2]
  have h0 : u 0 = 0 := by rw [hl _ (Nat.zero_le _),Nat.sub_zero,hz]
  exact ⟨⟨u,⟨hdec,hs⟩,h0⟩,by change u m = z; rw [hr _ le_rfl,Nat.sub_self,hy]⟩

end Gauge
end MerelTower
