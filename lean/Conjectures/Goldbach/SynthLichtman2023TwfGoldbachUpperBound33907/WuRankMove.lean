import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuWangProducts
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTreeCore

/-!
SPDX-License-Identifier: Apache-2.0

Moving profiles to a disjoint union of two alphabets preserves each
entry and each initial segment. The ordinary sieve uses greedy placement of the
small remaining primes, irrespective of the sign. The charged sieve
uses the cubic upper rule for its larger remaining primes.
-/
noncomputable section
namespace WuChen.Rank
open WangS1.Split (Room acc term)
open WangS4.Pack (UpperData)
open Pack
open scoped Classical

variable {α β : Type*} {v : α → ℝ} {f : α → β} {g : β → ℝ}
  {xs ys : List α} {A ν H : ℝ}

theorem mass_map (he : g ∘ f = v) (xs : List α) : mass g (xs.map f) = mass v xs := by
  simp only [mass,List.map_map,he]

theorem lift_packed (hp : Packed v xs ν) (he : g ∘ f = v) :
    Packed g (xs.map f) ν := by
  obtain ⟨q,w,t,u,hp,hq,hu,hw⟩ := hp
  refine ⟨q.map f,w.map f,t.map f,u.map f,?_,?_,?_,?_⟩
  · simpa only [List.map_append] using hp.map f
  · simpa only [mass_map he] using hq
  · simpa only [mass_map he] using hu
  simpa only [mass_map he] using hw

theorem lift_elastic (hp : Elastic v xs ν H) (he : g ∘ f = v) :
    Elastic g (xs.map f) ν H := by
  obtain ⟨q,w,t,u,hp,hq,hw,hu⟩ := hp
  refine ⟨q.map f,w.map f,t.map f,u.map f,?_,?_,?_,?_⟩
  · simpa only [List.map_append] using hp.map f
  · simpa only [mass_map he] using hq
  · simpa only [mass_map he] using hw
  simpa only [mass_map he] using hu

theorem lift_room (h : Room v A xs) (he : g ∘ f = v) : Room g A (xs.map f) := by
  subst v
  induction xs generalizing A with
  | nil => trivial
  | cons x xs ih =>
    rw [Room] at h
    rw [List.map_cons,Room]
    exact ⟨h.1,ih h.2⟩

theorem lift_upper (hp : UpperData A v xs) (he : g ∘ f = v) :
    UpperData A g (xs.map f) := by
  have ht (j : ℕ) : term g (xs.map f) j = term v xs j := by
    subst v
    simp [term]
  have ha (j : ℕ) : acc g (xs.map f) j = acc v xs j := by
    simp [acc,WangS1.Split.mass,he]
  refine ⟨fun j => by rw [ht]; exact hp.pos j,fun j => by rw [ht]; exact hp.cap j,?_,?_,?_⟩
  · intro i j hij
    rw [ht,ht]
    exact hp.mono hij
  · intro i hi
    rw [ha,ht]
    exact hp.cube i hi
  change mass g (xs.map f) ≤ A
  rw [mass_map he]
  exact hp.total

theorem upper_small (hp : UpperData A v xs) (hA : A ≤ 15/100) :
    ∀ y ∈ xs, v y ≤ 5/100 := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hy
  have hm := hp.mono (Nat.zero_le i)
  rw [WangS1.Split.term_eq hi] at hm
  have ht := hp.cube 0 (by decide)
  rw [WangS1.Split.acc_zero] at ht
  linarith only [ht,hA,hm]

theorem pack_small (hp : Packed v xs ν) (hroom : Room v A ys)
    (hfull : mass v xs + A ≤ 58246/100000)
    (hcap : ∀ i ∈ ys, v i ≤ 81/100000) :
    Packed v (xs ++ ys) ν := by
  induction ys generalizing xs A with
  | nil => simpa
  | cons y ys ih =>
    rw [Room] at hroom
    have hg := hp.step (x := y) (by linarith only [hfull,hroom.1,hcap y List.mem_cons_self])
    have h₁ : mass v (xs ++ [y]) + (A - v y) ≤ 58246/100000 := by
      rw [mass_append,mass_cons,mass_nil]
      linarith only [hfull]
    simpa only [List.append_assoc,List.singleton_append] using
      ih hg hroom.2 h₁ (fun z hz => hcap z (List.mem_cons_of_mem _ hz))

theorem attach_elastic (hp : Elastic v xs ν H) (hr : UpperData A v ys)
    (hs : A ≤ 15/100) (ht : H ≤ 5825/10000) (he : H = mass v xs + A)
    (hc : 3*H + A/6 ≤ 174845/100000) :
    WangS3.Geometry.Flexible v (xs ++ ys) 0 ν := by
  have hw : WangS3.Geometry.Elastic v xs 0 ν H := hp
  exact hw.attach hr ht (by rw [zero_add]; exact he.ge) (upper_small hr hs) hc

end WuChen.Rank
end
