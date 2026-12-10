module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

@[expose] public section
namespace Erdos12

/-- A reflection of refined residue classes. The live classes occupy at most half. -/
theorem live_class_bound
    {A : Set ℕ} {r M t₀ : ℕ}
    (hM : 0 < M) (a : ℕ) [NeZero a]
    (ha : a = r + M*t₀) (haA : a ∈ A)
    (hgood : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ∣ y+z → x<y → x<z → y=z) :
    let live : Set (ZMod a) :=
      {j | {t : ℕ | r+M*t ∈ A ∧ (t : ZMod a)=j}.Infinite}
    2 * live.ncard ≤ a := by
  classical
  let live : Set (ZMod a) := {j | {t : ℕ | r+M*t ∈ A ∧ (t : ZMod a)=j}.Infinite}
  let L : Finset (ZMod a) := Finset.univ.filter (· ∈ live)
  let e : ZMod a ↪ ZMod a :=
    ⟨fun j => (2 : ZMod a)*(t₀ : ZMod a)-j, fun i j eq => by dsimp at eq; exact sub_right_injective eq⟩
  have noPair : ∀ j ∈ L, e j ∉ L := by
    intro j hj hj'
    have h₁ : j ∈ live := (Finset.mem_filter.mp hj).2
    have h₂ : e j ∈ live := (Finset.mem_filter.mp hj').2
    obtain ⟨x,hx,hxgt⟩ := h₁.exists_gt a
    obtain ⟨y,hy,hygt⟩ := h₂.exists_gt x
    have hx' : r+M*x ∈ A ∧ (x : ZMod a)=j := hx
    have hy' : r+M*y ∈ A ∧ (y : ZMod a)=e j := hy
    have hxt : x ≤ M*x := by
      simpa using Nat.mul_le_mul_right x (show 1 ≤ M by omega)
    have hyt : y ≤ M*y := by
      simpa using Nat.mul_le_mul_right y (show 1 ≤ M by omega)
    have hyx : r+M*x < r+M*y := by
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hygt hM) _
    have hz : (r : ZMod a) + (M : ZMod a)*(t₀ : ZMod a) = 0 := by
      exact_mod_cast (show ((r+M*t₀ : ℕ) : ZMod a)=0 by rw [←ha]; simp)
    have hdiv : a ∣ (r+M*x) + (r+M*y) := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hx'.2,hy'.2]
      change (r : ZMod a) + M*j + (r + M*(2*(t₀ : ZMod a)-j)) = 0
      calc
        _ = 2*((r : ZMod a)+M*(t₀ : ZMod a)) := by ring
        _ = _ := by rw [hz,mul_zero]
    exact (ne_of_lt hyx) (hgood a haA _ hx'.1 _ hy'.1 hdiv (by omega) (by omega))
  have disj : Disjoint L (L.map e) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hze
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hze
    exact noPair j hj hz
  have hcard : (L ∪ L.map e).card ≤ a := by
    simpa [ZMod.card] using Finset.card_le_univ (L ∪ L.map e)
  rw [Finset.card_union_of_disjoint disj, Finset.card_map] at hcard
  have heq : L = live.toFinset := by ext j; simp [L]
  change 2*live.ncard ≤ a
  rw [Set.ncard_eq_toFinset_card',←heq]
  omega

open scoped Classical in
theorem phase_count
    {A : Set ℕ} {r M t₀ : ℕ}
    (hM : 0 < M) (a : ℕ) [NeZero a]
    (ha : a = r + M*t₀) (haA : a ∈ A)
    (hgood : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ∣ y+z → x<y → x<z → y=z) :
    2 * ((Finset.range a).filter (fun j =>
      (A ∩ Set.range (fun t : ℕ => (r+M*j) + M*a*t)).Infinite)).card ≤ a := by
  classical
  let live : Set (ZMod a) := {j | {t : ℕ | r+M*t ∈ A ∧ (t : ZMod a)=j}.Infinite}
  have h := live_class_bound hM a ha haA hgood
  change 2*live.ncard ≤ a at h
  rw [Set.ncard_eq_toFinset_card'] at h
  let e : ZMod a ↪ ℕ := ⟨ZMod.val, ZMod.val_injective a⟩
  have ep (j : ℕ) (hj : j < a) :
      (A ∩ Set.range (fun t : ℕ => (r+M*j) + M*a*t)).Infinite ↔
        ((j : ZMod a) ∈ live) := by
    let T : Set ℕ := {t | r+M*t ∈ A ∧ (t : ZMod a)=(j : ZMod a)}
    have eq : (fun t : ℕ => r+M*t) '' T =
        A ∩ Set.range (fun t : ℕ => (r+M*j) + M*a*t) := by
      ext x
      constructor
      · rintro ⟨t,⟨ht,htj⟩,rfl⟩
        have e : t % a = j := by
          simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hj] using congrArg ZMod.val htj
        refine ⟨ht,t/a,?_⟩
        have td : j + a*(t/a) = t := by
          rw [← e]
          exact Nat.mod_add_div _ _
        calc
          _ = r+M*(j+a*(t/a)) := by ring
          _ = _ := by rw [td]
      · rintro ⟨hx,⟨t,rfl⟩⟩
        have ee : r+M*(j+a*t) = (r+M*j)+M*a*t := by ring
        refine ⟨j+a*t,⟨by rwa [ee],?_⟩,ee⟩
        simp
    rw [←eq]
    exact Set.infinite_image_iff (fun x _ y _ hxy => by
      exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel hxy))
  have he : live.toFinset.map e = (Finset.range a).filter (fun j =>
      (A ∩ Set.range (fun t : ℕ => (r+M*j) + M*a*t)).Infinite) := by
    ext j
    constructor
    · intro hj
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hj
      have hza : z.val < a := ZMod.val_lt z
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hza,(ep _ hza).mpr ?_⟩
      rw [ZMod.natCast_zmod_val]
      exact Set.mem_toFinset.mp hz
    · intro hj
      obtain ⟨ha',hp⟩ := Finset.mem_filter.mp hj
      have hja := Finset.mem_range.mp ha'
      exact Finset.mem_map.mpr ⟨(j : ZMod a),
        Set.mem_toFinset.mpr ((ep j hja).mp hp), ZMod.val_natCast_of_lt hja⟩
  rw [←he,Finset.card_map]
  exact h

end Erdos12

