module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public import Core
public import ExactDefs

@[expose] public section

open Filter Set
open scoped BigOperators Topology
namespace Erdos12

noncomputable section
open Classical

def Cell (r M : ℕ) : Set ℕ := Set.range (fun t : ℕ => r + M*t)

def seen (A : Set ℕ) (N : ℕ) : Finset ℕ := (Finset.range N).filter (· ∈ A)

lemma mem_seen (A : Set ℕ) (N x : ℕ) : x ∈ seen A N ↔ x < N ∧ x ∈ A := by
  simp [seen]

lemma seen_bound (A : Set ℕ) (r M N : ℕ) (hM : 0 < M) :
    ((seen (A ∩ Cell r M) N).card : ℝ) ≤ N / (M : ℝ) + 1 := by
  suffices h : (seen (A ∩ Cell r M) N).card ≤ N / M + 1 by
    have hc : ((N / M : ℕ) : ℝ) ≤ N / (M : ℝ) := by
      apply (le_div_iff₀ (by exact_mod_cast hM)).2
      exact_mod_cast Nat.div_mul_le_self N M
    exact (by exact_mod_cast h : ((seen (A ∩ Cell r M) N).card : ℝ) ≤ ↑(N / M : ℕ) + 1).trans
      (by linarith)
  rw [← Finset.card_range (N/M+1)]
  apply Finset.card_le_card_of_injOn (fun x => (x-r)/M)
    (t := Finset.range (N/M+1))
  · intro x hx
    obtain ⟨hxN, _, t, rfl⟩ := (mem_seen _ _ _).1 hx
    change (r + M*t - r)/M ∈ Finset.range (N/M+1)
    rw [Finset.mem_range]
    have hh : (r + M*t - r)/M = t := by simp [Nat.mul_comm M, Nat.mul_div_cancel _ hM]
    rw [hh]
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hM).2 (by nlinarith))
  · intro x hx y hy heq
    obtain ⟨_, _, t, rfl⟩ := (mem_seen _ _ _).1 hx
    obtain ⟨_, _, s, rfl⟩ := (mem_seen _ _ _).1 hy
    simp [Nat.mul_comm M, Nat.mul_div_cancel _ hM] at heq
    rw [heq]

def Phase (A : Set ℕ) (r M a j : ℕ) : Set ℕ := A ∩ Cell (r+M*j) (M*a)

lemma phase_cover (A : Set ℕ) (r M a N : ℕ) (ha : 0 < a) :
    seen (A ∩ Cell r M) N ⊆ (Finset.range a).biUnion (fun j => seen (Phase A r M a j) N) := by
  intro x hx
  obtain ⟨hxN, hxA, t, rfl⟩ := (mem_seen _ _ _).1 hx
  apply Finset.mem_biUnion.2
  refine ⟨t % a, Finset.mem_range.2 (Nat.mod_lt _ ha), (mem_seen _ _ _).2 ⟨hxN,hxA,?_⟩⟩
  refine ⟨t/a, ?_⟩
  change r + M*(t%a) + M*a*(t/a) = r + M*t
  rw [mul_assoc, add_assoc, ← mul_add, Nat.mod_add_div]

lemma finite_seen_bound {P : Set ℕ} (h : P.Finite) (N : ℕ) :
    (seen P N).card ≤ P.ncard := by
  rw [Set.ncard_eq_toFinset_card P h]
  apply Finset.card_le_card
  intro x hx
  exact h.mem_toFinset.2 ((mem_seen _ _ _).1 hx).2

def HalfPhaseBound (A : Set ℕ) : Prop :=
  ∀ r M : ℕ, 0 < M → ∀ a ∈ A ∩ Cell r M, 0 < a →
    2 * ((Finset.range a).filter (fun j => (Phase A r M a j).Infinite)).card ≤ a

lemma induct_bound (A : Set ℕ) (hhalf : HalfPhaseBound A) (k r M : ℕ) (hM : 0 < M) :
    ∃ C : ℝ, ∀ N, ((seen (A ∩ Cell r M) N).card : ℝ) ≤ N / ((M : ℝ) * 2^k) + C := by
  induction k generalizing r M with
  | zero =>
    use 1
    intro N
    simpa using seen_bound A r M N hM
  | succ k ih =>
    by_cases hex : ∃ a ∈ A ∩ Cell r M, 0 < a
    · obtain ⟨a, haA, ha⟩ := hex
      let live := (Finset.range a).filter (fun j => (Phase A r M a j).Infinite)
      have hma : 0 < M*a := Nat.mul_pos hM ha
      choose C hC using (fun j => ih (r+M*j) (M*a) hma)
      let C' : ℕ → ℝ := fun j => if (Phase A r M a j).Infinite then C j else (Phase A r M a j).ncard
      refine ⟨∑ j ∈ Finset.range a, C' j, fun N => ?_⟩
      have hs : ((seen (A ∩ Cell r M) N).card : ℝ) ≤ ∑ j ∈ Finset.range a, ((seen (Phase A r M a j) N).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card (phase_cover A r M a N ha)).trans Finset.card_biUnion_le
      let Q : ℝ := N / ((M : ℝ) * a * 2^k)
      have hpt (j : ℕ) : ((seen (Phase A r M a j) N).card : ℝ) ≤
          (if (Phase A r M a j).Infinite then Q else 0) + C' j := by
        by_cases hj : (Phase A r M a j).Infinite
        · simp only [hj, ite_true, C']; simpa [Q, Phase] using hC j N
        · simp only [hj, ↓reduceIte, C', zero_add]
          exact_mod_cast finite_seen_bound (Set.not_infinite.mp hj) N
      have hsum := Finset.sum_le_sum (s := Finset.range a) (fun j _ => hpt j)
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
      have hc : (live.card : ℝ) * 2 ≤ a := by exact_mod_cast (by simpa [live, Nat.mul_comm] using hhalf r M hM a haA ha : live.card * 2 ≤ a)
      have hden : (Q * a) / 2 = (N : ℝ) / ((M : ℝ) * 2^(k+1)) := by
        dsimp [Q]
        rw [pow_succ]
        field_simp
      have hprod : (live.card : ℝ) * Q ≤ Q * a / 2 := by
        apply (le_div_iff₀ (by norm_num)).2
        have hQ : 0 ≤ Q := by dsimp [Q]; positivity
        nlinarith [mul_le_mul_of_nonneg_right hc hQ]
      change (∑ j ∈ Finset.range a, ((seen (Phase A r M a j) N).card : ℝ)) ≤
        (live.card : ℝ) * Q + ∑ j ∈ Finset.range a, C' j at hsum
      linarith [hs.trans hsum]
    · refine ⟨1, fun N => ?_⟩
      have hsub : seen (A ∩ Cell r M) N ⊆ {0} := by
        intro x hx
        have hxA := ((mem_seen _ _ _).1 hx).2
        simp only [Finset.mem_singleton]
        by_contra h
        exact hex ⟨x,hxA,Nat.pos_of_ne_zero h⟩
      have hh : (seen (A ∩ Cell r M) N).card ≤ 1 := by
        simpa using Finset.card_le_card hsub
      have hr : 0 ≤ (N : ℝ) / ((M : ℝ) * 2^(k+1)) := by positivity
      linarith [(show ((seen (A ∩ Cell r M) N).card : ℝ) ≤ 1 by exact_mod_cast hh)]

lemma density_seen (A : Set ℕ) (hhalf : HalfPhaseBound A) :
    Tendsto (fun N : ℕ => ((seen A N).card : ℝ) / N) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hcell : Cell 0 1 = Set.univ := by
    ext n
    simp [Cell]
  obtain ⟨C,hC⟩ := induct_bound A hhalf k 0 1 (by decide)
  simp only [hcell, Set.inter_univ, Nat.cast_one, one_mul] at hC
  obtain ⟨N,hN⟩ := exists_nat_gt (max C 0 / (ε / 2))
  refine ⟨N+1, fun n hn => ?_⟩
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hn0).2
  have hcε : C < (n:ℝ) * (ε / 2) :=
    (le_max_left C 0).trans_lt ((div_lt_iff₀ (by positivity)).1
      (hN.trans_le (by exact_mod_cast (show N ≤ n by omega))))
  rw [div_pow, one_pow] at hk
  have hp : (n:ℝ) / 2^k < (n:ℝ) * (ε / 2) := by
    calc
      (n:ℝ) / 2^k = (n:ℝ) * (1 / 2^k) := by ring
      _ < _ := mul_lt_mul_of_pos_left hk hn0
  linarith [hC n]

lemma ncard_seen (A : Set ℕ) (N : ℕ) : (A ∩ Set.Iio N).ncard = (seen A N).card := by
  have hf : (A ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
  rw [Set.ncard_eq_toFinset_card _ hf]
  congr 1
  ext x
  simp [mem_seen, and_comm]

lemma half_phase_of_good (A : Set ℕ) (hA : IsGood A) : HalfPhaseBound A := by
  intro r M hM a ha hapos
  rcases ha with ⟨ha, t, ht⟩
  let _ : NeZero a := ⟨Nat.ne_of_gt hapos⟩
  exact phase_count hM a ht.symm ha hA.2

end
end Erdos12
