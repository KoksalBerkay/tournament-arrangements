import TournamentMatrix

open scoped BigOperators

namespace TournamentArrangement

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two-step charge from the original question: count a middle vertex only once. -/
def symmetricTwoStep (T : Arcs V) (u v : V) : ℕ :=
  ∑ x, if (T u x = true ∧ T x v = true) ∨ (T v x = true ∧ T x u = true) then 1 else 0

theorem symmetricTwoStep_eq {T : Arcs V} (hT : IsTournament T) (u v : V) :
    symmetricTwoStep T u v = numTwoStep T u v + numTwoStep T v u := by
  unfold symmetricTwoStep numTwoStep
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  by_cases ha : T u x = true ∧ T x v = true
  · have hb : ¬ (T v x = true ∧ T x u = true) := by
      intro hb
      by_cases h : u = x
      · subst x
        rw [hT.1] at ha
        simp at ha
      · simp [hT.2 u x h,ha.1] at hb
    simp [ha,hb]
  · by_cases hb : T v x = true ∧ T x u = true <;> simp [ha,hb]

def graphTournamentCost (E : Finset (V × V)) (T : Arcs V) : ℕ :=
  ∑ e ∈ E, (1 + symmetricTwoStep T e.1 e.2)

def graphLinearCost (E : Finset (V × V)) (φ : V ≃ Fin (Fintype.card V)) : ℕ :=
  ∑ e ∈ E, gap (φ e.1).val (φ e.2).val

def graphWeights (E : Finset (V × V)) (u v : V) : ℝ :=
  if (u,v) ∈ E then 1 else 0

theorem value_graphWeights (E : Finset (V × V)) (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {T : Arcs V} (hT : IsTournament T) :
    value (graphWeights E) T = (graphTournamentCost E T : ℝ) := by
  have hs : (∑ e ∈ E, graphWeights E e.1 e.2 * (distance T e.1 e.2 : ℝ)) =
      ∑ e : V × V, graphWeights E e.1 e.2 * (distance T e.1 e.2 : ℝ) := by
    refine Finset.sum_subset (Finset.subset_univ E) (fun e _ he ↦ ?_)
    have hx : (e.1,e.2) ∉ E := he
    simp [graphWeights,hx]
  rw [value, ← hs, graphTournamentCost, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun e he ↦ ?_)
  have he' : (e.1,e.2) ∈ E := he
  rw [graphWeights,ite_eq_left he',one_mul, distance_eq_one_add_twoStep hT (hE e he),
    symmetricTwoStep_eq hT]
  simp [Nat.add_assoc]

theorem layoutCost_graphWeights (E : Finset (V × V)) (φ : V ≃ Fin (Fintype.card V)) :
    layoutCost (graphWeights E) φ = (graphLinearCost E φ : ℝ) := by
  have hs : (∑ e ∈ E, graphWeights E e.1 e.2 * (gap (φ e.1).val (φ e.2).val : ℝ)) =
      ∑ e : V × V, graphWeights E e.1 e.2 * (gap (φ e.1).val (φ e.2).val : ℝ) := by
    refine Finset.sum_subset (Finset.subset_univ E) (fun e _ he ↦ ?_)
    have hx : (e.1,e.2) ∉ E := he
    simp [graphWeights,hx]
  rw [layoutCost, ← hs, graphLinearCost, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun e he ↦ ?_)
  have he' : (e.1,e.2) ∈ E := he
  simp [graphWeights,he']

/-- Conjecture 6.1 for loopless graphs, using one ordered representative per input edge. -/
theorem algorithmica_conjecture_6_1 (E : Finset (V × V)) (hE : ∀ e ∈ E, e.1 ≠ e.2)
    (k : ℕ) :
    (∃ T : Arcs V, IsTournament T ∧ graphTournamentCost E T ≤ k) ↔
      (∃ φ : V ≃ Fin (Fintype.card V), graphLinearCost E φ ≤ k) := by
  have hw : ∀ u v, 0 ≤ graphWeights E u v := by
    intro u v
    unfold graphWeights
    split <;> norm_num
  have he := tournament_linear_threshold_equivalence (graphWeights E) hw (k : ℝ)
  constructor
  · rintro ⟨T,ht,hk⟩
    have hc : value (graphWeights E) T ≤ (k : ℝ) := by
      rw [value_graphWeights E hE ht]
      exact Nat.cast_le.mpr hk
    obtain ⟨φ,hφ⟩ := he.mp ⟨T,ht,hc⟩
    rw [layoutCost_graphWeights] at hφ
    exact ⟨φ,Nat.cast_le.mp hφ⟩
  · rintro ⟨φ,hφ⟩
    have hc : layoutCost (graphWeights E) φ ≤ (k : ℝ) := by
      rw [layoutCost_graphWeights]
      exact Nat.cast_le.mpr hφ
    obtain ⟨T,ht,hk⟩ := he.mpr ⟨φ,hc⟩
    rw [value_graphWeights E hE ht] at hk
    exact ⟨T,ht,Nat.cast_le.mp hk⟩

end

end TournamentArrangement
