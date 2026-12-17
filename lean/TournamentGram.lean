import TournamentConvex

open scoped BigOperators

namespace TournamentArrangement

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev RMatrix (V : Type*) := Matrix V V ℝ

def gram (D : RMatrix V) : RMatrix V :=
  fun i j ↦ ∑ x, D i x * D j x

omit [DecidableEq V] in
theorem gram_eq_mul_transpose (D : RMatrix V) : gram D = D * D.transpose := by
  ext i j
  simp [gram, Matrix.mul_apply]

def signed (T : Arcs V) : RMatrix V :=
  fun u v ↦ if u = v then 0 else if T u v = true then 1 else -1

def standardSign (n : ℕ) : RMatrix (Fin n) :=
  fun i j ↦ if i < j then -1 else if j < i then 1 else 0

def orderGrams : Set (RMatrix V) :=
  Set.range fun φ : V ≃ Fin (Fintype.card V) ↦
    fun u v ↦ gram (standardSign (Fintype.card V)) (φ u) (φ v)

theorem gram_signed_diag (T : Arcs V) (u : V) :
    gram (signed T) u u = (Fintype.card V : ℝ) - 1 := by
  have hc : ∀ x : V, signed T u x * signed T u x = 1 - (if x = u then 1 else 0) := by
    intro x
    by_cases h : x = u
    · simp [h,signed]
    · cases e : T u x <;> norm_num [signed, h, Ne.symm h, e]
  unfold gram
  simp_rw [hc]
  simp [Finset.sum_sub_distrib,nsmul_eq_mul]

theorem gram_signed_offDiag {T : Arcs V} (hT : IsTournament T) {u v : V} (hn : u ≠ v) :
    gram (signed T) u v = (Fintype.card V : ℝ) - 2 * (distance T u v : ℝ) := by
  have hc : ∀ x : V, signed T u x * signed T v x =
      1 - 2 * (sep (T u x) (T v x) : ℝ) -
        (if x = u then signed T u v else 0) + (if x = v then signed T u v else 0) := by
    intro x
    by_cases hu : x = u
    · subst x
      cases h : T u v <;> norm_num [signed,sep,hn,hT.1,hT.2 u v hn,h]
    · by_cases hv : x = v
      · subst x
        cases h : T u v <;> norm_num [signed,sep,hn,Ne.symm hn,hT.1,h]
      · cases h₁ : T u x <;> cases h₂ : T v x <;>
          norm_num [signed,sep,hu,hv,Ne.symm hu,Ne.symm hv,h₁,h₂]
  unfold gram distance
  simp_rw [hc]
  simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,nsmul_eq_mul,← Finset.mul_sum,Nat.cast_sum]

theorem signed_eq_standard {T : Arcs V} (hT : IsTournament T) (hL : IsTransitive T)
    (u v : V) :
    signed T u v =
      standardSign (Fintype.card V) (arrangement hT hL u) (arrangement hT hL v) := by
  by_cases hn : u = v
  · subst v
    simp [signed,standardSign]
  · have hArc : ∀ a b, T a b = true → arrangement hT hL b < arrangement hT hL a := by
      intro a b hab
      change (arrangement hT hL b).val < (arrangement hT hL a).val
      rw [arrangement_val,arrangement_val]
      have h := outdegree_eq_of_arc hL hab
      have hp := distance_pos_of_arc hT hab
      omega
    cases h : T u v with
    | false =>
        have hv : T v u = true := by simp [hT.2 u v hn,h]
        simp [signed,standardSign,hn,h,hArc v u hv]
    | true =>
        have hh := hArc u v h
        simp [signed,standardSign,hn,h, hh, not_lt_of_ge hh.le]

theorem gram_signed_mem_orderGrams {T : Arcs V} (hT : IsTournament T) (hL : IsTransitive T) :
    gram (signed T) ∈ (orderGrams : Set (RMatrix V)) := by
  refine ⟨arrangement hT hL, ?_⟩
  ext u v
  unfold gram
  simp_rw [signed_eq_standard hT hL]
  exact (Equiv.sum_comp (arrangement hT hL) (fun j ↦
    standardSign (Fintype.card V) (arrangement hT hL u) j *
      standardSign (Fintype.card V) (arrangement hT hL v) j)).symm

theorem gram_pivot_average {T : Arcs V} (hT : IsTournament T) (u v : V) :
    (∑ _p : V, gram (signed T) u v) ≤ ∑ p : V, gram (signed (pivot T p)) u v := by
  by_cases h : u = v
  · subst v
    simp only [gram_signed_diag]
    exact le_rfl
  · have ha : (∑ p, (distance (pivot T p) u v : ℝ)) ≤
        (Fintype.card V : ℝ) * (distance T u v : ℝ) := by
      simpa only [Nat.cast_sum,Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr (averaging_le hT u v)
    simp only [gram_signed_offDiag hT h, fun p ↦ gram_signed_offDiag (pivot_isTournament hT p) h,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
    nlinarith only [ha]

theorem gram_tournament_mem_belowHull {T : Arcs V} (hT : IsTournament T) :
    gram (signed T) ∈ BelowHull (orderGrams : Set (RMatrix V)) := by
  apply mem_belowHull_of_pivot_average (fun T => gram (signed T)) orderGrams
  · exact fun _ ht hl ↦ gram_signed_mem_orderGrams ht hl
  · exact fun _ ht u v ↦ gram_pivot_average ht u v
  · exact hT

end

end TournamentArrangement
