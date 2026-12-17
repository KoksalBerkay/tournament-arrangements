import TournamentArrangement
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace TournamentArrangement

section Cycles

variable {V : Type*}

def triangle (T : Arcs V) (u v x : V) : ℕ :=
  if T u v = true ∧ T v x = true ∧ T x u = true then 1 else 0

def Active (T : Arcs V) (p : V) : Prop :=
  ∃ u v, T p u = true ∧ T u v = true ∧ T v p = true

theorem pivot_triangle_le (T : Arcs V) (p u v x : V) :
    triangle (pivot T p) u v x ≤ triangle T u v x := by
  cases h₁ : T u p <;> cases h₂ : T v p <;> cases h₃ : T x p <;>
    simp [triangle,pivot,mix,h₁,h₂,h₃]

theorem inactive_pivot_eq {T : Arcs V} (hT : IsTournament T) {p : V}
    (hn : ¬ Active T p) : pivot T p = T := by
  have hf : ∀ u v, T u p = true → T v p = false → T u v = true := by
    intro u v hu hv
    by_cases h : v = p
    · simpa [h] using hu
    · have hpu : T p v = true := by simp [hT.2 v p h,hv]
      have hne : u ≠ v := by
        intro e
        subst v
        rw [hu] at hv
        contradiction
      cases huv : T u v with
      | true => rfl
      | false =>
        exfalso
        have hvu : T v u = true := by simp [hT.2 u v hne,huv]
        exact hn ⟨v,u,hpu,hvu,hu⟩
  funext u v
  cases hu : T u p <;> cases hv : T v p
  · simp [pivot,mix,hu,hv]
  · have hne : v ≠ u := by
      intro e
      subst v
      rw [hu] at hv
      contradiction
    simp [pivot,mix,hu,hv,hT.2 v u hne,hf v u hv hu]
  · simp [pivot,mix,hu,hv,hf u v hu hv]
  · simp [pivot,mix,hu,hv]

theorem transitive_of_no_active {T : Arcs V} (hT : IsTournament T)
    (hn : ∀ p : V, ¬ Active T p) : IsTransitive T := by
  intro u v x huv hvx
  have huv' : u ≠ v := by
    intro e
    subst v
    rw [hT.1] at huv
    contradiction
  have hux : u ≠ x := by
    intro e
    subst x
    simp [hT.2 u v huv',huv] at hvx
  cases h : T u x with
  | true => rfl
  | false =>
    exfalso
    exact hn u ⟨v,x,huv,hvx,by simp [hT.2 u x hux,h]⟩

end Cycles

section ConvexPivot

variable {V : Type*} [Fintype V]

def triangleCount (T : Arcs V) : ℕ :=
  ∑ abc : V × V × V, triangle T abc.1 abc.2.1 abc.2.2

theorem active_pivot_count_lt {T : Arcs V} (hT : IsTournament T) {p : V}
    (hp : Active T p) : triangleCount (pivot T p) < triangleCount T := by
  obtain ⟨u,v,hpu,huv,hvp⟩ := hp
  have hn : p ≠ u := by
    intro e
    subst u
    rw [hT.1] at hpu
    contradiction
  have hup : T u p = false := by simp [hT.2 p u hn,hpu]
  have hno : pivot T p u v = false := by simp [pivot,mix,hup,hvp]
  unfold triangleCount
  refine Finset.sum_lt_sum (fun abc _ ↦ pivot_triangle_le T p abc.1 abc.2.1 abc.2.2)
    ⟨(p,u,v), Finset.mem_univ _, ?_⟩
  simp [triangle,hpu,huv,hvp,hno]

noncomputable def activePivots (T : Arcs V) : Finset V := by
  classical
  exact Finset.univ.filter (Active T)

theorem mem_activePivots {T : Arcs V} {p : V} :
    p ∈ activePivots T ↔ Active T p := by
  classical
  simp [activePivots]

def BelowHull (S : Set (V → V → ℝ)) : Set (V → V → ℝ) :=
  {X | ∃ Y ∈ convexHull ℝ S, X ≤ Y}

omit [Fintype V] in
theorem BelowHull.downward {S : Set (V → V → ℝ)} {X Y : V → V → ℝ}
    (hy : Y ∈ BelowHull S) (hxy : X ≤ Y) : X ∈ BelowHull S := by
  obtain ⟨Z,hz,hyz⟩ := hy
  exact ⟨Z,hz,hxy.trans hyz⟩

omit [Fintype V] in
theorem BelowHull.of_mem {S : Set (V → V → ℝ)} {X : V → V → ℝ}
    (hx : X ∈ S) : X ∈ BelowHull S :=
  ⟨X,subset_convexHull ℝ S hx,le_rfl⟩

omit [Fintype V] in
theorem BelowHull.convex (S : Set (V → V → ℝ)) : Convex ℝ (BelowHull S) := by
  intro X hx Y hy a b ha hb hab
  obtain ⟨X',hx',hxle⟩ := hx
  obtain ⟨Y',hy',hyle⟩ := hy
  refine ⟨a • X' + b • Y', convex_convexHull ℝ S hx' hy' ha hb hab, ?_⟩
  intro u v
  exact add_le_add (mul_le_mul_of_nonneg_left (hxle u v) ha)
    (mul_le_mul_of_nonneg_left (hyle u v) hb)

private theorem active_averaging {T : Arcs V} (hT : IsTournament T)
    (a : Arcs V → ℝ) (ha : (∑ _p : V, a T) ≤ ∑ p : V, a (pivot T p)) :
    ((activePivots T).card : ℝ) * a T ≤ ∑ p ∈ activePivots T, a (pivot T p) := by
  classical
  let P := activePivots T
  have hd : (∑ p ∈ P, (a T - a (pivot T p))) = ∑ p : V, (a T - a (pivot T p)) := by
    refine Finset.sum_subset (Finset.subset_univ P) (fun p _ hnone ↦ ?_)
    rw [inactive_pivot_eq hT (fun h ↦ hnone (mem_activePivots.mpr h)), sub_self]
  have hnonpos : (∑ p ∈ P, (a T - a (pivot T p))) ≤ 0 := by
    rw [hd,Finset.sum_sub_distrib]
    exact sub_nonpos.mpr ha
  simpa only [Finset.sum_sub_distrib, Finset.sum_const,nsmul_eq_mul,sub_nonpos] using hnonpos

/-- A pointwise pivot average can be iterated all the way to a convex mixture of linear orders. -/
theorem mem_belowHull_of_pivot_average
    (m : Arcs V → V → V → ℝ) (S : Set (V → V → ℝ))
    (hbase : ∀ T : Arcs V, IsTournament T → IsTransitive T → m T ∈ S)
    (haverage : ∀ (T : Arcs V), IsTournament T → ∀ u v,
      (∑ _p : V, m T u v) ≤ ∑ p : V, m (pivot T p) u v)
    {T : Arcs V} (hT : IsTournament T) : m T ∈ BelowHull S := by
  classical
  have hAll : ∀ (k : ℕ) (Q : Arcs V), triangleCount Q = k → IsTournament Q → m Q ∈ BelowHull S := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro Q hQk hQ
      let P := activePivots Q
      by_cases hP : P.Nonempty
      · have hpos : (0 : ℝ) < P.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hP)
        let B : V → V → ℝ := ∑ p ∈ P, ((P.card : ℝ)⁻¹) • m (pivot Q p)
        have hB : B ∈ BelowHull S := by
          apply (BelowHull.convex S).sum_mem
          · exact fun _ _ ↦ inv_nonneg.mpr hpos.le
          · simp [nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hpos)]
          · intro p hp
            have hlt : triangleCount (pivot Q p) < k := by
              rw [← hQk]
              exact active_pivot_count_lt hQ (mem_activePivots.mp hp)
            exact ih _ hlt _ rfl (pivot_isTournament hQ p)
        refine BelowHull.downward hB (fun u v ↦ ?_)
        have hs := active_averaging hQ (fun A ↦ m A u v) (haverage Q hQ u v)
        change m Q u v ≤ B u v
        simp only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [mul_comm, ← div_eq_mul_inv]
        exact (le_div_iff₀ hpos).mpr (by simpa [P,mul_comm] using hs)
      · refine BelowHull.of_mem (hbase Q hQ (transitive_of_no_active hQ ?_))
        exact fun p hp ↦ hP ⟨p,mem_activePivots.mpr hp⟩
  exact hAll _ _ rfl hT

end ConvexPivot

end TournamentArrangement
