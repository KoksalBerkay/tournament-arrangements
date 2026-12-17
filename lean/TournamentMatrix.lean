import TournamentGram

open scoped BigOperators

namespace TournamentArrangement

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def Admissible (D : RMatrix V) : Prop :=
  (∀ u, D u u = 0) ∧ (∀ u v, D v u = - D u v) ∧
    ∀ u v, -1 ≤ D u v ∧ D u v ≤ 1

def Bad (D : RMatrix V) (u v : V) : Prop :=
  u ≠ v ∧ D u v ≠ 1 ∧ D u v ≠ -1

def badEdges (D : RMatrix V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun e ↦ Bad D e.1 e.2)

omit [DecidableEq V] in
theorem mem_badEdges {D : RMatrix V} {u v : V} :
    (u,v) ∈ badEdges D ↔ Bad D u v := by
  classical
  simp [badEdges]

def replaceEdge (D : RMatrix V) (a b : V) (t : ℝ) : RMatrix V :=
  fun i j ↦ if i = a ∧ j = b then t else if i = b ∧ j = a then -t else D i j

omit [Fintype V] in
theorem admissible_replaceEdge {D : RMatrix V} (hD : Admissible D) {a b : V}
    (hab : a ≠ b) {t : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) :
    Admissible (replaceEdge D a b t) := by
  refine ⟨?_,?_,?_⟩
  · intro u
    have h₁ : ¬ (u = a ∧ u = b) := fun h ↦ hab (h.1.symm.trans h.2)
    have h₂ : ¬ (u = b ∧ u = a) := fun h ↦ hab (h.2.symm.trans h.1)
    simp [replaceEdge,h₁,h₂,hD.1]
  · intro u v
    by_cases h₁ : u = a ∧ v = b
    · obtain ⟨rfl,rfl⟩ := h₁
      simp [replaceEdge,hab,Ne.symm hab]
    · by_cases h₂ : u = b ∧ v = a
      · obtain ⟨rfl,rfl⟩ := h₂
        simp [replaceEdge,hab,Ne.symm hab]
      · have h₃ : ¬ (v = a ∧ u = b) := fun h ↦ h₂ h.symm
        have h₄ : ¬ (v = b ∧ u = a) := fun h ↦ h₁ h.symm
        simpa only [replaceEdge,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,ite_eq_right h₄] using hD.2.1 u v
  · intro u v
    by_cases h₁ : u = a ∧ v = b
    · simpa [replaceEdge,h₁] using ht
    · by_cases h₂ : u = b ∧ v = a
      · simpa only [replaceEdge,ite_eq_right h₁,ite_eq_left h₂] using
          (show -1 ≤ -t ∧ -t ≤ 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      · simpa [replaceEdge,h₁,h₂] using hD.2.2 u v

private theorem badEdges_replace_subset {D : RMatrix V} {a b : V} {t : ℝ}
    (ht : t = 1 ∨ t = -1) : badEdges (replaceEdge D a b t) ⊆ badEdges D := by
  rintro ⟨u,v⟩ he
  have he' := mem_badEdges.mp he
  by_cases h₁ : u = a ∧ v = b
  · rcases ht with rfl | rfl
    · exact (he'.2.1 (ite_eq_left h₁)).elim
    · exact (he'.2.2 (ite_eq_left h₁)).elim
  · by_cases h₂ : u = b ∧ v = a
    · rcases ht with rfl | rfl
      · exact (he'.2.2 (by simp only [replaceEdge,ite_eq_right h₁,ite_eq_left h₂])).elim
      · exact (he'.2.1 (by simp only [replaceEdge,ite_eq_right h₁,ite_eq_left h₂,neg_neg])).elim
    · exact mem_badEdges.mpr (by simpa only [Bad,replaceEdge,ite_eq_right h₁,ite_eq_right h₂] using he')

theorem badEdges_replace_lt {D : RMatrix V} {a b : V}
    (hbad : Bad D a b) {t : ℝ} (ht : t = 1 ∨ t = -1) :
    (badEdges (replaceEdge D a b t)).card < (badEdges D).card := by
  apply Finset.card_lt_card
  have hsub := badEdges_replace_subset (D := D) (a := a) (b := b) ht
  refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨(a,b), mem_badEdges.mpr hbad, ?_⟩
  intro hx
  have h := mem_badEdges.mp hx
  rcases ht with rfl | rfl <;> simp [Bad,replaceEdge] at h

private def replaceValue (x : V → ℝ) (a : V) (t : ℝ) : V → ℝ :=
  fun u ↦ if u = a then t else x u

omit [Fintype V] in
private theorem replaceValue_product_le (x : V → ℝ) (a : V) (u v : V)
    {t r s : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ 1-t) (h : x a = t*r + (1-t)*s) :
    x u * x v ≤
      t * (replaceValue x a r u * replaceValue x a r v) +
      (1-t) * (replaceValue x a s u * replaceValue x a s v) := by
  by_cases hu : u = a
  · subst u
    by_cases hv : v = a
    · subst v
      simp only [replaceValue, eq_self, ite_true]
      rw [h]
      nlinarith [mul_nonneg (mul_nonneg ht ht') (sq_nonneg (r-s))]
    · simp [replaceValue,hv,h]
      ring_nf; exact le_rfl
  · by_cases hv : v = a
    · subst v
      simp [replaceValue,hu,h]
      ring_nf; exact le_rfl
    · simp [replaceValue,hu,hv]
      ring_nf; exact le_rfl

theorem gram_replaceEdge_le {D : RMatrix V} (hD : Admissible D) {a b : V} (hab : a ≠ b)
    (u v : V) :
    gram D u v ≤ ((D a b + 1)/2) * gram (replaceEdge D a b 1) u v +
      (1 - (D a b + 1)/2) * gram (replaceEdge D a b (-1)) u v := by
  let t := (D a b + 1)/2
  have ht : 0 ≤ t := by dsimp [t]; linarith [(hD.2.2 a b).1]
  have ht' : 0 ≤ 1-t := by dsimp [t]; linarith [(hD.2.2 a b).2]
  have hx : D b a = t*(-1) + (1-t)*1 := by rw [hD.2.1 a b]; dsimp [t]; ring
  have hy : D a b = t*1 + (1-t)*(-1) := by dsimp [t]; ring
  have hcolA : ∀ i r, replaceEdge D a b r i a = replaceValue (fun i ↦ D i a) b (-r) i := by
    intro i r
    simp [replaceEdge,replaceValue,hab]
  have hcolB : ∀ i r, replaceEdge D a b r i b = replaceValue (fun i ↦ D i b) a r i := by
    intro i r
    simp [replaceEdge,replaceValue,Ne.symm hab]
  change (∑ x, D u x * D v x) ≤
    t * (∑ x, replaceEdge D a b 1 u x * replaceEdge D a b 1 v x) +
      (1-t) * (∑ x, replaceEdge D a b (-1) u x * replaceEdge D a b (-1) v x)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun x _ ↦ ?_)
  by_cases h₁ : x = a
  · subst x
    simp only [hcolA,neg_neg]
    exact replaceValue_product_le (fun i ↦ D i a) b u v ht ht' hx
  · by_cases h₂ : x = b
    · subst x
      simp only [hcolB]
      exact replaceValue_product_le (fun i ↦ D i b) a u v ht ht' hy
    · simp [replaceEdge,h₁,h₂]
      ring_nf; exact le_rfl

omit [Fintype V] in
theorem eq_signed_of_no_bad {D : RMatrix V} (hD : Admissible D)
    (hn : ∀ u v, ¬ Bad D u v) : ∃ T : Arcs V, IsTournament T ∧ D = signed T := by
  classical
  let T : Arcs V := fun u v ↦ decide (D u v = 1)
  have he : ∀ u v, u ≠ v → D u v = 1 ∨ D u v = -1 := by
    intro u v hne
    by_contra hb
    exact hn u v ⟨hne, fun h ↦ hb (Or.inl h), fun h ↦ hb (Or.inr h)⟩
  refine ⟨T, ⟨?_,?_⟩, ?_⟩
  · intro u
    simp [T,hD.1]
  · intro u v hne
    rcases he u v hne with h | h <;> norm_num [T,hD.2.1 u v,h]
  · ext u v
    by_cases hne : u = v
    · subst v
      simp [signed,hD.1]
    · rcases he u v hne with h | h <;> norm_num [signed,T,hne,h]

/-- Every admissible skew matrix has its Gram matrix dominated by a convex mixture of order Grams. -/
theorem gram_admissible_mem_belowHull {D : RMatrix V} (hD : Admissible D) :
    gram D ∈ BelowHull (orderGrams : Set (RMatrix V)) := by
  classical
  have aux : ∀ (k : ℕ) (D : RMatrix V), (badEdges D).card = k → Admissible D →
      gram D ∈ BelowHull (orderGrams : Set (RMatrix V)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro D hk hd
      by_cases hP : (badEdges D).Nonempty
      · obtain ⟨⟨a,b⟩, hab'⟩ := hP
        have hb := mem_badEdges.mp hab'
        have ht : ((0:ℝ) ≤ (D a b + 1)/2) := by linarith [(hd.2.2 a b).1]
        have ht' : ((0:ℝ) ≤ 1-(D a b + 1)/2) := by linarith [(hd.2.2 a b).2]
        have hp : gram (replaceEdge D a b 1) ∈ BelowHull orderGrams :=
          ih _ ((badEdges_replace_lt hb (Or.inl rfl)).trans_eq hk) _ rfl
            (admissible_replaceEdge hd hb.1 (by norm_num))
        have hm : gram (replaceEdge D a b (-1)) ∈ BelowHull orderGrams :=
          ih _ ((badEdges_replace_lt hb (Or.inr rfl)).trans_eq hk) _ rfl
            (admissible_replaceEdge hd hb.1 (by norm_num))
        refine BelowHull.downward ((BelowHull.convex orderGrams) hp hm ht ht' ?_)
          (fun u v ↦ gram_replaceEdge_le hd hb.1 u v)
        ring
      · obtain ⟨T,hT,h⟩ := eq_signed_of_no_bad hd
          (fun u v hp ↦ hP ⟨(u,v),mem_badEdges.mpr hp⟩)
        rw [h]
        exact gram_tournament_mem_belowHull hT
  exact aux _ _ rfl hD

/-- Algorithmica Conjecture 6.4 in its original form (conjugation is relabeling indices). -/
theorem conjecture_6_4 {n : ℕ} (D : RMatrix (Fin n)) (hskew : D.transpose = -D)
    (hb : ∀ i j, -1 ≤ D i j ∧ D i j ≤ 1) :
    ∃ F : RMatrix (Fin n), (∀ i j, 0 ≤ F i j) ∧ D * D.transpose + F ∈ convexHull ℝ
      (Set.range fun φ : Equiv.Perm (Fin n) ↦
        fun i j ↦ (standardSign n * (standardSign n).transpose) (φ i) (φ j)) := by
  have hs : ∀ i j, D j i = -D i j := fun i j ↦ congrFun (congrFun hskew i) j
  have hd : Admissible D := ⟨fun i ↦ by linarith [hs i i],hs,hb⟩
  obtain ⟨Y,hy,hdy⟩ := gram_admissible_mem_belowHull hd
  let Z : RMatrix (Fin n) := Y
  refine ⟨Z - gram D, fun i j ↦ sub_nonneg.mpr (hdy i j), ?_⟩
  have he : D * D.transpose + (Z - gram D) = Z := by
    rw [← gram_eq_mul_transpose]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply]
    ring
  rw [he]
  let B (m : ℕ) : Set (Fin n → Fin n → ℝ) := Set.range fun φ : Fin n ≃ Fin m ↦
    fun i j ↦ (standardSign m * (standardSign m).transpose) (φ i) (φ j)
  have hyB : Z ∈ convexHull ℝ (B (Fintype.card (Fin n))) := by
    simpa only [Z, orderGrams, B, gram_eq_mul_transpose] using! hy
  rw [Fintype.card_fin] at hyB
  exact hyB

def permutationMatrix {n : ℕ} (φ : Equiv.Perm (Fin n)) : RMatrix (Fin n) :=
  fun i j ↦ if j = φ i then 1 else 0

theorem permutation_mul_entry {n : ℕ} (φ : Equiv.Perm (Fin n))
    (B : RMatrix (Fin n)) (i j : Fin n) :
    (permutationMatrix φ * B) i j = B (φ i) j := by
  simp [permutationMatrix,Matrix.mul_apply,ite_mul]

theorem permutation_conjugation_entry {n : ℕ} (φ : Equiv.Perm (Fin n))
    (B : RMatrix (Fin n)) (i j : Fin n) :
    (permutationMatrix φ * B * (permutationMatrix φ).transpose) i j = B (φ i) (φ j) := by
  simp [Matrix.mul_apply, permutationMatrix, mul_ite]

/-- The matrix result with literal permutation-matrix conjugation. -/
theorem algorithmica_conjecture_6_4 {n : ℕ} (D : RMatrix (Fin n))
    (hskew : D.transpose = -D) (hb : ∀ i j, -1 ≤ D i j ∧ D i j ≤ 1) :
    ∃ F : RMatrix (Fin n), (∀ i j, 0 ≤ F i j) ∧ D * D.transpose + F ∈ convexHull ℝ
      (Set.range fun φ : Equiv.Perm (Fin n) ↦
        permutationMatrix φ * (standardSign n * (standardSign n).transpose) *
          (permutationMatrix φ).transpose) := by
  have hr : (fun φ : Equiv.Perm (Fin n) ↦
        permutationMatrix φ * (standardSign n * (standardSign n).transpose) *
          (permutationMatrix φ).transpose) =
      fun φ i j ↦ (standardSign n * (standardSign n).transpose) (φ i) (φ j) := by
    funext φ i j
    exact permutation_conjugation_entry φ _ i j
  rw [hr]
  exact conjecture_6_4 D hskew hb

end

end TournamentArrangement
