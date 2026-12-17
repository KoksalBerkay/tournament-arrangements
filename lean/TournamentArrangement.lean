import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TournamentArrangement

abbrev Arcs (V : Type*) := V → V → Bool

def IsTournament {V : Type*} (T : Arcs V) : Prop :=
  (∀ u, T u u = false) ∧ ∀ u v, u ≠ v → T v u = !(T u v)

def IsTransitive {V : Type*} (T : Arcs V) : Prop :=
  ∀ u v x, T u v = true → T v x = true → T u x = true

def mix (a b m : Bool) : Bool := if a = b then m else a

def pivot {V : Type*} (T : Arcs V) (p : V) : Arcs V :=
  fun a b => mix (T a p) (T b p) (T a b)

def sep (a b : Bool) : ℕ := if a = b then 0 else 1

def mark (a b : Bool) : ℕ := if a = true ∧ b = false then 1 else 0

section Pair

variable {V : Type*}

theorem pivot_isTournament {T : Arcs V} (hT : IsTournament T) (p : V) :
    IsTournament (pivot T p) := by
  constructor
  · intro x
    simp [pivot, mix, hT.1 x]
  · intro x y hne
    unfold pivot mix
    by_cases h : T x p = T y p
    · simp [h, hT.2 x y hne]
    · have h' : T y p ≠ T x p := Ne.symm h
      simp only [ite_eq_right h, ite_eq_right h']
      cases hx : T x p <;> cases hy : T y p <;> simp_all

theorem pivot_column (T : Arcs V) (p a : V) : pivot T p a p = T a p := by
  simp [pivot, mix]

theorem mark_opposites_zero (a b : Bool) : mark a b * mark b a = 0 := by
  cases a <;> cases b <;> simp [mark]

theorem sep_symm (a b : Bool) : sep a b = sep b a := by
  cases a <;> cases b <;> simp [sep]

theorem local_exchange (a b c d e : Bool) :
    sep (mix a e c) (mix b e d) + sep (mix c (!e) a) (mix d (!e) b) +
          2 * (mark a b * mark d c + mark b a * mark c d) =
      sep a b + sep c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp [sep, mix, mark]

theorem exchange {T : Arcs V} (hT : IsTournament T) (u v p x : V) :
    sep (pivot T p u x) (pivot T p v x) + sep (pivot T x u p) (pivot T x v p) +
          2 * (mark (T u p) (T v p) * mark (T v x) (T u x) +
            mark (T v p) (T u p) * mark (T u x) (T v x)) =
      sep (T u p) (T v p) + sep (T u x) (T v x) := by
  classical
  by_cases h : p = x
  · subst x
    simp [mark_opposites_zero, pivot_column]
  · simpa only [pivot, hT.2 x p (Ne.symm h)] using
      (local_exchange (T u p) (T v p) (T u x) (T v x) (T x p))

end Pair

section Finite

variable {V : Type*} [Fintype V]

def distance (T : Arcs V) (u v : V) : ℕ := ∑ x, sep (T u x) (T v x)

def forward (T : Arcs V) (u v : V) : ℕ := ∑ x, mark (T u x) (T v x)

theorem distance_symm (T : Arcs V) (u v : V) :
    distance T u v = distance T v u := by
  simp only [distance]
  exact Finset.sum_congr rfl (fun x _ ↦ sep_symm (T u x) (T v x))

theorem distance_self (T : Arcs V) (u : V) : distance T u u = 0 := by
  simp [distance, sep]

private theorem sum_prod (c d : V → ℕ) :
    (∑ p, ∑ x, c p * d x) = (∑ p, c p) * ∑ x, d x := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun p _ ↦ by rw [Finset.mul_sum])

private theorem sum_twice_const (s : V → ℕ) :
    (∑ p : V, ∑ x : V, (s p + s x)) = 2 * (Fintype.card V * ∑ x, s x) := by
  have ha : (∑ p, ∑ _x : V, s p) = Fintype.card V * ∑ p, s p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ ↦ by simp)
  have hb : (∑ _p : V, ∑ x, s x) = Fintype.card V * ∑ x, s x := by
    simp
  simp only [Finset.sum_add_distrib, ha, hb]
  omega

private theorem exchange_sum
    (b : V → V → ℕ) (c d s : V → ℕ)
    (h : ∀ p x, b p x + b x p + 2 * (c p * d x + d p * c x) = s p + s x) :
    (∑ p, ∑ x, b p x) + 2 * ((∑ p, c p) * ∑ x, d x) =
      Fintype.card V * ∑ x, s x := by
  have hmain :
      (∑ p, ∑ x, (b p x + b x p + 2 * (c p * d x + d p * c x))) =
        ∑ p, ∑ x, (s p + s x) :=
    Finset.sum_congr rfl (fun p _ ↦ Finset.sum_congr rfl (fun x _ ↦ h p x))
  have hswap :
      (∑ p, ∑ x, b x p) = ∑ p, ∑ x, b p x := by
    rw [Finset.sum_comm]
  have hc :
      (∑ p, ∑ x, 2 * (c p * d x + d p * c x)) =
        2 * ((∑ p, c p) * (∑ x, d x) + (∑ p, d p) * (∑ x, c x)) := by
    calc
      _ = 2 * (∑ p, ∑ x, (c p * d x + d p * c x)) := by simp only [Finset.mul_sum]
      _ = _ := by simp only [Finset.sum_add_distrib, sum_prod]
  have hcd : ((∑ p, d p) * (∑ x, c x)) = ((∑ p, c p) * (∑ x, d x)) := mul_comm _ _
  rw [sum_twice_const] at hmain
  simp only [Finset.sum_add_distrib, hswap] at hmain
  rw [hc, hcd] at hmain
  omega

theorem averaging_identity {T : Arcs V} (hT : IsTournament T) (u v : V) :
    (∑ p, distance (pivot T p) u v) + 2 * (forward T u v * forward T v u) =
      Fintype.card V * distance T u v := by
  exact exchange_sum
    (fun p x ↦ sep (pivot T p u x) (pivot T p v x))
    (fun x ↦ mark (T u x) (T v x)) (fun x ↦ mark (T v x) (T u x))
    (fun x ↦ sep (T u x) (T v x)) (exchange hT u v)

theorem averaging_le {T : Arcs V} (hT : IsTournament T) (u v : V) :
    (∑ p, distance (pivot T p) u v) ≤ Fintype.card V * distance T u v := by
  have h := averaging_identity hT u v
  omega

theorem forward_pos_of_mark {T : Arcs V} {u v x : V}
    (hx : mark (T u x) (T v x) = 1) : 0 < forward T u v := by
  classical
  have hle := Finset.single_le_sum
    (f := fun y : V ↦ mark (T u y) (T v y))
    (fun (y : V) (_ : y ∈ (Finset.univ : Finset V)) ↦ Nat.zero_le _) (Finset.mem_univ x)
  change mark (T u x) (T v x) ≤ forward T u v at hle
  rw [hx] at hle
  exact hle

theorem averaging_lt_of_triangle {T : Arcs V} (hT : IsTournament T)
    {u v x : V} (huv : T u v = true) (hvx : T v x = true) (hux : T u x = false) :
    (∑ p, distance (pivot T p) u v) < Fintype.card V * distance T u v := by
  have hc : 0 < forward T u v := forward_pos_of_mark (x := v) (by simp [mark, huv, hT.1])
  have hd : 0 < forward T v u := forward_pos_of_mark (x := x) (by simp [mark, hvx, hux])
  have h := averaging_identity hT u v
  have hm := Nat.mul_pos hc hd
  omega

end Finite

section Weighted

variable {V : Type*} [Fintype V]

noncomputable def value (w : V → V → ℝ) (T : Arcs V) : ℝ :=
  ∑ e : V × V, w e.1 e.2 * (distance T e.1 e.2 : ℝ)

private theorem value_sum_pivot (w : V → V → ℝ) (T : Arcs V) :
    (∑ p, value w (pivot T p)) =
      ∑ e : V × V, w e.1 e.2 * ∑ p, (distance (pivot T p) e.1 e.2 : ℝ) := by
  unfold value
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

private theorem value_mul_card (w : V → V → ℝ) (T : Arcs V) :
    (Fintype.card V : ℝ) * value w T =
      ∑ e : V × V, w e.1 e.2 * ((Fintype.card V : ℝ) * (distance T e.1 e.2 : ℝ)) := by
  simp only [value, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e _
  ring

theorem value_averaging_le {T : Arcs V} (hT : IsTournament T) (w : V → V → ℝ)
    (hw : ∀ u v, 0 ≤ w u v) :
    (∑ p, value w (pivot T p)) ≤ (Fintype.card V : ℝ) * value w T := by
  rw [value_sum_pivot, value_mul_card]
  refine Finset.sum_le_sum (fun e _ ↦ mul_le_mul_of_nonneg_left ?_ (hw e.1 e.2))
  simpa only [Nat.cast_sum, Nat.cast_mul] using
    (Nat.cast_le (α := ℝ)).mpr (averaging_le hT e.1 e.2)

theorem unit_value_averaging_lt_of_triangle {T : Arcs V} (hT : IsTournament T)
    {u v x : V} (huv : T u v = true) (hvx : T v x = true) (hux : T u x = false) :
    (∑ p, value (fun _ _ ↦ 1) (pivot T p)) <
      (Fintype.card V : ℝ) * value (fun _ _ ↦ 1) T := by
  rw [value_sum_pivot, value_mul_card]
  simp only [one_mul]
  refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨(u,v), Finset.mem_univ _, ?_⟩
  · simpa only [Nat.cast_sum, Nat.cast_mul] using
      (Nat.cast_le (α := ℝ)).mpr (averaging_le hT e.1 e.2)
  · simpa only [Nat.cast_sum, Nat.cast_mul] using
      (Nat.cast_lt (α := ℝ)).mpr (averaging_lt_of_triangle hT huv hvx hux)

theorem exists_transitive_tournament_le (T : Arcs V) (hT : IsTournament T)
    (w : V → V → ℝ) (hw : ∀ u v, 0 ≤ w u v) :
    ∃ L : Arcs V, IsTournament L ∧ IsTransitive L ∧ value w L ≤ value w T := by
  classical
  let ts : Finset (Arcs V) := Finset.univ.filter IsTournament
  have ht : T ∈ ts := by simp [ts, hT]
  obtain ⟨M, hm, hmin⟩ := Finset.exists_min_image ts (value w) ⟨T, ht⟩
  let optimal := ts.filter (fun U ↦ value w U = value w M)
  have hm' : M ∈ optimal := by simp [optimal, hm]
  obtain ⟨L, hl, hmin'⟩ :=
    Finset.exists_min_image optimal (value (fun _ _ ↦ 1)) ⟨M, hm'⟩
  have hl' : L ∈ ts ∧ value w L = value w M := Finset.mem_filter.mp hl
  have hL : IsTournament L := (Finset.mem_filter.mp hl'.1).2
  have hp : ∀ p, pivot L p ∈ ts := by
    intro p
    simpa [ts] using pivot_isTournament hL p
  have hp_le : ∀ p, value w L ≤ value w (pivot L p) := by
    intro p
    rw [hl'.2]
    exact hmin _ (hp p)
  have hp_eq : ∀ p, value w (pivot L p) = value w L := by
    intro p
    by_contra hne
    have hstrict : value w L < value w (pivot L p) := lt_of_le_of_ne (hp_le p) (Ne.symm hne)
    have hs : (∑ _q : V, value w L) < ∑ q, value w (pivot L q) :=
      Finset.sum_lt_sum (fun q _ ↦ hp_le q) ⟨p,Finset.mem_univ _,hstrict⟩
    have h' : (Fintype.card V : ℝ) * value w L < ∑ q, value w (pivot L q) := by
      simpa [nsmul_eq_mul] using hs
    exact not_lt_of_ge (value_averaging_le hL w hw) h'
  have hpo : ∀ p, pivot L p ∈ optimal := by
    intro p
    exact Finset.mem_filter.mpr ⟨hp p, (hp_eq p).trans hl'.2⟩
  refine ⟨L, hL, ?_, hl'.2.le.trans (hmin T ht)⟩
  intro u v x huv hvx
  by_contra hux
  have hux' : L u x = false := by cases h : L u x <;> simp_all
  have hs : (∑ _p : V, value (fun _ _ ↦ 1) L) ≤
      ∑ p, value (fun _ _ ↦ 1) (pivot L p) :=
    Finset.sum_le_sum (fun p _ ↦ hmin' _ (hpo p))
  have hs' : (Fintype.card V : ℝ) * value (fun _ _ ↦ 1) L ≤
      ∑ p, value (fun _ _ ↦ 1) (pivot L p) := by
    simpa [nsmul_eq_mul] using hs
  exact not_lt_of_ge hs' (unit_value_averaging_lt_of_triangle hL huv hvx hux')

end Weighted

section Layout

variable {V : Type*} [Fintype V]

def bit (a : Bool) : ℕ := if a = true then 1 else 0

def outdegree (T : Arcs V) (u : V) : ℕ := ∑ x, bit (T u x)

def gap (a b : ℕ) : ℕ := (a - b) + (b - a)

theorem sep_eq_mark_sum (a b : Bool) : sep a b = mark a b + mark b a := by
  cases a <;> cases b <;> simp [sep,mark]

theorem distance_eq_forward_add (T : Arcs V) (u v : V) :
    distance T u v = forward T u v + forward T v u := by
  simp only [distance, forward, sep_eq_mark_sum, Finset.sum_add_distrib]

theorem outdegree_lt_card {T : Arcs V} (hT : IsTournament T) (u : V) :
    outdegree T u < Fintype.card V := by
  have hh : (∑ x : V, bit (T u x)) < ∑ _x : V, (1 : ℕ) := by
    refine Finset.sum_lt_sum (fun x _ => ?_) ⟨u,Finset.mem_univ _,?_⟩
    · cases T u x <;> simp [bit]
    · simp [bit,hT.1]
  simpa [outdegree] using hh

theorem bit_eq_bit_add_sep (a b : Bool) (h : b = true → a = true) :
    bit a = bit b + sep a b := by
  cases a <;> cases b <;> simp_all [bit,sep]

theorem outdegree_eq_of_arc {T : Arcs V} (hL : IsTransitive T)
    {u v : V} (huv : T u v = true) :
    outdegree T u = outdegree T v + distance T u v := by
  rw [outdegree, outdegree, distance, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => bit_eq_bit_add_sep (T u x) (T v x) (hL u v x huv))

theorem distance_pos_of_arc {T : Arcs V} (hT : IsTournament T)
    {u v : V} (huv : T u v = true) : 0 < distance T u v := by
  have hv : 0 < forward T u v := forward_pos_of_mark (x := v) (by simp [mark,huv,hT.1])
  rw [distance_eq_forward_add]
  omega

theorem outdegree_injective {T : Arcs V} (hT : IsTournament T) (hL : IsTransitive T) :
    Function.Injective (outdegree T) := by
  intro u v he
  by_contra hn
  cases hu : T u v with
  | false =>
      have hv : T v u = true := by simp [hT.2 u v hn,hu]
      have hp := distance_pos_of_arc hT hv
      have hh := outdegree_eq_of_arc hL hv
      omega
  | true =>
      have hp := distance_pos_of_arc hT hu
      have hh := outdegree_eq_of_arc hL hu
      omega

theorem distance_eq_gap_of_transitive {T : Arcs V} (hT : IsTournament T) (hL : IsTransitive T)
    (u v : V) : distance T u v = gap (outdegree T u) (outdegree T v) := by
  by_cases hn : u = v
  · subst v
    simp [distance_self,gap]
  · cases hu : T u v with
    | false =>
        have hv : T v u = true := by simp [hT.2 u v hn,hu]
        have hh := outdegree_eq_of_arc hL hv
        rw [distance_symm T u v]
        unfold gap
        omega
    | true =>
        have hh := outdegree_eq_of_arc hL hu
        unfold gap
        omega

noncomputable def arrangement {T : Arcs V} (hT : IsTournament T) (hL : IsTransitive T) :
    V ≃ Fin (Fintype.card V) :=
  Equiv.ofBijective (fun u ↦ ⟨outdegree T u, outdegree_lt_card hT u⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun u v h ↦ outdegree_injective hT hL (congrArg Fin.val h), by simp⟩)

theorem arrangement_val {T : Arcs V} (hT : IsTournament T) (hL : IsTransitive T) (u : V) :
    (arrangement hT hL u).val = outdegree T u := rfl

theorem distance_eq_arrangement {T : Arcs V} (hT : IsTournament T) (hL : IsTransitive T)
    (u v : V) :
    distance T u v = gap (arrangement hT hL u).val (arrangement hT hL v).val := by
  simp only [arrangement_val, distance_eq_gap_of_transitive hT hL]

def numTwoStep (T : Arcs V) (u v : V) : ℕ :=
  ∑ x, if T u x = true ∧ T x v = true then 1 else 0

private theorem forward_eq_twoStep_add {T : Arcs V} (hT : IsTournament T)
    (u v : V) : forward T u v = numTwoStep T u v + bit (T u v) := by
  classical
  rw [forward,numTwoStep]
  have h : ∀ x : V, mark (T u x) (T v x) =
      (if T u x = true ∧ T x v = true then (1:ℕ) else 0) +
      (if x = v then bit (T u v) else 0) := by
    intro x
    by_cases hx : x = v
    · subst x
      simp [mark, hT.1, bit]
    · rw [ite_eq_right hx,hT.2 x v hx]
      cases T u x <;> cases T x v <;> simp [mark]
  calc
    (∑ x, mark (T u x) (T v x)) =
        ∑ x, ((if T u x = true ∧ T x v = true then (1:ℕ) else 0) +
          (if x = v then bit (T u v) else 0)) := Finset.sum_congr rfl (fun x _ ↦ h x)
    _ = _ := by simp [Finset.sum_add_distrib]

theorem distance_eq_one_add_twoStep {T : Arcs V} (hT : IsTournament T)
    {u v : V} (hn : u ≠ v) :
    distance T u v = 1 + numTwoStep T u v + numTwoStep T v u := by
  have hb : bit (T u v) + bit (T v u) = 1 := by
    rw [hT.2 u v hn]
    cases T u v <;> simp [bit]
  rw [distance_eq_forward_add, forward_eq_twoStep_add hT, forward_eq_twoStep_add hT]
  omega

noncomputable def layoutCost (w : V → V → ℝ) (φ : V ≃ Fin (Fintype.card V)) : ℝ :=
  ∑ e : V × V, w e.1 e.2 * (gap (φ e.1).val (φ e.2).val : ℝ)

theorem layoutCost_arrangement {T : Arcs V} (hT : IsTournament T) (hL : IsTransitive T)
    (w : V → V → ℝ) : layoutCost w (arrangement hT hL) = value w T := by
  unfold layoutCost value
  exact Finset.sum_congr rfl (fun e _ ↦ by rw [← distance_eq_arrangement hT hL])

/-- Every input tournament can be replaced by a linear arrangement of no larger weighted cost. -/
theorem exists_linear_arrangement_le (T : Arcs V) (hT : IsTournament T)
    (w : V → V → ℝ) (hw : ∀ u v, 0 ≤ w u v) :
    ∃ φ : V ≃ Fin (Fintype.card V), layoutCost w φ ≤ value w T := by
  obtain ⟨L,hLt,hL,hcost⟩ := exists_transitive_tournament_le T hT w hw
  exact ⟨arrangement hLt hL, (layoutCost_arrangement hLt hL w).le.trans hcost⟩

def fromArrangement (φ : V ≃ Fin (Fintype.card V)) : Arcs V :=
  fun u v ↦ decide (φ v < φ u)

theorem fromArrangement_isTournament (φ : V ≃ Fin (Fintype.card V)) :
    IsTournament (fromArrangement φ) := by
  constructor
  · intro u
    simp [fromArrangement]
  · intro u v hn
    have hne : φ u ≠ φ v := fun h ↦ hn (φ.injective h)
    rcases lt_or_gt_of_ne hne with h | h <;> simp [fromArrangement,h,not_lt_of_ge h.le]

theorem fromArrangement_isTransitive (φ : V ≃ Fin (Fintype.card V)) :
    IsTransitive (fromArrangement φ) := by
  intro u v x h₁ h₂
  simp only [fromArrangement,decide_eq_true_eq] at h₁ h₂ ⊢
  exact h₂.trans h₁

theorem outdegree_fromArrangement (φ : V ≃ Fin (Fintype.card V)) (u : V) :
    outdegree (fromArrangement φ) u = (φ u).val := by
  classical
  calc
    outdegree (fromArrangement φ) u =
        ∑ x : V, (if φ x < φ u then (1:ℕ) else 0) := by
          simp [outdegree, fromArrangement, bit]
    _ = ∑ j : Fin (Fintype.card V), (if j < φ u then (1:ℕ) else 0) :=
      Equiv.sum_comp φ (fun j ↦ if j < φ u then (1:ℕ) else 0)
    _ = (Finset.Iio (φ u)).card := by
      rw [Finset.sum_boole]
      exact congrArg Finset.card (by ext j; simp)
    _ = (φ u).val := Fin.card_Iio _

theorem value_fromArrangement (w : V → V → ℝ) (φ : V ≃ Fin (Fintype.card V)) :
    value w (fromArrangement φ) = layoutCost w φ := by
  simp only [value,layoutCost, distance_eq_gap_of_transitive (fromArrangement_isTournament φ)
    (fromArrangement_isTransitive φ), outdegree_fromArrangement]

/-- The nonnegative weighted decision problems have identical answers at every real threshold. -/
theorem tournament_linear_threshold_equivalence
    (w : V → V → ℝ) (hw : ∀ u v, 0 ≤ w u v) (k : ℝ) :
    (∃ T : Arcs V, IsTournament T ∧ value w T ≤ k) ↔
      (∃ φ : V ≃ Fin (Fintype.card V), layoutCost w φ ≤ k) := by
  constructor
  · rintro ⟨T,ht,hk⟩
    obtain ⟨φ,hφ⟩ := exists_linear_arrangement_le T ht w hw
    exact ⟨φ,hφ.trans hk⟩
  · rintro ⟨φ,hφ⟩
    exact ⟨fromArrangement φ, fromArrangement_isTournament φ,
      (value_fromArrangement w φ).le.trans hφ⟩

end Layout

end TournamentArrangement
