import UnbalancedHaarWavelet.Basic
import LaminarFamiliesMaximalBinaryTrees
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import UnbalancedHaarWavelet.GridDefinition
import UnbalancedHaarWavelet.HaarWaveletsDefinition

/-!
Support geometry for Haar branches and the induced binary-grid structure.

This file shows how branch supports behave globally: they are laminar, can be
organized by deepness, and recover a canonical binary-grid structure used by
later martingale and basis arguments.
-/
set_option linter.style.header false
set_option linter.style.openClassical false

namespace UnbalancedHaarWavelet

variable {α : Type*} [MeasurableSpace α]

open scoped Classical

/-- The set-theoretic support associated with a branch, i.e. the union of all grid cells
appearing in its two sides. -/
noncomputable def haarBranchSupport [DecidableEq (Set α)]
    (p : Finset (Set α) × Finset (Set α)) : Set α :=
  UnbalancedHaarWavelet.branchSupport (Combinatorial_Support p)

omit [MeasurableSpace α] in
/-- Monotonicity of `haarBranchSupport` with respect to inclusion of combinatorial supports. -/
lemma haarBranchSupport_subset_of_combinatorial_subset
    [DecidableEq (Set α)]
    {p q : Finset (Set α) × Finset (Set α)}
    (hpq : Combinatorial_Support p ⊆ Combinatorial_Support q) :
    haarBranchSupport p ⊆ haarBranchSupport q := by
  simpa [haarBranchSupport] using branchSupport_mono hpq

/-- If two combinatorial supports are disjoint at one partition level, then their induced
set-theoretic Haar supports are disjoint as well. -/
lemma haarBranchSupport_disjoint_of_combinatorial_disjoint
    (G : Grid (α := α)) [DecidableEq (Set α)]
    {n : ℕ} {p q : Finset (Set α) × Finset (Set α)}
    (hp_part : ∀ s, s ∈ Combinatorial_Support p → s ∈ G.grid.partitions (n + 1))
    (hq_part : ∀ s, s ∈ Combinatorial_Support q → s ∈ G.grid.partitions (n + 1))
    (hpq : Disjoint (Combinatorial_Support p) (Combinatorial_Support q)) :
    Disjoint (haarBranchSupport p) (haarBranchSupport q) := by
  simpa [haarBranchSupport] using
    disjoint_branchSupport_of_finset_disjoint
      G n (Combinatorial_Support p) (Combinatorial_Support q) hp_part hq_part hpq

/-- Positive measure of the support of a branch. -/
lemma measure_haarBranchSupport_pos
    (G : Grid (α := α)) [DecidableEq (Set α)]
    {n : ℕ} {T : BinaryTreeWithRootandTops (Set α)}
    {p : Finset (Set α) × Finset (Set α)}
    (hp : p ∈ T.Branches)
    (hp_part : ∀ s, s ∈ Combinatorial_Support p → s ∈ G.grid.partitions (n + 1)) :
    0 < G.μ (haarBranchSupport p) := by
  classical
  have hp_nonempty : (Combinatorial_Support p).Nonempty := by
    obtain ⟨s, hs⟩ := (T.NonemptyPairs p hp).1
    exact ⟨s, by
      dsimp [Combinatorial_Support]
      exact Finset.mem_union_left p.2 hs⟩
  simpa [haarBranchSupport] using
    measure_branchSupport_pos_of_nonempty G (Combinatorial_Support p)
      (by
        intro s hs
        exact G.positive_measure (n + 1) s (hp_part s hs))
      hp_nonempty

/-- The support of a branch in the binary refinement tree of a grid cell is contained in
that grid cell. -/
lemma HaarSystem.haarBranchSupport_subset_cell
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {n : ℕ} {Q : Set α} {hQ : Q ∈ G.grid.partitions n}
    {hsplit : 2 ≤ (G.childrenFinset n Q).card}
    (p : {r : Finset (Set α) × Finset (Set α) //
      r ∈ (H.binaryRefinement.tree n Q hQ hsplit).Branches}) :
    haarBranchSupport p.1 ⊆ Q := by
  classical
  let T := H.binaryRefinement.tree n Q hQ hsplit
  have hp_childs : p.1.1 ⊆ T.Childs ∧ p.1.2 ⊆ T.Childs :=
    T.TreeStructureChilds p.1 p.2
  intro x hx
  rcases (by simpa [haarBranchSupport, branchSupport, Combinatorial_Support] using hx)
    with ⟨s, hs, hxs⟩
  have hs_childs : s ∈ T.Childs := by
    rcases hs with hs1 | hs2
    · exact hp_childs.1 hs1
    · exact hp_childs.2 hs2
  have hs_child : s ∈ G.children n Q :=
    (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1 hs_childs
  exact hs_child.2 hxs

/-- Branches attached to disjoint ambient grid cells have disjoint set-theoretic supports. -/
lemma HaarSystem.haarBranchSupport_disjoint_of_cells_disjoint
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {n m : ℕ} {Q P : Set α}
    {hQ : Q ∈ G.grid.partitions n} {hP : P ∈ G.grid.partitions m}
    {hQsplit : 2 ≤ (G.childrenFinset n Q).card}
    {hPsplit : 2 ≤ (G.childrenFinset m P).card}
    (q : {r : Finset (Set α) × Finset (Set α) //
      r ∈ (H.binaryRefinement.tree n Q hQ hQsplit).Branches})
    (p : {r : Finset (Set α) × Finset (Set α) //
      r ∈ (H.binaryRefinement.tree m P hP hPsplit).Branches})
    (hQP : Disjoint Q P) :
    Disjoint (haarBranchSupport q.1) (haarBranchSupport p.1) := by
  exact (hQP.mono_left (H.haarBranchSupport_subset_cell G q)).mono_right
    (H.haarBranchSupport_subset_cell G p)

/-- A subset of the left side of a branch cannot have the same measure as the whole branch
support. -/
lemma HaarSystem.measure_ne_of_subset_branchSupport_left
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {n : ℕ} {Q : Set α} {hQ : Q ∈ G.grid.partitions n}
    {hsplit : 2 ≤ (G.childrenFinset n Q).card}
    (q : {r : Finset (Set α) × Finset (Set α) //
      r ∈ (H.binaryRefinement.tree n Q hQ hsplit).Branches})
    {A : Set α}
    (hA_sub : A ⊆ UnbalancedHaarWavelet.branchSupport q.1.1) :
    G.μ A ≠ G.μ (haarBranchSupport q.1) := by
  classical
  letI : MeasureTheory.IsFiniteMeasure G.μ := G.isFinite
  let T := H.binaryRefinement.tree n Q hQ hsplit
  have hq_childs : q.1.1 ⊆ T.Childs ∧ q.1.2 ⊆ T.Childs :=
    T.TreeStructureChilds q.1 q.2
  have hq1_part : ∀ s, s ∈ q.1.1 → s ∈ G.grid.partitions (n + 1) := by
    intro s hs
    exact (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1 (hq_childs.1 hs) |>.1
  have hq2_part : ∀ s, s ∈ q.1.2 → s ∈ G.grid.partitions (n + 1) := by
    intro s hs
    exact (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1 (hq_childs.2 hs) |>.1
  let B₁ := UnbalancedHaarWavelet.branchSupport q.1.1
  let B₂ := UnbalancedHaarWavelet.branchSupport q.1.2
  intro h_eq
  have hB₂_pos : 0 < G.μ B₂ := by
    exact measure_branchSupport_pos_of_nonempty G q.1.2
      (by
        intro s hs
        exact G.positive_measure (n + 1) s (hq2_part s hs))
      (T.NonemptyPairs q.1 q.2).2
  have hB₁B₂_disj : Disjoint B₁ B₂ :=
    disjoint_branchSupport_of_finset_disjoint G n q.1.1 q.1.2 hq1_part hq2_part
      (T.DisjointComponents q.1 q.2)
  have hA_B₂_disj : Disjoint A B₂ := hB₁B₂_disj.mono_left hA_sub
  have hB₂_meas : MeasurableSet B₂ :=
    measurableSet_branchSupport_of_partition G n q.1.2 hq2_part
  have hA_union_B₂ :
      G.μ (A ∪ B₂) = G.μ A + G.μ B₂ :=
    MeasureTheory.measure_union hA_B₂_disj hB₂_meas
  have hA_union_B₂_subset : A ∪ B₂ ⊆ haarBranchSupport q.1 := by
    refine Set.union_subset ?_ ?_
    · exact hA_sub.trans (by
        intro x hx
        simpa [haarBranchSupport, B₁, branchSupport, Combinatorial_Support] using
          (show x ∈ ⋃ t ∈ ((q.1.1 ∪ q.1.2 : Finset (Set α)) : Set (Set α)), t from by
            rcases (by simpa [B₁, branchSupport] using hx) with ⟨s, hs, hxs⟩
            exact Set.mem_iUnion.2
              ⟨s, Set.mem_iUnion.2 ⟨Finset.mem_union.mpr (Or.inl hs), hxs⟩⟩))
    · intro x hx
      simpa [haarBranchSupport, B₂, branchSupport, Combinatorial_Support] using
        (show x ∈ ⋃ t ∈ ((q.1.1 ∪ q.1.2 : Finset (Set α)) : Set (Set α)), t from by
          rcases (by simpa [B₂, branchSupport] using hx) with ⟨s, hs, hxs⟩
          exact Set.mem_iUnion.2
            ⟨s, Set.mem_iUnion.2 ⟨Finset.mem_union.mpr (Or.inr hs), hxs⟩⟩)
  have hlt_union : G.μ A < G.μ (A ∪ B₂) := by
    rw [hA_union_B₂]
    exact ENNReal.lt_add_right (MeasureTheory.measure_ne_top G.μ A) hB₂_pos.ne'
  have hle_A : G.μ (A ∪ B₂) ≤ G.μ A := by
    calc
      G.μ (A ∪ B₂) ≤ G.μ (haarBranchSupport q.1) :=
        MeasureTheory.measure_mono hA_union_B₂_subset
      _ = G.μ A := h_eq.symm
  exact not_lt_of_ge hle_A hlt_union

/-- A subset of the right side of a branch cannot have the same measure as the whole branch
support. -/
lemma HaarSystem.measure_ne_of_subset_branchSupport_right
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {n : ℕ} {Q : Set α} {hQ : Q ∈ G.grid.partitions n}
    {hsplit : 2 ≤ (G.childrenFinset n Q).card}
    (q : {r : Finset (Set α) × Finset (Set α) //
      r ∈ (H.binaryRefinement.tree n Q hQ hsplit).Branches})
    {A : Set α}
    (hA_sub : A ⊆ UnbalancedHaarWavelet.branchSupport q.1.2) :
    G.μ A ≠ G.μ (haarBranchSupport q.1) := by
  classical
  letI : MeasureTheory.IsFiniteMeasure G.μ := G.isFinite
  let T := H.binaryRefinement.tree n Q hQ hsplit
  have hq_childs : q.1.1 ⊆ T.Childs ∧ q.1.2 ⊆ T.Childs :=
    T.TreeStructureChilds q.1 q.2
  have hq1_part : ∀ s, s ∈ q.1.1 → s ∈ G.grid.partitions (n + 1) := by
    intro s hs
    exact (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1 (hq_childs.1 hs) |>.1
  have hq2_part : ∀ s, s ∈ q.1.2 → s ∈ G.grid.partitions (n + 1) := by
    intro s hs
    exact (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1 (hq_childs.2 hs) |>.1
  let B₁ := UnbalancedHaarWavelet.branchSupport q.1.1
  let B₂ := UnbalancedHaarWavelet.branchSupport q.1.2
  intro h_eq
  have hB₁_pos : 0 < G.μ B₁ := by
    exact measure_branchSupport_pos_of_nonempty G q.1.1
      (by
        intro s hs
        exact G.positive_measure (n + 1) s (hq1_part s hs))
      (T.NonemptyPairs q.1 q.2).1
  have hB₁B₂_disj : Disjoint B₁ B₂ :=
    disjoint_branchSupport_of_finset_disjoint G n q.1.1 q.1.2 hq1_part hq2_part
      (T.DisjointComponents q.1 q.2)
  have hA_B₁_disj : Disjoint A B₁ := hB₁B₂_disj.symm.mono_left hA_sub
  have hB₁_meas : MeasurableSet B₁ :=
    measurableSet_branchSupport_of_partition G n q.1.1 hq1_part
  have hA_union_B₁ :
      G.μ (A ∪ B₁) = G.μ A + G.μ B₁ :=
    MeasureTheory.measure_union hA_B₁_disj hB₁_meas
  have hA_union_B₁_subset : A ∪ B₁ ⊆ haarBranchSupport q.1 := by
    refine Set.union_subset ?_ ?_
    · exact hA_sub.trans (by
        intro x hx
        simpa [haarBranchSupport, B₂, branchSupport, Combinatorial_Support] using
          (show x ∈ ⋃ t ∈ ((q.1.1 ∪ q.1.2 : Finset (Set α)) : Set (Set α)), t from by
            rcases (by simpa [B₂, branchSupport] using hx) with ⟨s, hs, hxs⟩
            exact Set.mem_iUnion.2
              ⟨s, Set.mem_iUnion.2 ⟨Finset.mem_union.mpr (Or.inr hs), hxs⟩⟩))
    · intro x hx
      simpa [haarBranchSupport, B₁, branchSupport, Combinatorial_Support] using
        (show x ∈ ⋃ t ∈ ((q.1.1 ∪ q.1.2 : Finset (Set α)) : Set (Set α)), t from by
          rcases (by simpa [B₁, branchSupport] using hx) with ⟨s, hs, hxs⟩
          exact Set.mem_iUnion.2
            ⟨s, Set.mem_iUnion.2 ⟨Finset.mem_union.mpr (Or.inl hs), hxs⟩⟩)
  have hlt_union : G.μ A < G.μ (A ∪ B₁) := by
    rw [hA_union_B₁]
    exact ENNReal.lt_add_right (MeasureTheory.measure_ne_top G.μ A) hB₁_pos.ne'
  have hle_A : G.μ (A ∪ B₁) ≤ G.μ A := by
    calc
      G.μ (A ∪ B₁) ≤ G.μ (haarBranchSupport q.1) :=
        MeasureTheory.measure_mono hA_union_B₁_subset
      _ = G.μ A := h_eq.symm
  exact not_lt_of_ge hle_A hlt_union

/-- Laminarity of the supports of two branches in the same binary refinement tree.

The measure alternatives are stated as `≠`; in fact the proof gets strict inequality in the
nested direction from positivity of the missing side of the larger split. -/
theorem HaarSystem.haarBranchSupport_laminar_same_tree
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (n : ℕ) (Q : Set α) (hQ : Q ∈ G.grid.partitions n)
    (hsplit : 2 ≤ (G.childrenFinset n Q).card)
    (p q : {r : Finset (Set α) × Finset (Set α) //
      r ∈ (H.binaryRefinement.tree n Q hQ hsplit).Branches}) :
    p = q ∨
      (haarBranchSupport p.1 ⊆ haarBranchSupport q.1 ∧
        G.μ (haarBranchSupport p.1) ≠ G.μ (haarBranchSupport q.1)) ∨
      (haarBranchSupport q.1 ⊆ haarBranchSupport p.1 ∧
        G.μ (haarBranchSupport q.1) ≠ G.μ (haarBranchSupport p.1)) ∨
      Disjoint (haarBranchSupport p.1) (haarBranchSupport q.1) := by
  classical
  by_cases hpq : p = q
  · exact Or.inl hpq
  · right
    letI : MeasureTheory.IsFiniteMeasure G.μ := G.isFinite
    let T := H.binaryRefinement.tree n Q hQ hsplit
    have hpq_val : p.1 ≠ q.1 := by
      intro h
      exact hpq (Subtype.ext h)
    have hp_childs : p.1.1 ⊆ T.Childs ∧ p.1.2 ⊆ T.Childs :=
      T.TreeStructureChilds p.1 p.2
    have hq_childs : q.1.1 ⊆ T.Childs ∧ q.1.2 ⊆ T.Childs :=
      T.TreeStructureChilds q.1 q.2
    have hp_part : ∀ s, s ∈ Combinatorial_Support p.1 → s ∈ G.grid.partitions (n + 1) := by
      intro s hs
      rcases Finset.mem_union.mp (by simpa [Combinatorial_Support] using hs) with hs1 | hs2
      · exact (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1 (hp_childs.1 hs1) |>.1
      · exact (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1 (hp_childs.2 hs2) |>.1
    have hq_part : ∀ s, s ∈ Combinatorial_Support q.1 → s ∈ G.grid.partitions (n + 1) := by
      intro s hs
      rcases Finset.mem_union.mp (by simpa [Combinatorial_Support] using hs) with hs1 | hs2
      · exact (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1 (hq_childs.1 hs1) |>.1
      · exact (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1 (hq_childs.2 hs2) |>.1
    have hp1_part : ∀ s, s ∈ p.1.1 → s ∈ G.grid.partitions (n + 1) := by
      intro s hs
      exact (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1 (hp_childs.1 hs) |>.1
    have hp2_part : ∀ s, s ∈ p.1.2 → s ∈ G.grid.partitions (n + 1) := by
      intro s hs
      exact (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1 (hp_childs.2 hs) |>.1
    have hq1_part : ∀ s, s ∈ q.1.1 → s ∈ G.grid.partitions (n + 1) := by
      intro s hs
      exact (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1 (hq_childs.1 hs) |>.1
    have hq2_part : ∀ s, s ∈ q.1.2 → s ∈ G.grid.partitions (n + 1) := by
      intro s hs
      exact (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1 (hq_childs.2 hs) |>.1
    have hmeasure_ne_of_sub_left :
        ∀ {a b : Finset (Set α) × Finset (Set α)},
          a ∈ T.Branches → b ∈ T.Branches →
          (∀ s, s ∈ Combinatorial_Support a → s ∈ G.grid.partitions (n + 1)) →
          (∀ s, s ∈ b.1 → s ∈ G.grid.partitions (n + 1)) →
          (∀ s, s ∈ b.2 → s ∈ G.grid.partitions (n + 1)) →
          Combinatorial_Support a ⊆ b.1 →
          G.μ (haarBranchSupport a) ≠ G.μ (haarBranchSupport b) := by
      intro a b ha hb ha_part hb1_part hb2_part ha_sub_b1 h_eq
      let A := haarBranchSupport a
      let B₁ := UnbalancedHaarWavelet.branchSupport b.1
      let B₂ := UnbalancedHaarWavelet.branchSupport b.2
      have hA_sub_B₁ : A ⊆ B₁ := by
        simpa [A, haarBranchSupport] using branchSupport_mono ha_sub_b1
      have hB₂_pos : 0 < G.μ B₂ := by
        exact measure_branchSupport_pos_of_nonempty G b.2
          (by
            intro s hs
            exact G.positive_measure (n + 1) s (hb2_part s hs))
          (T.NonemptyPairs b hb).2
      have hB₁B₂_disj : Disjoint B₁ B₂ :=
        disjoint_branchSupport_of_finset_disjoint G n b.1 b.2 hb1_part hb2_part
          (T.DisjointComponents b hb)
      have hA_B₂_disj : Disjoint A B₂ := hB₁B₂_disj.mono_left hA_sub_B₁
      have hB₂_meas : MeasurableSet B₂ :=
        measurableSet_branchSupport_of_partition G n b.2 hb2_part
      have hA_union_B₂ :
          G.μ (A ∪ B₂) = G.μ A + G.μ B₂ :=
        MeasureTheory.measure_union hA_B₂_disj hB₂_meas
      have hA_union_B₂_subset : A ∪ B₂ ⊆ haarBranchSupport b := by
        refine Set.union_subset ?_ ?_
        · exact hA_sub_B₁.trans (by
            intro x hx
            simpa [haarBranchSupport, B₁, branchSupport, Combinatorial_Support] using
              (show x ∈ ⋃ t ∈ ((b.1 ∪ b.2 : Finset (Set α)) : Set (Set α)), t from by
                rcases (by simpa [B₁, branchSupport] using hx) with ⟨s, hs, hxs⟩
                exact Set.mem_iUnion.2
                  ⟨s, Set.mem_iUnion.2 ⟨Finset.mem_union.mpr (Or.inl hs), hxs⟩⟩))
        · intro x hx
          simpa [haarBranchSupport, B₂, branchSupport, Combinatorial_Support] using
            (show x ∈ ⋃ t ∈ ((b.1 ∪ b.2 : Finset (Set α)) : Set (Set α)), t from by
              rcases (by simpa [B₂, branchSupport] using hx) with ⟨s, hs, hxs⟩
              exact Set.mem_iUnion.2
                ⟨s, Set.mem_iUnion.2 ⟨Finset.mem_union.mpr (Or.inr hs), hxs⟩⟩)
      have hlt_union : G.μ A < G.μ (A ∪ B₂) := by
        rw [hA_union_B₂]
        exact ENNReal.lt_add_right (MeasureTheory.measure_ne_top G.μ A) hB₂_pos.ne'
      have hle_A : G.μ (A ∪ B₂) ≤ G.μ A := by
        calc
          G.μ (A ∪ B₂) ≤ G.μ (haarBranchSupport b) :=
            MeasureTheory.measure_mono hA_union_B₂_subset
          _ = G.μ A := h_eq.symm
      exact (not_lt_of_ge hle_A hlt_union)
    have hmeasure_ne_of_sub_right :
        ∀ {a b : Finset (Set α) × Finset (Set α)},
          a ∈ T.Branches → b ∈ T.Branches →
          (∀ s, s ∈ Combinatorial_Support a → s ∈ G.grid.partitions (n + 1)) →
          (∀ s, s ∈ b.1 → s ∈ G.grid.partitions (n + 1)) →
          (∀ s, s ∈ b.2 → s ∈ G.grid.partitions (n + 1)) →
          Combinatorial_Support a ⊆ b.2 →
          G.μ (haarBranchSupport a) ≠ G.μ (haarBranchSupport b) := by
      intro a b ha hb ha_part hb1_part hb2_part ha_sub_b2 h_eq
      let A := haarBranchSupport a
      let B₁ := UnbalancedHaarWavelet.branchSupport b.1
      let B₂ := UnbalancedHaarWavelet.branchSupport b.2
      have hA_sub_B₂ : A ⊆ B₂ := by
        simpa [A, haarBranchSupport] using branchSupport_mono ha_sub_b2
      have hB₁_pos : 0 < G.μ B₁ := by
        exact measure_branchSupport_pos_of_nonempty G b.1
          (by
            intro s hs
            exact G.positive_measure (n + 1) s (hb1_part s hs))
          (T.NonemptyPairs b hb).1
      have hB₁B₂_disj : Disjoint B₁ B₂ :=
        disjoint_branchSupport_of_finset_disjoint G n b.1 b.2 hb1_part hb2_part
          (T.DisjointComponents b hb)
      have hA_B₁_disj : Disjoint A B₁ := hB₁B₂_disj.symm.mono_left hA_sub_B₂
      have hB₁_meas : MeasurableSet B₁ :=
        measurableSet_branchSupport_of_partition G n b.1 hb1_part
      have hA_union_B₁ :
          G.μ (A ∪ B₁) = G.μ A + G.μ B₁ :=
        MeasureTheory.measure_union hA_B₁_disj hB₁_meas
      have hA_union_B₁_subset : A ∪ B₁ ⊆ haarBranchSupport b := by
        refine Set.union_subset ?_ ?_
        · exact hA_sub_B₂.trans (by
            intro x hx
            simpa [haarBranchSupport, B₂, branchSupport, Combinatorial_Support] using
              (show x ∈ ⋃ t ∈ ((b.1 ∪ b.2 : Finset (Set α)) : Set (Set α)), t from by
                rcases (by simpa [B₂, branchSupport] using hx) with ⟨s, hs, hxs⟩
                exact Set.mem_iUnion.2
                  ⟨s, Set.mem_iUnion.2 ⟨Finset.mem_union.mpr (Or.inr hs), hxs⟩⟩))
        · intro x hx
          simpa [haarBranchSupport, B₁, branchSupport, Combinatorial_Support] using
            (show x ∈ ⋃ t ∈ ((b.1 ∪ b.2 : Finset (Set α)) : Set (Set α)), t from by
              rcases (by simpa [B₁, branchSupport] using hx) with ⟨s, hs, hxs⟩
              exact Set.mem_iUnion.2
                ⟨s, Set.mem_iUnion.2 ⟨Finset.mem_union.mpr (Or.inl hs), hxs⟩⟩)
      have hlt_union : G.μ A < G.μ (A ∪ B₁) := by
        rw [hA_union_B₁]
        exact ENNReal.lt_add_right (MeasureTheory.measure_ne_top G.μ A) hB₁_pos.ne'
      have hle_A : G.μ (A ∪ B₁) ≤ G.μ A := by
        calc
          G.μ (A ∪ B₁) ≤ G.μ (haarBranchSupport b) :=
            MeasureTheory.measure_mono hA_union_B₁_subset
          _ = G.μ A := h_eq.symm
      exact (not_lt_of_ge hle_A hlt_union)
    rcases T.SupportProperty p.1 p.2 q.1 q.2 hpq_val with
      hdisj | hp_sub_q1 | hp_sub_q2 | hq_sub_p1 | hq_sub_p2
    · exact Or.inr (Or.inr
        (haarBranchSupport_disjoint_of_combinatorial_disjoint G hp_part hq_part hdisj)
      )
    · left
      exact ⟨
        haarBranchSupport_subset_of_combinatorial_subset
          (hp_sub_q1.trans (Finset.subset_union_left)),
        hmeasure_ne_of_sub_left p.2 q.2 hp_part hq1_part hq2_part hp_sub_q1⟩
    · left
      exact ⟨
        haarBranchSupport_subset_of_combinatorial_subset
          (hp_sub_q2.trans (Finset.subset_union_right)),
        hmeasure_ne_of_sub_right p.2 q.2 hp_part hq1_part hq2_part hp_sub_q2⟩
    · right
      left
      exact ⟨
        haarBranchSupport_subset_of_combinatorial_subset
          (hq_sub_p1.trans (Finset.subset_union_left)),
        hmeasure_ne_of_sub_left q.2 p.2 hq_part hp1_part hp2_part hq_sub_p1⟩
    · right
      left
      exact ⟨
        haarBranchSupport_subset_of_combinatorial_subset
          (hq_sub_p2.trans (Finset.subset_union_right)),
        hmeasure_ne_of_sub_right q.2 p.2 hq_part hp1_part hp2_part hq_sub_p2⟩

/-- In a fixed binary refinement tree, the set-theoretic branch support is injective on
branches. -/
theorem HaarSystem.haarBranchSupport_eq_iff_eq_same_tree
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (level : ℕ) (cell : Set α) (hcell : cell ∈ G.grid.partitions level)
    (hsplit : 2 ≤ (G.childrenFinset level cell).card)
    (p q : {r : Finset (Set α) × Finset (Set α) //
      r ∈ (H.binaryRefinement.tree level cell hcell hsplit).Branches}) :
    haarBranchSupport p.1 = haarBranchSupport q.1 ↔ p = q := by
  classical
  constructor
  · intro hsupport
    rcases H.haarBranchSupport_laminar_same_tree G level cell hcell hsplit p q with
      hpq | hsub | hsub | hdisj
    · exact hpq
    · rcases hsub with ⟨_hsubset, hmeasure_ne⟩
      exact (hmeasure_ne (by rw [hsupport])).elim
    · rcases hsub with ⟨_hsubset, hmeasure_ne⟩
      exact (hmeasure_ne (by rw [hsupport])).elim
    · have hself_disj : Disjoint (haarBranchSupport p.1) (haarBranchSupport p.1) := by
        simpa [hsupport] using hdisj
      let T := H.binaryRefinement.tree level cell hcell hsplit
      have hp_childs : p.1.1 ⊆ T.Childs ∧ p.1.2 ⊆ T.Childs :=
        T.TreeStructureChilds p.1 p.2
      have hp_part :
          ∀ s, s ∈ Combinatorial_Support p.1 → s ∈ G.grid.partitions (level + 1) := by
        intro s hs
        rcases Finset.mem_union.mp (by simpa [Combinatorial_Support] using hs) with hs1 | hs2
        · exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
            (hp_childs.1 hs1) |>.1
        · exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
            (hp_childs.2 hs2) |>.1
      have hpos : 0 < G.μ (haarBranchSupport p.1) :=
        measure_haarBranchSupport_pos G p.2 hp_part
      have hempty : haarBranchSupport p.1 = ∅ := by
        ext x
        constructor
        · intro hx
          exact (Set.disjoint_left.mp hself_disj hx hx).elim
        · intro hx
          exact False.elim (by simpa using hx)
      rw [hempty] at hpos
      simpa using hpos
  · intro hpq
    rw [hpq]

/-- The support of any branch in any refinement tree is nonempty. -/
lemma HaarSystem.haarBranchSupport_nonempty
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (level : ℕ) (cell : Set α) (hcell : cell ∈ G.grid.partitions level)
    (hsplit : 2 ≤ (G.childrenFinset level cell).card)
    (p : {r : Finset (Set α) × Finset (Set α) //
      r ∈ (H.binaryRefinement.tree level cell hcell hsplit).Branches}) :
    (haarBranchSupport p.1).Nonempty := by
  classical
  let T := H.binaryRefinement.tree level cell hcell hsplit
  obtain ⟨s, hs⟩ := (T.NonemptyPairs p.1 p.2).1
  have hs_child : s ∈ T.Childs :=
    (T.TreeStructureChilds p.1 p.2).1 hs
  have hs_part : s ∈ G.grid.partitions (level + 1) :=
    (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1 hs_child |>.1
  obtain ⟨x, hx⟩ := G.partition_nonempty (level + 1) s hs_part
  refine ⟨x, ?_⟩
  rw [haarBranchSupport, branchSupport, Combinatorial_Support]
  exact Set.mem_iUnion.2
    ⟨s, Set.mem_iUnion.2 ⟨Finset.mem_union_left p.1.2 hs, hx⟩⟩

omit [MeasurableSpace α] in
/-- The formal degenerate branch `({cell}, {cell})` has support exactly `cell`. -/
@[simp]
lemma haarBranchSupport_degenerate_singleton
    [DecidableEq (Set α)] (cell : Set α) :
    haarBranchSupport
      ((({cell} : Finset (Set α)), ({cell} : Finset (Set α))) :
        Finset (Set α) × Finset (Set α)) = cell := by
  ext x
  simp [haarBranchSupport, UnbalancedHaarWavelet.branchSupport, Combinatorial_Support]

/-- LongChain definition and consequences.

A finite chain of active branch supports.  Its length counts binary branch steps, not grid
levels: degenerate grid refinements do not contribute branches. -/
def LongChain_to_Root
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) (n : ℕ)
    (chain : ℕ → (Finset (Set α) × Finset (Set α))× ℕ ) : Prop :=
  haarBranchSupport (chain 0).1 = Set.univ ∧
    (chain 0).2 = 0 ∧
    (∀ i ≤ n, ∃ cell : Set α, (∃ hcell : cell ∈ G.grid.partitions (chain i).2,
      ((G.childrenFinset (chain i).2 cell).card=1 ∧
        (chain i).1.1={cell} ∧ (chain i).1.2={cell} ) ∨
      (∃ hsplit : 2 ≤ (G.childrenFinset (chain i).2 cell).card,
      (chain i).1 ∈ (H.binaryRefinement.tree (chain i).2 cell hcell hsplit).Branches))) ∧
    (∀ i < n, (chain i).1.1 = (chain i).1.2 → (chain (i + 1)).2 = (chain i).2 + 1) ∧
    (∀ i < n, ∀ cell : Set α,
      (((chain i).1.1 = {cell} ∧ haarBranchSupport (chain (i + 1)).1 = cell) ∨
        ((chain i).1.2 = {cell} ∧ haarBranchSupport (chain (i + 1)).1 = cell)) →
        (chain (i + 1)).2 = (chain i).2 + 1) ∧
    (∀ i < n,
      haarBranchSupport (chain (i + 1)).1 = UnbalancedHaarWavelet.branchSupport (chain i).1.1 ∨
      haarBranchSupport (chain (i + 1)).1 = UnbalancedHaarWavelet.branchSupport (chain i).1.2)

/-- A finite chain inside one fixed refinement tree, starting at that tree's root branch
and moving at each step into one side of the previous branch. -/
def LocalChain_to_Root
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) {level : ℕ} {cell : Set α}
    (hcell : cell ∈ G.grid.partitions level)
    (hsplit : 2 ≤ (G.childrenFinset level cell).card) (n : ℕ)
    (chain : ℕ → (Finset (Set α) × Finset (Set α))× ℕ ) : Prop :=
  (chain 0).1 = (H.binaryRefinement.tree level cell hcell hsplit).Root ∧
    (∀ i ≤ n,(chain i).2=level ∧ (chain i).1 ∈ (H.binaryRefinement.tree level cell hcell hsplit).Branches) ∧
    (∀ i < n,
      haarBranchSupport (chain (i + 1)).1 = UnbalancedHaarWavelet.branchSupport (chain i).1.1 ∨
      haarBranchSupport (chain (i + 1)).1 = UnbalancedHaarWavelet.branchSupport (chain i).1.2)


/-- Every branch in every binary refinement tree is the endpoint of a finite chain
starting at the root of that tree. -/
theorem HaarSystem.exists_LocalChain_to_Root_finish_branch
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {level : ℕ} {cell : Set α} (hcell : cell ∈ G.grid.partitions level)
    (hsplit : 2 ≤ (G.childrenFinset level cell).card)
    {branch : Finset (Set α) × Finset (Set α)}
    (hbranch : branch ∈ (H.binaryRefinement.tree level cell hcell hsplit).Branches) :
    ∃ n : ℕ, ∃ chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ,
      LocalChain_to_Root G H hcell hsplit n chain ∧ chain n = (branch, level) := by
  refine ⟨chainLength hbranch, fun i => (ChainToRoot hbranch i, level), ?_, ?_⟩
  · refine ⟨ChainToRoot_zero hbranch, ?_, ?_⟩
    · intro i hi
      exact ⟨rfl, ChainToRoot_mem hbranch hi⟩
    · intro i hi
      rcases ChainToRoot_step hbranch hi with hstep | hstep
      · left
        simp [haarBranchSupport, hstep]
      · right
        simp [haarBranchSupport, hstep]
  · simp [ChainToRoot_end hbranch]

/-- If `q` occurs at position `i` along the chain from `p` to the root, then `i` is exactly the
chain length of `q`. -/
lemma chainLength_eq_of_chainToRoot_eq
    {β : Type*} [DecidableEq β]
    {T : BinaryTreeWithRootandTops β}
    {p q : Finset β × Finset β}
    (hp : p ∈ T.Branches) (hq : q ∈ T.Branches)
    {i : ℕ} (hi : i ≤ chainLength hp)
    (hqi : ChainToRoot hp i = q) :
    i = chainLength hq := by
  exact (ChainToRoot_unique (T := T) hq
    (n := i) (c := ChainToRoot hp)
    (ChainToRoot_zero hp)
    hqi
    (by
      intro j hj
      exact ChainToRoot_mem hp (hj.trans hi))
    (by
      intro j hj
      exact ChainToRoot_step hp (lt_of_lt_of_le hj hi))).1

/-- Inside one refinement tree, two branches at the same loc chain length are either
the same branch or have disjoint set-theoretic supports. -/
theorem HaarSystem.haarBranchSupport_same_tree_eq_or_disjoint_of_chainLength_eq
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (n : ℕ) (Q : Set α) (hQ : Q ∈ G.grid.partitions n)
    (hsplit : 2 ≤ (G.childrenFinset n Q).card)
    (p q : {r : Finset (Set α) × Finset (Set α) //
      r ∈ (H.binaryRefinement.tree n Q hQ hsplit).Branches})
    (hlen : chainLength p.2 = chainLength q.2) :
    p = q ∨ Disjoint (haarBranchSupport p.1) (haarBranchSupport q.1) := by
  classical
  let T := H.binaryRefinement.tree n Q hQ hsplit
  by_cases hpq : p = q
  · exact Or.inl hpq
  · right
    have hpq_val : p.1 ≠ q.1 := by
      intro h
      exact hpq (Subtype.ext h)
    have hp_childs : p.1.1 ⊆ T.Childs ∧ p.1.2 ⊆ T.Childs :=
      T.TreeStructureChilds p.1 p.2
    have hq_childs : q.1.1 ⊆ T.Childs ∧ q.1.2 ⊆ T.Childs :=
      T.TreeStructureChilds q.1 q.2
    have hp_part : ∀ s, s ∈ Combinatorial_Support p.1 → s ∈ G.grid.partitions (n + 1) := by
      intro s hs
      rcases Finset.mem_union.mp (by simpa [Combinatorial_Support] using hs) with hs1 | hs2
      · exact (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1
          (hp_childs.1 hs1) |>.1
      · exact (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1
          (hp_childs.2 hs2) |>.1
    have hq_part : ∀ s, s ∈ Combinatorial_Support q.1 → s ∈ G.grid.partitions (n + 1) := by
      intro s hs
      rcases Finset.mem_union.mp (by simpa [Combinatorial_Support] using hs) with hs1 | hs2
      · exact (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1
          (hq_childs.1 hs1) |>.1
      · exact (H.binaryRefinement.childs_are_children n Q hQ hsplit s).1
          (hq_childs.2 hs2) |>.1
    have hnot_p_sub_q :
        ¬ Combinatorial_Support p.1 ⊆ Combinatorial_Support q.1 := by
      intro hsub
      rcases (ChainToRoot_exactly_support_containers p.2 q.2).2 hsub with
        ⟨i, hi, hiq⟩
      have hi_len : i = chainLength q.2 :=
        chainLength_eq_of_chainToRoot_eq p.2 q.2 hi hiq
      have htop : i = chainLength p.2 := by
        rw [hi_len, ← hlen]
      have hpq_val' : p.1 = q.1 := by
        rw [← hiq, htop, ChainToRoot_end p.2]
      exact hpq_val hpq_val'
    have hnot_q_sub_p :
        ¬ Combinatorial_Support q.1 ⊆ Combinatorial_Support p.1 := by
      intro hsub
      rcases (ChainToRoot_exactly_support_containers q.2 p.2).2 hsub with
        ⟨i, hi, hip⟩
      have hi_len : i = chainLength p.2 :=
        chainLength_eq_of_chainToRoot_eq q.2 p.2 hi hip
      have htop : i = chainLength q.2 := by
        rw [hi_len, hlen]
      have hqp_val : q.1 = p.1 := by
        rw [← hip, htop, ChainToRoot_end q.2]
      exact hpq_val hqp_val.symm
    rcases T.SupportProperty p.1 p.2 q.1 q.2 hpq_val with
      hdisj | hp_sub_q1 | hp_sub_q2 | hq_sub_p1 | hq_sub_p2
    · exact haarBranchSupport_disjoint_of_combinatorial_disjoint G hp_part hq_part hdisj
    · exact False.elim
        (hnot_p_sub_q (hp_sub_q1.trans (Finset.subset_union_left (s₁ := q.1.1) (s₂ := q.1.2))))
    · exact False.elim
        (hnot_p_sub_q (hp_sub_q2.trans (Finset.subset_union_right (s₁ := q.1.1) (s₂ := q.1.2))))
    · exact False.elim
        (hnot_q_sub_p (hq_sub_p1.trans (Finset.subset_union_left (s₁ := p.1.1) (s₂ := p.1.2))))
    · exact False.elim
        (hnot_q_sub_p (hq_sub_p2.trans (Finset.subset_union_right (s₁ := p.1.1) (s₂ := p.1.2))))

/-- Laminarity when the first branch is attached to a deeper partition cell than the second.
The deeper support is either contained in one side of the coarser split, hence in the whole
coarser support with different measure, or it is disjoint from the coarser support. -/
theorem HaarSystem.haarBranchSupport_laminar_of_lt_level
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (n m : ℕ) (hnm : n < m)
    (Q : Set α) (hQ : Q ∈ G.grid.partitions n)
    (hQsplit : 2 ≤ (G.childrenFinset n Q).card)
    (q : {r : Finset (Set α) × Finset (Set α) //
      r ∈ (H.binaryRefinement.tree n Q hQ hQsplit).Branches})
    (P : Set α) (hP : P ∈ G.grid.partitions m)
    (hPsplit : 2 ≤ (G.childrenFinset m P).card)
    (p : {r : Finset (Set α) × Finset (Set α) //
      r ∈ (H.binaryRefinement.tree m P hP hPsplit).Branches}) :
    (haarBranchSupport p.1 ⊆ haarBranchSupport q.1 ∧
      G.μ (haarBranchSupport p.1) ≠ G.μ (haarBranchSupport q.1)) ∨
    Disjoint (haarBranchSupport p.1) (haarBranchSupport q.1) := by
  classical
  have hp_sub_P : haarBranchSupport p.1 ⊆ P :=
    H.haarBranchSupport_subset_cell G p
  have hq_sub_Q : haarBranchSupport q.1 ⊆ Q :=
    H.haarBranchSupport_subset_cell G q
  rcases G.partition_subset_or_disjoint_of_le n m hnm.le Q hQ P hP with hP_sub_Q | hP_disj_Q
  · obtain ⟨c, hc_child, hP_sub_c⟩ :=
      G.exists_child_containing_of_lt n m hnm Q hQ P hP hP_sub_Q
    let TQ := H.binaryRefinement.tree n Q hQ hQsplit
    have hq_childs : q.1.1 ⊆ TQ.Childs ∧ q.1.2 ⊆ TQ.Childs :=
      TQ.TreeStructureChilds q.1 q.2
    have hp_sub_c : haarBranchSupport p.1 ⊆ c :=
      hp_sub_P.trans hP_sub_c
    have hc_part : c ∈ G.grid.partitions (n + 1) := hc_child.1
    by_cases hc_left : c ∈ q.1.1
    · left
      have hp_sub_left :
          haarBranchSupport p.1 ⊆ UnbalancedHaarWavelet.branchSupport q.1.1 := by
        intro x hx
        exact Set.mem_iUnion.2
          ⟨c, Set.mem_iUnion.2 ⟨hc_left, hp_sub_c hx⟩⟩
      have hleft_sub_full :
          UnbalancedHaarWavelet.branchSupport q.1.1 ⊆ haarBranchSupport q.1 := by
        simpa [haarBranchSupport, Combinatorial_Support] using
          branchSupport_mono (Finset.subset_union_left (s₁ := q.1.1) (s₂ := q.1.2))
      exact ⟨hp_sub_left.trans hleft_sub_full,
        H.measure_ne_of_subset_branchSupport_left G q hp_sub_left⟩
    · by_cases hc_right : c ∈ q.1.2
      · left
        have hp_sub_right :
            haarBranchSupport p.1 ⊆ UnbalancedHaarWavelet.branchSupport q.1.2 := by
          intro x hx
          exact Set.mem_iUnion.2
            ⟨c, Set.mem_iUnion.2 ⟨hc_right, hp_sub_c hx⟩⟩
        have hright_sub_full :
            UnbalancedHaarWavelet.branchSupport q.1.2 ⊆ haarBranchSupport q.1 := by
          simpa [haarBranchSupport, Combinatorial_Support] using
            branchSupport_mono (Finset.subset_union_right (s₁ := q.1.1) (s₂ := q.1.2))
        exact ⟨hp_sub_right.trans hright_sub_full,
          H.measure_ne_of_subset_branchSupport_right G q hp_sub_right⟩
      · right
        have hq_disj_c : Disjoint (haarBranchSupport q.1) c := by
          refine Set.disjoint_left.2 ?_
          intro x hxq hxc
          rcases (by
            simpa [haarBranchSupport, branchSupport, Combinatorial_Support] using hxq) with
            ⟨s, hs, hxs⟩
          have hs_child : s ∈ G.children n Q := by
            rcases hs with hs_left | hs_right
            · exact (H.binaryRefinement.childs_are_children n Q hQ hQsplit s).1
                (hq_childs.1 hs_left)
            · exact (H.binaryRefinement.childs_are_children n Q hQ hQsplit s).1
                (hq_childs.2 hs_right)
          have hs_part : s ∈ G.grid.partitions (n + 1) := hs_child.1
          have hs_ne_c : s ≠ c := by
            intro hsc
            rcases hs with hs_left | hs_right
            · exact hc_left (by simpa [hsc] using hs_left)
            · exact hc_right (by simpa [hsc] using hs_right)
          have hsc_disj : Disjoint s c :=
            G.grid.disjoint (n + 1) s c hs_part hc_part hs_ne_c
          exact (Set.disjoint_left.mp hsc_disj hxs hxc).elim
        exact hq_disj_c.symm.mono_left hp_sub_c
  · right
    exact (hP_disj_Q.mono_left hp_sub_P).mono_right hq_sub_Q

/-- Globally, among branches of refinement trees, `haarBranchSupport` is injective. -/
theorem HaarSystem.haarBranchSupport_eq_iff_eq_global
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (n m : ℕ)
    (Q P : Set α) (hQ : Q ∈ G.grid.partitions n) (hP : P ∈ G.grid.partitions m)
    (hQsplit : 2 ≤ (G.childrenFinset n Q).card)
    (hPsplit : 2 ≤ (G.childrenFinset m P).card)
    (q : {r : Finset (Set α) × Finset (Set α) //
      r ∈ (H.binaryRefinement.tree n Q hQ hQsplit).Branches})
    (p : {r : Finset (Set α) × Finset (Set α) //
      r ∈ (H.binaryRefinement.tree m P hP hPsplit).Branches}) :
    haarBranchSupport q.1 = haarBranchSupport p.1 ↔ q.1 = p.1 := by
  classical
  constructor
  · intro hsupport
    rcases lt_trichotomy n m with hnm | hnm | hmn
    · have hlam := H.haarBranchSupport_laminar_of_lt_level
        G n m hnm Q hQ hQsplit q P hP hPsplit p
      rcases hlam with hsub | hdisj
      · exact False.elim (hsub.2 (by rw [hsupport]))
      · have hp_nonempty := H.haarBranchSupport_nonempty G m P hP hPsplit p
        rcases hp_nonempty with ⟨x, hx⟩
        exact False.elim
          ((Set.disjoint_left.mp hdisj) hx (by simpa [hsupport] using hx))
    · subst m
      by_cases hQP : Q = P
      · subst P
        have hp_mem :
            p.1 ∈ (H.binaryRefinement.tree n Q hQ hQsplit).Branches := by
          simpa using p.2
        have hpq :=
          (H.haarBranchSupport_eq_iff_eq_same_tree G n Q hQ hQsplit
            q ({ val := p.1, property := hp_mem } :
              {r : Finset (Set α) × Finset (Set α) //
                r ∈ (H.binaryRefinement.tree n Q hQ hQsplit).Branches})).1 hsupport
        exact congrArg Subtype.val hpq
      · have hQP_disj : Disjoint Q P :=
          G.grid.disjoint n Q P hQ hP hQP
        have hdisj := H.haarBranchSupport_disjoint_of_cells_disjoint G q p hQP_disj
        have hp_nonempty := H.haarBranchSupport_nonempty G n P hP hPsplit p
        rcases hp_nonempty with ⟨x, hx⟩
        exact False.elim
          ((Set.disjoint_left.mp hdisj) (by simpa [hsupport] using hx) hx)
    · have hlam := H.haarBranchSupport_laminar_of_lt_level
        G m n hmn P hP hPsplit p Q hQ hQsplit q
      rcases hlam with hsub | hdisj
      · exact False.elim (hsub.2 (by rw [hsupport]))
      · have hp_nonempty := H.haarBranchSupport_nonempty G m P hP hPsplit p
        rcases hp_nonempty with ⟨x, hx⟩
        exact False.elim
          ((Set.disjoint_left.mp hdisj) (by simpa [hsupport] using hx) hx)
  · intro hpq
    rw [hpq]

/-- Support of a globally indexed Haar-system branch. -/
noncomputable def HaarSystem.Index.branchSupport
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (i : H.Index) : Set α :=
  haarBranchSupport i.branch.1

/-- Every globally indexed branch support has positive measure. -/
lemma HaarSystem.Index.measure_branchSupport_pos
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (i : H.Index) :
    0 < G.μ (i.branchSupport G H) := by
  classical
  rcases i with ⟨level, cell, hcell, hsplit, branch⟩
  let T := H.binaryRefinement.tree level cell hcell hsplit
  have hbranch_childs : branch.1.1 ⊆ T.Childs ∧ branch.1.2 ⊆ T.Childs :=
    T.TreeStructureChilds branch.1 branch.2
  have hpart :
      ∀ s, s ∈ Combinatorial_Support branch.1 →
        s ∈ G.grid.partitions (level + 1) := by
    intro s hs
    rcases Finset.mem_union.mp (by simpa [Combinatorial_Support] using hs) with hs1 | hs2
    · exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
        (hbranch_childs.1 hs1) |>.1
    · exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
        (hbranch_childs.2 hs2) |>.1
  simpa [HaarSystem.Index.branchSupport] using
    measure_haarBranchSupport_pos G branch.2 hpart

/-- The union of all children of a grid cell is the cell itself. -/
lemma HaarSystem.branchSupport_childrenFinset_eq
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (level : ℕ) (cell : Set α) (hcell : cell ∈ G.grid.partitions level) :
    UnbalancedHaarWavelet.branchSupport (G.childrenFinset level cell) = cell := by
  ext x
  constructor
  · intro hx
    rcases (by simpa [branchSupport] using hx) with ⟨s, hs, hxs⟩
    have hs_child : s ∈ G.children level cell := (G.mem_childrenFinset_iff level cell s).1 hs
    exact hs_child.2 hxs
  · intro hx
    have hx_children : x ∈ ⋃ s ∈ G.children level cell, s :=
      G.covering_by_children level cell hcell hx
    rcases (by simpa using hx_children) with ⟨s, hs_child, hxs⟩
    have hs_fin : s ∈ G.childrenFinset level cell :=
      (G.mem_childrenFinset_iff level cell s).2 hs_child
    simpa [branchSupport] using
      (show x ∈ ⋃ t ∈ (G.childrenFinset level cell : Set (Set α)), t from
        Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs_fin, hxs⟩⟩)

/-- A cell at level `n+1` has a unique parent cell at level `n`. -/
lemma Grid.parent_unique
    (G : Grid (α := α))
    {n : ℕ} {s parent₁ parent₂ : Set α}
    (hs : s ∈ G.grid.partitions (n + 1))
    (hparent₁ : parent₁ ∈ G.grid.partitions n)
    (hparent₂ : parent₂ ∈ G.grid.partitions n)
    (hs_parent₁ : s ⊆ parent₁)
    (hs_parent₂ : s ⊆ parent₂) :
    parent₁ = parent₂ := by
  by_contra hne
  have hdisj : Disjoint parent₁ parent₂ :=
    G.grid.disjoint n parent₁ parent₂ hparent₁ hparent₂ hne
  obtain ⟨x, hx⟩ := G.partition_nonempty (n + 1) s hs
  exact (Set.disjoint_left.mp hdisj (hs_parent₁ hx) (hs_parent₂ hx)).elim

/-- The support of the root branch of the binary refinement tree of a grid cell is the cell. -/
lemma HaarSystem.haarBranchSupport_root_eq_cell
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {level : ℕ} {cell : Set α} {hcell : cell ∈ G.grid.partitions level}
    (hsplit : 2 ≤ (G.childrenFinset level cell).card) :
    haarBranchSupport
      (H.binaryRefinement.tree level cell hcell hsplit).Root = cell := by
  classical
  let T := H.binaryRefinement.tree level cell hcell hsplit
  have hroot_childs : Combinatorial_Support T.Root = T.Childs := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset
        (T.TreeStructureChilds T.Root T.RootinBranches).1
        (T.TreeStructureChilds T.Root T.RootinBranches).2
    · exact T.RootcontainsChilds
  have hchilds_finset : T.Childs = G.childrenFinset level cell := by
    ext s
    constructor
    · intro hs
      exact (G.mem_childrenFinset_iff level cell s).2
        ((H.binaryRefinement.childs_are_children level cell hcell hsplit s).1 hs)
    · intro hs
      exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).2
        ((G.mem_childrenFinset_iff level cell s).1 hs)
  calc
    haarBranchSupport T.Root
        = UnbalancedHaarWavelet.branchSupport (Combinatorial_Support T.Root) := by rfl
    _ = UnbalancedHaarWavelet.branchSupport T.Childs := by rw [hroot_childs]
    _ = UnbalancedHaarWavelet.branchSupport (G.childrenFinset level cell) := by rw [hchilds_finset]
    _ = cell := HaarSystem.branchSupport_childrenFinset_eq G level cell hcell

/-- The two components of a genuine binary-tree branch are never equal. -/
lemma branch_components_ne_of_mem
    {β : Type*} [DecidableEq β] {T : BinaryTreeWithRootandTops β}
    {p : Finset β × Finset β} (hp : p ∈ T.Branches) :
    p.1 ≠ p.2 := by
  obtain ⟨x, hx⟩ := (T.NonemptyPairs p hp).1
  intro hsame
  have hx_right : x ∈ p.2 := by simpa [hsame] using hx
  exact (Finset.disjoint_left.mp (T.DisjointComponents p hp)) hx hx_right

/-- A genuine branch in the refinement tree over `cell` cannot have full support equal to
one next-level child cell.  Its combinatorial support contains at least two disjoint
next-level cells. -/
lemma HaarSystem.haarBranchSupport_branch_ne_child_cell
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {level : ℕ} {cell : Set α} {hcell : cell ∈ G.grid.partitions level}
    {hsplit : 2 ≤ (G.childrenFinset level cell).card}
    {p : Finset (Set α) × Finset (Set α)}
    (hp : p ∈ (H.binaryRefinement.tree level cell hcell hsplit).Branches)
    {child : Set α} (hchild : child ∈ G.grid.partitions (level + 1)) :
    haarBranchSupport p ≠ child := by
  classical
  let T := H.binaryRefinement.tree level cell hcell hsplit
  intro hsupp
  have hp_childs : p.1 ⊆ T.Childs ∧ p.2 ⊆ T.Childs :=
    T.TreeStructureChilds p hp
  have hpart :
      ∀ s, s ∈ Combinatorial_Support p → s ∈ G.grid.partitions (level + 1) := by
    intro s hs
    rcases Finset.mem_union.mp (by simpa [Combinatorial_Support] using hs) with hs_left | hs_right
    · exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
        (hp_childs.1 hs_left) |>.1
    · exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
        (hp_childs.2 hs_right) |>.1
  have hsupport_subset_singleton :
      Combinatorial_Support p ⊆ ({child} : Finset (Set α)) := by
    intro s hs
    have hs_subset_child : s ⊆ child := by
      intro x hx
      have hx_support : x ∈ haarBranchSupport p := by
        exact Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs, hx⟩⟩
      simpa [hsupp] using hx_support
    by_cases hsc : s = child
    · simpa [hsc]
    · have hdisj : Disjoint s child :=
        G.grid.disjoint (level + 1) s child (hpart s hs) hchild hsc
      obtain ⟨x, hx⟩ := G.partition_nonempty (level + 1) s (hpart s hs)
      exact False.elim ((Set.disjoint_left.mp hdisj) hx (hs_subset_child hx))
  have hcard_le_one : (Combinatorial_Support p).card ≤ 1 := by
    have hcard := Finset.card_le_card hsupport_subset_singleton
    simpa using hcard
  have hcard_two : 2 ≤ (Combinatorial_Support p).card := by
    have hdisj := T.DisjointComponents p hp
    have hcard_union :
        (p.1 ∪ p.2).card = p.1.card + p.2.card :=
      Finset.card_union_of_disjoint hdisj
    have hpos_left : 0 < p.1.card := Finset.card_pos.2 (T.NonemptyPairs p hp).1
    have hpos_right : 0 < p.2.card := Finset.card_pos.2 (T.NonemptyPairs p hp).2
    dsimp [Combinatorial_Support]
    omega
  omega

/-- The root branch of any binary tree has chain length zero. -/
lemma HaarSystem.chainLength_root
    {β : Type*} [DecidableEq β]
    {T : BinaryTreeWithRootandTops β} :
    chainLength T.RootinBranches = 0 := by
  symm
  exact (ChainToRoot_unique (T := T) T.RootinBranches
    (c := fun _ => T.Root)
    (by rfl)
    (by rfl)
    (by
      intro i hi
      have hi0 : i = 0 := by omega
      simpa [hi0] using T.RootinBranches)
    (by
      intro i hi
      omega)).1









/-- The support of a globally indexed branch is contained in its ambient cell. -/
lemma HaarSystem.Index.branchSupport_subset_ambient_cell
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (i : H.Index) :
    i.branchSupport G H ⊆ i.cell := by
  rcases i with ⟨level, cell, hcell, hsplit, branch⟩
  exact H.haarBranchSupport_subset_cell G branch

omit [MeasurableSpace α] in
/-- The left combinatorial side of a branch is contained in the full Haar branch support. -/
lemma branchSupport_left_subset_haarBranchSupport [DecidableEq (Set α)]
    (p : Finset (Set α) × Finset (Set α)) :
    UnbalancedHaarWavelet.branchSupport p.1 ⊆ haarBranchSupport p := by
  simpa [haarBranchSupport, Combinatorial_Support] using
    branchSupport_mono (Finset.subset_union_left (s₁ := p.1) (s₂ := p.2))

omit [MeasurableSpace α] in
/-- The right combinatorial side of a branch is contained in the full Haar branch support. -/
lemma branchSupport_right_subset_haarBranchSupport [DecidableEq (Set α)]
    (p : Finset (Set α) × Finset (Set α)) :
    UnbalancedHaarWavelet.branchSupport p.2 ⊆ haarBranchSupport p := by
  simpa [haarBranchSupport, Combinatorial_Support] using
    branchSupport_mono (Finset.subset_union_right (s₁ := p.1) (s₂ := p.2))

omit [MeasurableSpace α] in
/-- The Haar branch support is the union of the supports of its left and right sides. -/
lemma haarBranchSupport_eq_union_branchSupport [DecidableEq (Set α)]
    (p : Finset (Set α) × Finset (Set α)) :
    haarBranchSupport p = UnbalancedHaarWavelet.branchSupport p.1 ∪ UnbalancedHaarWavelet.branchSupport p.2 := by
  ext x
  constructor
  · intro hx
    rcases (by
      simpa [haarBranchSupport, branchSupport, Combinatorial_Support] using hx) with
      ⟨s, hs, hxs⟩
    rcases hs with hs₁ | hs₂
    · left
      exact by
        simpa [branchSupport] using
          (show x ∈ ⋃ t ∈ (p.1 : Set (Set α)), t from
            Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs₁, hxs⟩⟩)
    · right
      exact by
        simpa [branchSupport] using
          (show x ∈ ⋃ t ∈ (p.2 : Set (Set α)), t from
            Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs₂, hxs⟩⟩)
  · intro hx
    rcases hx with hx₁ | hx₂
    · exact branchSupport_left_subset_haarBranchSupport p hx₁
    · exact branchSupport_right_subset_haarBranchSupport p hx₂

/-- The set-theoretic supports of the two sides of a branch are disjoint. -/
lemma HaarSystem.branchSupport_components_disjoint
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {level : ℕ} {cell : Set α} {hcell : cell ∈ G.grid.partitions level}
    {hsplit : 2 ≤ (G.childrenFinset level cell).card}
    (p : {r : Finset (Set α) × Finset (Set α) //
      r ∈ (H.binaryRefinement.tree level cell hcell hsplit).Branches}) :
    Disjoint (UnbalancedHaarWavelet.branchSupport p.1.1) (UnbalancedHaarWavelet.branchSupport p.1.2) := by
  classical
  let T := H.binaryRefinement.tree level cell hcell hsplit
  have hp_childs : p.1.1 ⊆ T.Childs ∧ p.1.2 ⊆ T.Childs :=
    T.TreeStructureChilds p.1 p.2
  have hp1_part : ∀ s, s ∈ p.1.1 → s ∈ G.grid.partitions (level + 1) := by
    intro s hs
    exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
      (hp_childs.1 hs) |>.1
  have hp2_part : ∀ s, s ∈ p.1.2 → s ∈ G.grid.partitions (level + 1) := by
    intro s hs
    exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
      (hp_childs.2 hs) |>.1
  exact disjoint_branchSupport_of_finset_disjoint G level p.1.1 p.1.2
    hp1_part hp2_part (T.DisjointComponents p.1 p.2)

/-- Along a long chain, each next support is contained in the previous support. -/
lemma LongChain_to_Root.support_succ_subset
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) {n : ℕ}
    {chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain : LongChain_to_Root G H n chain)
    {k : ℕ} (hk : k < n) :
    haarBranchSupport (chain (k + 1)).1 ⊆ haarBranchSupport (chain k).1 := by
  rcases hchain with ⟨_hzero, _hroot_level, _hmem, _hlevel, _hsingleton, hstep⟩
  rcases hstep k hk with hleft | hright
  · rw [hleft]
    exact branchSupport_left_subset_haarBranchSupport (chain k).1
  · rw [hright]
    exact branchSupport_right_subset_haarBranchSupport (chain k).1

/-- After a degenerate formal node `({cell}, {cell})`, the next support is the whole same
cell, and the remembered grid level advances by one. -/
lemma LongChain_to_Root.support_succ_eq_cell_of_degenerate
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) {n : ℕ}
    {chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain : LongChain_to_Root G H n chain)
    {i level : ℕ} {cell : Set α} (hi : i < n)
    (hcell_i :
      chain i =
        ((({cell} : Finset (Set α)), ({cell} : Finset (Set α))), level)) :
    haarBranchSupport (chain (i + 1)).1 = cell ∧
      (chain (i + 1)).2 = level + 1 := by
  classical
  rcases hchain with ⟨_hzero, _hroot_level, _hmem, hlevel, _hsingleton, hstep⟩
  have hsame : (chain i).1.1 = (chain i).1.2 := by
    rw [hcell_i]
  constructor
  · rcases hstep i hi with hleft | hright
    · calc
        haarBranchSupport (chain (i + 1)).1
            = UnbalancedHaarWavelet.branchSupport (chain i).1.1 := hleft
        _ = UnbalancedHaarWavelet.branchSupport ({cell} : Finset (Set α)) := by
          rw [hcell_i]
        _ = cell := by
          simp [UnbalancedHaarWavelet.branchSupport]
    · calc
        haarBranchSupport (chain (i + 1)).1
            = UnbalancedHaarWavelet.branchSupport (chain i).1.2 := hright
        _ = UnbalancedHaarWavelet.branchSupport ({cell} : Finset (Set α)) := by
          rw [hcell_i]
        _ = cell := by
          simp [UnbalancedHaarWavelet.branchSupport]
  · calc
      (chain (i + 1)).2 = (chain i).2 + 1 := hlevel i hi hsame
      _ = level + 1 := by rw [hcell_i]

/-- If the current node is a genuine binary split, the next support is strictly smaller.
The degenerate case `({cell}, {cell})` is excluded by `hneq`; there the chain advances in
grid level instead of making a proper support decrease. -/
lemma LongChain_to_Root.support_succ_ne_of_nontrivial
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) {n : ℕ}
    {chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain : LongChain_to_Root G H n chain)
    {k : ℕ} (hk : k < n)
    (hneq : (chain k).1.1 ≠ (chain k).1.2) :
    haarBranchSupport (chain (k + 1)).1 ≠ haarBranchSupport (chain k).1 := by
  classical
  rcases hchain with ⟨_hzero, _hroot_level, hmem, _hlevel, _hsingleton, hstep⟩
  rcases hmem k (Nat.le_of_lt hk) with ⟨cell, hcell, hdeg | hsplit_mem⟩
  · rcases hdeg with ⟨_hcard, hleft_eq, hright_eq⟩
    exact (hneq (by rw [hleft_eq, hright_eq])).elim
  · rcases hsplit_mem with ⟨hsplit, hbranch⟩
    rcases hstep k hk with hleft | hright
    · intro heq
      have hμ_ne :
          G.μ (UnbalancedHaarWavelet.branchSupport (chain k).1.1) ≠
            G.μ (haarBranchSupport (chain k).1) :=
        H.measure_ne_of_subset_branchSupport_left G
          ({ val := (chain k).1, property := hbranch } :
            {r : Finset (Set α) × Finset (Set α) //
              r ∈ (H.binaryRefinement.tree (chain k).2 cell hcell hsplit).Branches})
          Set.Subset.rfl
      exact hμ_ne (by rw [← hleft, heq])
    · intro heq
      have hμ_ne :
          G.μ (UnbalancedHaarWavelet.branchSupport (chain k).1.2) ≠
            G.μ (haarBranchSupport (chain k).1) :=
        H.measure_ne_of_subset_branchSupport_right G
          ({ val := (chain k).1, property := hbranch } :
            {r : Finset (Set α) × Finset (Set α) //
              r ∈ (H.binaryRefinement.tree (chain k).2 cell hcell hsplit).Branches})
          Set.Subset.rfl
      exact hμ_ne (by rw [← hright, heq])

/-- Along a long chain, later supports are contained in earlier supports. -/
lemma LongChain_to_Root.support_mono_le
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) {n : ℕ}
    {chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain : LongChain_to_Root G H n chain)
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    haarBranchSupport (chain j).1 ⊆ haarBranchSupport (chain i).1 := by
  induction hij with
  | refl =>
      exact Set.Subset.rfl
  | @step k _ hik =>
      have hkn : k ≤ n := le_trans (Nat.le_succ k) hjn
      have hsucc : haarBranchSupport (chain (k + 1)).1 ⊆ haarBranchSupport (chain k).1 :=
        hchain.support_succ_subset G H (Nat.lt_of_succ_le hjn)
      exact hsucc.trans (hik hkn)

/-- Along a long chain, a later support is properly contained once the interval contains a
genuine binary split.  Purely degenerate steps may advance grid level without changing the
set-theoretic support. -/
lemma LongChain_to_Root.support_mono_of_exists_nontrivial
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) {n : ℕ}
    {chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain : LongChain_to_Root G H n chain)
    {i j : ℕ} (hij : i < j) (hjn : j ≤ n)
    (hsplit : ∃ k, i ≤ k ∧ k < j ∧ (chain k).1.1 ≠ (chain k).1.2) :
    haarBranchSupport (chain j).1 ⊆ haarBranchSupport (chain i).1 ∧
      haarBranchSupport (chain j).1 ≠ haarBranchSupport (chain i).1 := by
  rcases hsplit with ⟨k, hik, hkj, hneq⟩
  constructor
  · exact hchain.support_mono_le G H hij.le hjn
  · intro heq
    have hk_lt_n : k < n := lt_of_lt_of_le hkj hjn
    have hsucc_ne :=
      hchain.support_succ_ne_of_nontrivial G H hk_lt_n hneq
    have hsucc_sub :=
      hchain.support_succ_subset G H hk_lt_n
    have hk_le_n : k ≤ n := (Nat.le_of_lt hkj).trans hjn
    have hk_sub_i :
        haarBranchSupport (chain k).1 ⊆ haarBranchSupport (chain i).1 :=
      hchain.support_mono_le G H hik hk_le_n
    have hk1_le_j : k + 1 ≤ j := Nat.succ_le_of_lt hkj
    have hj_sub_k1 :
        haarBranchSupport (chain j).1 ⊆ haarBranchSupport (chain (k + 1)).1 :=
      hchain.support_mono_le G H hk1_le_j hjn
    have hi_sub_k1 :
        haarBranchSupport (chain i).1 ⊆ haarBranchSupport (chain (k + 1)).1 := by
      simpa [← heq] using hj_sub_k1
    have hk_sub_k1 :
        haarBranchSupport (chain k).1 ⊆ haarBranchSupport (chain (k + 1)).1 :=
      hk_sub_i.trans hi_sub_k1
    exact hsucc_ne (Set.Subset.antisymm hsucc_sub hk_sub_k1)

/-- The final support of a long chain is nonempty. -/
lemma LongChain_to_Root.final_support_nonempty
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) {n : ℕ}
    {chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain : LongChain_to_Root G H n chain) :
    (haarBranchSupport (chain n).1).Nonempty := by
  classical
  rcases hchain with ⟨_hzero, _hroot_level, hmem, _hlevel, _hsingleton, _hstep⟩
  rcases hmem n le_rfl with ⟨cell, hcell, hdeg | hsplit_mem⟩
  · rcases hdeg with ⟨_hcard, hleft_eq, _hright_eq⟩
    obtain ⟨x, hx⟩ := G.partition_nonempty (chain n).2 cell hcell
    refine ⟨x, ?_⟩
    rw [haarBranchSupport, branchSupport, Combinatorial_Support]
    exact Set.mem_iUnion.2
      ⟨cell, Set.mem_iUnion.2
        ⟨Finset.mem_union_left (chain n).1.2 (by rw [hleft_eq]; simp), hx⟩⟩
  · rcases hsplit_mem with ⟨hsplit, hbranch⟩
    let T := H.binaryRefinement.tree (chain n).2 cell hcell hsplit
    obtain ⟨s, hs⟩ := (T.NonemptyPairs (chain n).1 hbranch).1
    have hs_child : s ∈ T.Childs :=
      (T.TreeStructureChilds (chain n).1 hbranch).1 hs
    have hs_part : s ∈ G.grid.partitions ((chain n).2 + 1) :=
      ((H.binaryRefinement.childs_are_children (chain n).2 cell hcell hsplit s).1
        hs_child).1
    obtain ⟨x, hx⟩ := G.partition_nonempty ((chain n).2 + 1) s hs_part
    exact ⟨x, by
      rw [haarBranchSupport, branchSupport, Combinatorial_Support]
      exact Set.mem_iUnion.2
        ⟨s, Set.mem_iUnion.2
          ⟨Finset.mem_union_left (chain n).1.2 hs, hx⟩⟩⟩

/-- If a member of a long chain at level `level` has support exactly a partition cell
`cell` at that level, then it is the canonical representative of that cell: either the
formal degenerate node `({cell}, {cell})`, or the root of the binary refinement tree over
`cell`. -/
lemma LongChain_to_Root.eq_degenerate_or_root_of_support_eq_cell
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) {n : ℕ}
    {chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain : LongChain_to_Root G H n chain)
    {i level : ℕ} {cell : Set α}
    (hi : i ≤ n) (hlevel_i : (chain i).2 = level)
    (hcell : cell ∈ G.grid.partitions level)
    (hsupp : haarBranchSupport (chain i).1 = cell) :
    ((G.childrenFinset level cell).card = 1 ∧
        chain i =
          ((({cell} : Finset (Set α)), ({cell} : Finset (Set α))), level)) ∨
      ∃ (hsplit : 2 ≤ (G.childrenFinset level cell).card),
        chain i = ((H.binaryRefinement.tree level cell hcell hsplit).Root, level) := by
  classical
  rcases hchain with ⟨_hzero, _hroot_level, hmem, _hlevel, _hsingleton, _hstep⟩
  subst level
  rcases hmem i hi with ⟨c, hc, hdeg | hsplit_mem⟩
  · rcases hdeg with ⟨hcard, hleft_eq, hright_eq⟩
    have hsupp_c : haarBranchSupport (chain i).1 = c := by
      simp [haarBranchSupport, Combinatorial_Support, UnbalancedHaarWavelet.branchSupport]
      rw [hleft_eq, hright_eq]
      simp [UnbalancedHaarWavelet.branchSupport]
    have hc_eq : c = cell := by
      by_contra hne
      have hdisj : Disjoint c cell :=
        G.grid.disjoint (chain i).2 c cell hc hcell hne
      obtain ⟨x, hx⟩ := G.partition_nonempty (chain i).2 cell hcell
      have hx_support : x ∈ haarBranchSupport (chain i).1 := by
        simpa [hsupp] using hx
      exact (Set.disjoint_left.mp hdisj (by simpa [hsupp_c] using hx_support) hx).elim
    left
    constructor
    · simpa [hc_eq] using hcard
    · ext <;> simp [hleft_eq, hright_eq, hc_eq]
  · rcases hsplit_mem with ⟨hsplit, hbranch⟩
    have hsub_c : haarBranchSupport (chain i).1 ⊆ c :=
      H.haarBranchSupport_subset_cell G
        ({ val := (chain i).1, property := hbranch } :
          {r : Finset (Set α) × Finset (Set α) //
            r ∈ (H.binaryRefinement.tree (chain i).2 c hc hsplit).Branches})
    have hc_eq : c = cell := by
      by_contra hne
      have hdisj : Disjoint c cell :=
        G.grid.disjoint (chain i).2 c cell hc hcell hne
      obtain ⟨x, hx⟩ := G.partition_nonempty (chain i).2 cell hcell
      exact (Set.disjoint_left.mp hdisj (hsub_c (by simpa [hsupp] using hx)) hx).elim
    subst c
    have hbranch_level :
        (chain i).1 ∈
          (H.binaryRefinement.tree (chain i).2 cell hcell hsplit).Branches :=
      hbranch
    have hroot_support :
        haarBranchSupport (H.binaryRefinement.tree (chain i).2 cell hcell hsplit).Root = cell :=
      H.haarBranchSupport_root_eq_cell G hsplit
    have hroot_eq :
        (chain i).1 = (H.binaryRefinement.tree (chain i).2 cell hcell hsplit).Root := by
      have hsame :=
        (H.haarBranchSupport_eq_iff_eq_same_tree G (chain i).2 cell hcell hsplit
          ({ val := (chain i).1, property := hbranch_level } :
            {r : Finset (Set α) × Finset (Set α) //
              r ∈ (H.binaryRefinement.tree (chain i).2 cell hcell hsplit).Branches})
          ({ val := (H.binaryRefinement.tree (chain i).2 cell hcell hsplit).Root,
              property :=
                (H.binaryRefinement.tree (chain i).2 cell hcell hsplit).RootinBranches } :
            {r : Finset (Set α) × Finset (Set α) //
              r ∈ (H.binaryRefinement.tree (chain i).2 cell hcell hsplit).Branches})).1
      exact congrArg Subtype.val (hsame (by rw [hsupp, hroot_support]))
    right
    exact ⟨hsplit, by ext <;> simp [hroot_eq]⟩

/-- A long-chain element whose support is exactly a grid cell has a unique canonical
representative at the remembered level. -/
lemma LongChain_to_Root.eq_of_support_eq_partition_cell
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) {m n : ℕ}
    {chain₁ chain₂ : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain₁ : LongChain_to_Root G H m chain₁)
    (hchain₂ : LongChain_to_Root G H n chain₂)
    {i j level : ℕ} {cell : Set α}
    (hi : i ≤ m) (hj : j ≤ n)
    (hlevel₁ : (chain₁ i).2 = level)
    (hlevel₂ : (chain₂ j).2 = level)
    (hcell : cell ∈ G.grid.partitions level)
    (hsupp₁ : haarBranchSupport (chain₁ i).1 = cell)
    (hsupp₂ : haarBranchSupport (chain₂ j).1 = cell) :
    chain₁ i = chain₂ j := by
  classical
  rcases hchain₁.eq_degenerate_or_root_of_support_eq_cell G H hi hlevel₁ hcell hsupp₁ with
    hdeg₁ | hroot₁
  · rcases hchain₂.eq_degenerate_or_root_of_support_eq_cell G H hj hlevel₂ hcell hsupp₂ with
      hdeg₂ | hroot₂
    · rw [hdeg₁.2, hdeg₂.2]
    · rcases hroot₂ with ⟨hsplit₂, _hroot₂⟩
      omega
  · rcases hroot₁ with ⟨hsplit₁, hroot₁⟩
    rcases hchain₂.eq_degenerate_or_root_of_support_eq_cell G H hj hlevel₂ hcell hsupp₂ with
      hdeg₂ | hroot₂
    · omega
    · rcases hroot₂ with ⟨hsplit₂, hroot₂⟩
      have hsplit_eq : hsplit₁ = hsplit₂ := by
        apply Subsingleton.elim
      rw [hroot₁, hroot₂, hsplit_eq]

/-- Two long chains start at the same canonical representative of the root cell. -/
lemma LongChain_to_Root.start_eq
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {m n : ℕ}
    {chain₁ chain₂ : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain₁ : LongChain_to_Root G H m chain₁)
    (hchain₂ : LongChain_to_Root G H n chain₂) :
    chain₁ 0 = chain₂ 0 := by
  classical
  rcases hchain₁ with ⟨hzero₁, hroot_level₁, hmem₁, hlevel₁, hsingle₁, hstep₁⟩
  rcases hchain₂ with ⟨hzero₂, hroot_level₂, hmem₂, hlevel₂, hsingle₂, hstep₂⟩
  have hchain₁' : LongChain_to_Root G H m chain₁ :=
    ⟨hzero₁, hroot_level₁, hmem₁, hlevel₁, hsingle₁, hstep₁⟩
  have hchain₂' : LongChain_to_Root G H n chain₂ :=
    ⟨hzero₂, hroot_level₂, hmem₂, hlevel₂, hsingle₂, hstep₂⟩
  have hcell : Set.univ ∈ G.grid.partitions 0 := by
    simp [G.grid.first_partition_eq_univ]
  exact hchain₁'.eq_of_support_eq_partition_cell G H hchain₂'
    (Nat.zero_le m) (Nat.zero_le n) hroot_level₁ hroot_level₂ hcell hzero₁ hzero₂

/-- Equality of the two stored sides in a long-chain element characterizes the formal
degenerate node. -/
lemma LongChain_to_Root.eq_degenerate_of_components_eq
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) {n : ℕ}
    {chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain : LongChain_to_Root G H n chain)
    {i : ℕ} (hi : i ≤ n)
    (hsame : (chain i).1.1 = (chain i).1.2) :
    ∃ cell : Set α, ∃ hcell : cell ∈ G.grid.partitions (chain i).2,
      (G.childrenFinset (chain i).2 cell).card = 1 ∧
        chain i =
          ((({cell} : Finset (Set α)), ({cell} : Finset (Set α))), (chain i).2) := by
  classical
  rcases hchain with ⟨_hzero, _hroot_level, hmem, _hlevel, _hsingleton, _hstep⟩
  rcases hmem i hi with ⟨cell, hcell, hdeg | hsplit_mem⟩
  · rcases hdeg with ⟨hcard, hleft, hright⟩
    exact ⟨cell, hcell, hcard, by ext <;> simp [hleft, hright]⟩
  · rcases hsplit_mem with ⟨hsplit, hbranch⟩
    let T := H.binaryRefinement.tree (chain i).2 cell hcell hsplit
    have hnonempty : (chain i).1.1.Nonempty := (T.NonemptyPairs (chain i).1 hbranch).1
    obtain ⟨x, hx⟩ := hnonempty
    have hx_right : x ∈ (chain i).1.2 := by
      simpa [hsame] using hx
    exact (Finset.disjoint_left.mp (T.DisjointComponents (chain i).1 hbranch) hx hx_right).elim

/-- If two long chains agree at a degenerate node, then they agree at the next node. -/
lemma LongChain_to_Root.next_eq_of_degenerate_prev
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {m n i : ℕ}
    {chain₁ chain₂ : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain₁ : LongChain_to_Root G H m chain₁)
    (hchain₂ : LongChain_to_Root G H n chain₂)
    (hi_pos : 0 < i) (him : i ≤ m) (hin : i ≤ n)
    (hprev : chain₁ (i - 1) = chain₂ (i - 1))
    (hsame : (chain₁ (i - 1)).1.1 = (chain₁ (i - 1)).1.2) :
    chain₁ i = chain₂ i := by
  classical
  have hpred_add : i - 1 + 1 = i := Nat.sub_add_cancel hi_pos
  rcases hchain₁.eq_degenerate_of_components_eq G H (by omega) hsame with
    ⟨cell, hcell, hcard, hdeg₁⟩
  have hdeg₂ :
      chain₂ (i - 1) =
        ((({cell} : Finset (Set α)), ({cell} : Finset (Set α))), (chain₁ (i - 1)).2) := by
    rw [← hprev]
    exact hdeg₁
  have hsupp₁ :=
    hchain₁.support_succ_eq_cell_of_degenerate G H (by omega) hdeg₁
  have hsupp₂ :=
    hchain₂.support_succ_eq_cell_of_degenerate G H (by omega) hdeg₂
  have hcell_next : cell ∈ G.grid.partitions ((chain₁ (i - 1)).2 + 1) := by
    obtain ⟨s, hs_child, hcell_eq_s⟩ :=
      G.eq_only_child_of_children_card_eq_one (chain₁ (i - 1)).2 cell hcard hcell
    simpa [hcell_eq_s] using hs_child.1
  exact hchain₁.eq_of_support_eq_partition_cell G H hchain₂ him hin
    (by simpa [hpred_add] using hsupp₁.2)
    (by simpa [hpred_add] using hsupp₂.2)
    hcell_next
    (by simpa [hpred_add] using hsupp₁.1)
    (by simpa [hpred_add] using hsupp₂.1)

/--
The left side of a nontrivial branch with at least two child cells cannot itself
be a single partition cell.

This prevents a genuinely grouped branch support from being mistaken for one
node of the original grid.
-/
lemma HaarSystem.branchSupport_left_ne_partition_cell_of_two_le_card
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {level : ℕ} {cell : Set α} {hcell : cell ∈ G.grid.partitions level}
    {hsplit : 2 ≤ (G.childrenFinset level cell).card}
    {p : Finset (Set α) × Finset (Set α)}
    (hp : p ∈ (H.binaryRefinement.tree level cell hcell hsplit).Branches)
    (hcard : 2 ≤ p.1.card)
    {k : ℕ} {c : Set α} (hc : c ∈ G.grid.partitions k) :
    UnbalancedHaarWavelet.branchSupport p.1 ≠ c := by
  classical
  let T := H.binaryRefinement.tree level cell hcell hsplit
  intro hsupport
  have hp_childs : p.1 ⊆ T.Childs ∧ p.2 ⊆ T.Childs :=
    T.TreeStructureChilds p hp
  have hpart_left :
      ∀ s, s ∈ p.1 → s ∈ G.grid.partitions (level + 1) := by
    intro s hs
    exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
      (hp_childs.1 hs) |>.1
  have hpart_right :
      ∀ s, s ∈ p.2 → s ∈ G.grid.partitions (level + 1) := by
    intro s hs
    exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
      (hp_childs.2 hs) |>.1
  by_cases hk_le : k ≤ level
  · have hleft_nonempty : p.1.Nonempty := (T.NonemptyPairs p hp).1
    have hright_nonempty : p.2.Nonempty := (T.NonemptyPairs p hp).2
    obtain ⟨s, hs⟩ := hleft_nonempty
    obtain ⟨r, hr⟩ := hright_nonempty
    obtain ⟨x, hx⟩ := G.partition_nonempty (level + 1) s (hpart_left s hs)
    have hx_c : x ∈ c := by
      have hx_support : x ∈ UnbalancedHaarWavelet.branchSupport p.1 := by
        exact Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs, hx⟩⟩
      simpa [hsupport] using hx_support
    have hx_cell : x ∈ cell :=
      ((H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
        (hp_childs.1 hs)).2 hx
    have hcell_sub_c : cell ⊆ c := by
      rcases G.partition_subset_or_disjoint_of_le k level hk_le c hc cell hcell with hsub | hdisj
      · exact hsub
      · exact False.elim ((Set.disjoint_left.mp hdisj) hx_cell hx_c)
    obtain ⟨y, hy⟩ := G.partition_nonempty (level + 1) r (hpart_right r hr)
    have hy_c : y ∈ c := hcell_sub_c
      (((H.binaryRefinement.childs_are_children level cell hcell hsplit r).1
        (hp_childs.2 hr)).2 hy)
    have hy_support : y ∈ UnbalancedHaarWavelet.branchSupport p.1 := by
      simpa [hsupport] using hy_c
    rcases (by
      simpa [UnbalancedHaarWavelet.branchSupport] using hy_support) with
      ⟨t, ht, hyt⟩
    have htr_ne : t ≠ r := by
      intro htr
      have hr_left : r ∈ p.1 := by simpa [htr] using ht
      exact (Finset.disjoint_left.mp (T.DisjointComponents p hp) hr_left hr).elim
    have hdisj_tr : Disjoint t r :=
      G.grid.disjoint (level + 1) t r (hpart_left t ht) (hpart_right r hr) htr_ne
    exact (Set.disjoint_left.mp hdisj_tr hyt hy).elim
  · have hle_k : level + 1 ≤ k := by omega
    have htwo : 1 < p.1.card := by omega
    rcases Finset.one_lt_card.mp htwo with ⟨s, hs, t, ht, hst_ne⟩
    obtain ⟨x, hx⟩ := G.partition_nonempty (level + 1) s (hpart_left s hs)
    obtain ⟨y, hy⟩ := G.partition_nonempty (level + 1) t (hpart_left t ht)
    have hx_c : x ∈ c := by
      have hx_support : x ∈ UnbalancedHaarWavelet.branchSupport p.1 :=
        Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs, hx⟩⟩
      simpa [hsupport] using hx_support
    have hy_c : y ∈ c := by
      have hy_support : y ∈ UnbalancedHaarWavelet.branchSupport p.1 :=
        Set.mem_iUnion.2 ⟨t, Set.mem_iUnion.2 ⟨ht, hy⟩⟩
      simpa [hsupport] using hy_support
    have hc_sub_s : c ⊆ s := by
      rcases G.partition_subset_or_disjoint_of_le (level + 1) k hle_k s (hpart_left s hs) c hc with
        hsub | hdisj
      · exact hsub
      · exact False.elim ((Set.disjoint_left.mp hdisj) hx_c hx)
    have hc_sub_t : c ⊆ t := by
      rcases G.partition_subset_or_disjoint_of_le (level + 1) k hle_k t (hpart_left t ht) c hc with
        hsub | hdisj
      · exact hsub
      · exact False.elim ((Set.disjoint_left.mp hdisj) hy_c hy)
    obtain ⟨z, hz⟩ := G.partition_nonempty k c hc
    have hdisj_st : Disjoint s t :=
      G.grid.disjoint (level + 1) s t (hpart_left s hs) (hpart_left t ht) hst_ne
    exact (Set.disjoint_left.mp hdisj_st (hc_sub_s hz) (hc_sub_t hz)).elim

/--
The right side of a nontrivial branch with at least two child cells cannot
itself be a single partition cell.

This is the right-hand analogue of
`HaarSystem.branchSupport_left_ne_partition_cell_of_two_le_card`.
-/
lemma HaarSystem.branchSupport_right_ne_partition_cell_of_two_le_card
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {level : ℕ} {cell : Set α} {hcell : cell ∈ G.grid.partitions level}
    {hsplit : 2 ≤ (G.childrenFinset level cell).card}
    {p : Finset (Set α) × Finset (Set α)}
    (hp : p ∈ (H.binaryRefinement.tree level cell hcell hsplit).Branches)
    (hcard : 2 ≤ p.2.card)
    {k : ℕ} {c : Set α} (hc : c ∈ G.grid.partitions k) :
    UnbalancedHaarWavelet.branchSupport p.2 ≠ c := by
  classical
  let T := H.binaryRefinement.tree level cell hcell hsplit
  intro hsupport
  have hp_childs : p.1 ⊆ T.Childs ∧ p.2 ⊆ T.Childs :=
    T.TreeStructureChilds p hp
  have hpart_left :
      ∀ s, s ∈ p.1 → s ∈ G.grid.partitions (level + 1) := by
    intro s hs
    exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
      (hp_childs.1 hs) |>.1
  have hpart_right :
      ∀ s, s ∈ p.2 → s ∈ G.grid.partitions (level + 1) := by
    intro s hs
    exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
      (hp_childs.2 hs) |>.1
  by_cases hk_le : k ≤ level
  · have hleft_nonempty : p.1.Nonempty := (T.NonemptyPairs p hp).1
    have hright_nonempty : p.2.Nonempty := (T.NonemptyPairs p hp).2
    obtain ⟨r, hr⟩ := hleft_nonempty
    obtain ⟨s, hs⟩ := hright_nonempty
    obtain ⟨x, hx⟩ := G.partition_nonempty (level + 1) s (hpart_right s hs)
    have hx_c : x ∈ c := by
      have hx_support : x ∈ UnbalancedHaarWavelet.branchSupport p.2 := by
        exact Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs, hx⟩⟩
      simpa [hsupport] using hx_support
    have hx_cell : x ∈ cell :=
      ((H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
        (hp_childs.2 hs)).2 hx
    have hcell_sub_c : cell ⊆ c := by
      rcases G.partition_subset_or_disjoint_of_le k level hk_le c hc cell hcell with hsub | hdisj
      · exact hsub
      · exact False.elim ((Set.disjoint_left.mp hdisj) hx_cell hx_c)
    obtain ⟨y, hy⟩ := G.partition_nonempty (level + 1) r (hpart_left r hr)
    have hy_c : y ∈ c := hcell_sub_c
      (((H.binaryRefinement.childs_are_children level cell hcell hsplit r).1
        (hp_childs.1 hr)).2 hy)
    have hy_support : y ∈ UnbalancedHaarWavelet.branchSupport p.2 := by
      simpa [hsupport] using hy_c
    rcases (by
      simpa [UnbalancedHaarWavelet.branchSupport] using hy_support) with
      ⟨t, ht, hyt⟩
    have hrt_ne : r ≠ t := by
      intro hrt
      have hr_right : r ∈ p.2 := by simpa [hrt] using ht
      exact (Finset.disjoint_left.mp (T.DisjointComponents p hp) hr hr_right).elim
    have hdisj_rt : Disjoint r t :=
      G.grid.disjoint (level + 1) r t (hpart_left r hr) (hpart_right t ht) hrt_ne
    exact (Set.disjoint_left.mp hdisj_rt hy hyt).elim
  · have hle_k : level + 1 ≤ k := by omega
    have htwo : 1 < p.2.card := by omega
    rcases Finset.one_lt_card.mp htwo with ⟨s, hs, t, ht, hst_ne⟩
    obtain ⟨x, hx⟩ := G.partition_nonempty (level + 1) s (hpart_right s hs)
    obtain ⟨y, hy⟩ := G.partition_nonempty (level + 1) t (hpart_right t ht)
    have hx_c : x ∈ c := by
      have hx_support : x ∈ UnbalancedHaarWavelet.branchSupport p.2 :=
        Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs, hx⟩⟩
      simpa [hsupport] using hx_support
    have hy_c : y ∈ c := by
      have hy_support : y ∈ UnbalancedHaarWavelet.branchSupport p.2 :=
        Set.mem_iUnion.2 ⟨t, Set.mem_iUnion.2 ⟨ht, hy⟩⟩
      simpa [hsupport] using hy_support
    have hc_sub_s : c ⊆ s := by
      rcases G.partition_subset_or_disjoint_of_le (level + 1) k hle_k s (hpart_right s hs) c hc with
        hsub | hdisj
      · exact hsub
      · exact False.elim ((Set.disjoint_left.mp hdisj) hx_c hx)
    have hc_sub_t : c ⊆ t := by
      rcases G.partition_subset_or_disjoint_of_le (level + 1) k hle_k t (hpart_right t ht) c hc with
        hsub | hdisj
      · exact hsub
      · exact False.elim ((Set.disjoint_left.mp hdisj) hy_c hy)
    obtain ⟨z, hz⟩ := G.partition_nonempty k c hc
    have hdisj_st : Disjoint s t :=
      G.grid.disjoint (level + 1) s t (hpart_right s hs) (hpart_right t ht) hst_ne
    exact (Set.disjoint_left.mp hdisj_st (hc_sub_s hz) (hc_sub_t hz)).elim

/--
If the same sufficiently nontrivial branch appears in two binary refinement
trees, then the two ambient grid levels are equal.

The cardinality assumption rules out degenerate singleton supports, where the
same set can be viewed at consecutive levels.
-/
lemma HaarSystem.branch_level_eq_of_same_pair_two_le_support
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {level level' : ℕ} {cell cell' : Set α}
    {hcell : cell ∈ G.grid.partitions level}
    {hcell' : cell' ∈ G.grid.partitions level'}
    {hsplit : 2 ≤ (G.childrenFinset level cell).card}
    {hsplit' : 2 ≤ (G.childrenFinset level' cell').card}
    {q : Finset (Set α) × Finset (Set α)}
    (hq : q ∈ (H.binaryRefinement.tree level cell hcell hsplit).Branches)
    (hq' : q ∈ (H.binaryRefinement.tree level' cell' hcell' hsplit').Branches)
    (hcard : 2 ≤ (Combinatorial_Support q).card) :
    level' = level := by
  classical
  let T := H.binaryRefinement.tree level cell hcell hsplit
  let T' := H.binaryRefinement.tree level' cell' hcell' hsplit'
  have hq_childs : q.1 ⊆ T.Childs ∧ q.2 ⊆ T.Childs :=
    T.TreeStructureChilds q hq
  have hq'_childs : q.1 ⊆ T'.Childs ∧ q.2 ⊆ T'.Childs :=
    T'.TreeStructureChilds q hq'
  have hpart :
      ∀ s, s ∈ Combinatorial_Support q → s ∈ G.grid.partitions (level + 1) := by
    intro s hs
    rcases Finset.mem_union.mp (by simpa [Combinatorial_Support] using hs) with hs1 | hs2
    · exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
        (hq_childs.1 hs1) |>.1
    · exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
        (hq_childs.2 hs2) |>.1
  have hpart' :
      ∀ s, s ∈ Combinatorial_Support q → s ∈ G.grid.partitions (level' + 1) := by
    intro s hs
    rcases Finset.mem_union.mp (by simpa [Combinatorial_Support] using hs) with hs1 | hs2
    · exact (H.binaryRefinement.childs_are_children level' cell' hcell' hsplit' s).1
        (hq'_childs.1 hs1) |>.1
    · exact (H.binaryRefinement.childs_are_children level' cell' hcell' hsplit' s).1
        (hq'_childs.2 hs2) |>.1
  have hsupp_sub_cell : haarBranchSupport q ⊆ cell :=
    H.haarBranchSupport_subset_cell G
      ({ val := q, property := hq } :
        {r : Finset (Set α) × Finset (Set α) //
          r ∈ (H.binaryRefinement.tree level cell hcell hsplit).Branches})
  have hsupp_sub_cell' : haarBranchSupport q ⊆ cell' :=
    H.haarBranchSupport_subset_cell G
      ({ val := q, property := hq' } :
        {r : Finset (Set α) × Finset (Set α) //
          r ∈ (H.binaryRefinement.tree level' cell' hcell' hsplit').Branches})
  have hsupp_nonempty : (Combinatorial_Support q).Nonempty := by
    obtain ⟨s, hs⟩ := (T.NonemptyPairs q hq).1
    exact ⟨s, by
      dsimp [Combinatorial_Support]
      exact Finset.mem_union_left q.2 hs⟩
  have hsupport_point : ∃ x, x ∈ cell ∧ x ∈ cell' := by
    obtain ⟨s, hs⟩ := hsupp_nonempty
    obtain ⟨x, hx⟩ := G.partition_nonempty (level + 1) s (hpart s hs)
    have hx_support : x ∈ haarBranchSupport q := by
      simpa [haarBranchSupport, UnbalancedHaarWavelet.branchSupport] using
        (show x ∈ ⋃ t ∈ ((Combinatorial_Support q : Finset (Set α)) : Set (Set α)), t from
          Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs, hx⟩⟩)
    exact ⟨x, hsupp_sub_cell hx_support, hsupp_sub_cell' hx_support⟩
  rcases lt_trichotomy level level' with hlt | heq | hgt
  · have hcell'_sub_cell : cell' ⊆ cell := by
      rcases G.partition_subset_or_disjoint_of_le level level' hlt.le
          cell hcell cell' hcell' with hsub | hdisj
      · exact hsub
      · rcases hsupport_point with ⟨x, hx, hx'⟩
        exact False.elim ((Set.disjoint_left.mp hdisj) hx' hx)
    obtain ⟨c, hc_child, hcell'_sub_c⟩ :=
      G.exists_child_containing_of_lt level level' hlt cell hcell cell' hcell' hcell'_sub_cell
    have hsupport_sub_c : haarBranchSupport q ⊆ c :=
      hsupp_sub_cell'.trans hcell'_sub_c
    have hs_single : Combinatorial_Support q ⊆ {c} := by
      intro s hs
      have hs_part := hpart s hs
      have hs_sub_c : s ⊆ c := by
        intro x hx
        exact hsupport_sub_c
          (by
            simpa [haarBranchSupport, UnbalancedHaarWavelet.branchSupport] using
              (show x ∈ ⋃ t ∈ ((Combinatorial_Support q : Finset (Set α)) : Set (Set α)), t from
                Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs, hx⟩⟩))
      have hsc : s = c := by
        by_contra hne
        have hdisj : Disjoint s c :=
          G.grid.disjoint (level + 1) s c hs_part hc_child.1 hne
        obtain ⟨x, hx⟩ := G.partition_nonempty (level + 1) s hs_part
        exact (Set.disjoint_left.mp hdisj hx (hs_sub_c hx)).elim
      simpa [hsc]
    have hcard_le_one : (Combinatorial_Support q).card ≤ 1 := by
      simpa using Finset.card_le_card hs_single
    omega
  · exact heq.symm
  · have hcell_sub_cell' : cell ⊆ cell' := by
      rcases G.partition_subset_or_disjoint_of_le level' level hgt.le
          cell' hcell' cell hcell with hsub | hdisj
      · exact hsub
      · rcases hsupport_point with ⟨x, hx, hx'⟩
        exact False.elim ((Set.disjoint_left.mp hdisj) hx hx')
    obtain ⟨c, hc_child, hcell_sub_c⟩ :=
      G.exists_child_containing_of_lt level' level hgt cell' hcell' cell hcell hcell_sub_cell'
    have hsupport_sub_c : haarBranchSupport q ⊆ c :=
      hsupp_sub_cell.trans hcell_sub_c
    have hs_single : Combinatorial_Support q ⊆ {c} := by
      intro s hs
      have hs_part := hpart' s hs
      have hs_sub_c : s ⊆ c := by
        intro x hx
        exact hsupport_sub_c
          (by
            simpa [haarBranchSupport, UnbalancedHaarWavelet.branchSupport] using
              (show x ∈ ⋃ t ∈ ((Combinatorial_Support q : Finset (Set α)) : Set (Set α)), t from
                Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs, hx⟩⟩))
      have hsc : s = c := by
        by_contra hne
        have hdisj : Disjoint s c :=
          G.grid.disjoint (level' + 1) s c hs_part hc_child.1 hne
        obtain ⟨x, hx⟩ := G.partition_nonempty (level' + 1) s hs_part
        exact (Set.disjoint_left.mp hdisj hx (hs_sub_c hx)).elim
      simpa [hsc]
    have hcard_le_one : (Combinatorial_Support q).card ≤ 1 := by
      simpa using Finset.card_le_card hs_single
    omega

/-- If two long chains split from the same branch by taking opposite sides, then their final
branch supports are disjoint. -/
theorem LongChain_to_Root.disjoint_final_of_split_left_right
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {m n i : ℕ}
    {chain₁ chain₂ : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain₁ : LongChain_to_Root G H m chain₁)
    (hchain₂ : LongChain_to_Root G H n chain₂)
    (hi_pos : 0 < i) (him : i ≤ m) (hin : i ≤ n)
    (hprev : chain₁ (i - 1) = chain₂ (i - 1))
    (hprev_nontrivial : (chain₁ (i - 1)).1.1 ≠ (chain₁ (i - 1)).1.2)
    (hleft :
      haarBranchSupport (chain₁ i).1 =
        UnbalancedHaarWavelet.branchSupport (chain₁ (i - 1)).1.1)
    (hright :
      haarBranchSupport (chain₂ i).1 =
        UnbalancedHaarWavelet.branchSupport (chain₂ (i - 1)).1.2) :
    Disjoint (haarBranchSupport (chain₁ m).1) (haarBranchSupport (chain₂ n).1) := by
  classical
  rcases hchain₁ with ⟨hzero₁, hroot_level₁, hmem₁, hlevel₁, hsingle₁, hstep₁⟩
  have hchain₁' : LongChain_to_Root G H m chain₁ :=
    ⟨hzero₁, hroot_level₁, hmem₁, hlevel₁, hsingle₁, hstep₁⟩
  have hchain₂' : LongChain_to_Root G H n chain₂ := hchain₂
  rcases hmem₁ (i - 1) (by omega) with ⟨cell, hcell, hdeg | hsplit_mem⟩
  · rcases hdeg with ⟨_hcard, hleft_eq, hright_eq⟩
    exact (hprev_nontrivial (by rw [hleft_eq, hright_eq])).elim
  · rcases hsplit_mem with ⟨hsplit, hbranch_prev⟩
    have hside_disj :
        Disjoint (UnbalancedHaarWavelet.branchSupport (chain₁ (i - 1)).1.1)
          (UnbalancedHaarWavelet.branchSupport (chain₁ (i - 1)).1.2) := by
      simpa using
        H.branchSupport_components_disjoint G
          ({ val := (chain₁ (i - 1)).1, property := hbranch_prev } :
            {r : Finset (Set α) × Finset (Set α) //
              r ∈ (H.binaryRefinement.tree (chain₁ (i - 1)).2 cell hcell hsplit).Branches})
    have hdisj_i :
        Disjoint (haarBranchSupport (chain₁ i).1) (haarBranchSupport (chain₂ i).1) := by
      rw [hleft, hright, ← hprev]
      exact hside_disj
    have hsub₁ :
        haarBranchSupport (chain₁ m).1 ⊆ haarBranchSupport (chain₁ i).1 :=
      hchain₁'.support_mono_le G H him le_rfl
    have hsub₂ :
        haarBranchSupport (chain₂ n).1 ⊆ haarBranchSupport (chain₂ i).1 :=
      hchain₂'.support_mono_le G H hin le_rfl
    exact (hdisj_i.mono_left hsub₁).mono_right hsub₂

/-- Symmetric version: the first chain takes the right side and the second takes the left side. -/
theorem LongChain_to_Root.disjoint_final_of_split_right_left
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {m n i : ℕ}
    {chain₁ chain₂ : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain₁ : LongChain_to_Root G H m chain₁)
    (hchain₂ : LongChain_to_Root G H n chain₂)
    (hi_pos : 0 < i) (him : i ≤ m) (hin : i ≤ n)
    (hprev : chain₁ (i - 1) = chain₂ (i - 1))
    (hprev_nontrivial : (chain₁ (i - 1)).1.1 ≠ (chain₁ (i - 1)).1.2)
    (hright :
      haarBranchSupport (chain₁ i).1 =
        UnbalancedHaarWavelet.branchSupport (chain₁ (i - 1)).1.2)
    (hleft :
      haarBranchSupport (chain₂ i).1 =
        UnbalancedHaarWavelet.branchSupport (chain₂ (i - 1)).1.1) :
    Disjoint (haarBranchSupport (chain₁ m).1) (haarBranchSupport (chain₂ n).1) := by
  classical
  have hprev_nontrivial₂ : (chain₂ (i - 1)).1.1 ≠ (chain₂ (i - 1)).1.2 := by
    simpa [← hprev] using hprev_nontrivial
  have hdisj :=
    LongChain_to_Root.disjoint_final_of_split_left_right
      G H hchain₂ hchain₁ hi_pos hin him hprev.symm hprev_nontrivial₂
      hleft (by simpa [hprev] using hright)
  exact hdisj.symm

/-- Opposite choices after a common genuine branch cannot lead to the same final node. -/
lemma LongChain_to_Root.ne_final_of_split_left_right
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {m n i : ℕ}
    {chain₁ chain₂ : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain₁ : LongChain_to_Root G H m chain₁)
    (hchain₂ : LongChain_to_Root G H n chain₂)
    (hi_pos : 0 < i) (him : i ≤ m) (hin : i ≤ n)
    (hprev : chain₁ (i - 1) = chain₂ (i - 1))
    (hprev_nontrivial : (chain₁ (i - 1)).1.1 ≠ (chain₁ (i - 1)).1.2)
    (hleft :
      haarBranchSupport (chain₁ i).1 =
        UnbalancedHaarWavelet.branchSupport (chain₁ (i - 1)).1.1)
    (hright :
      haarBranchSupport (chain₂ i).1 =
        UnbalancedHaarWavelet.branchSupport (chain₂ (i - 1)).1.2) :
    chain₁ m ≠ chain₂ n := by
  classical
  intro hend
  have hdisj :=
    LongChain_to_Root.disjoint_final_of_split_left_right
      G H hchain₁ hchain₂ hi_pos him hin hprev hprev_nontrivial hleft hright
  rcases hchain₁.final_support_nonempty G H with ⟨x, hx⟩
  exact (Set.disjoint_left.mp hdisj hx (by simpa [hend] using hx)).elim

/-- Symmetric form of `ne_final_of_split_left_right`. -/
lemma LongChain_to_Root.ne_final_of_split_right_left
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {m n i : ℕ}
    {chain₁ chain₂ : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain₁ : LongChain_to_Root G H m chain₁)
    (hchain₂ : LongChain_to_Root G H n chain₂)
    (hi_pos : 0 < i) (him : i ≤ m) (hin : i ≤ n)
    (hprev : chain₁ (i - 1) = chain₂ (i - 1))
    (hprev_nontrivial : (chain₁ (i - 1)).1.1 ≠ (chain₁ (i - 1)).1.2)
    (hright :
      haarBranchSupport (chain₁ i).1 =
        UnbalancedHaarWavelet.branchSupport (chain₁ (i - 1)).1.2)
    (hleft :
      haarBranchSupport (chain₂ i).1 =
        UnbalancedHaarWavelet.branchSupport (chain₂ (i - 1)).1.1) :
    chain₁ m ≠ chain₂ n := by
  classical
  intro hend
  have hdisj :=
    LongChain_to_Root.disjoint_final_of_split_right_left
      G H hchain₁ hchain₂ hi_pos him hin hprev hprev_nontrivial hright hleft
  rcases hchain₁.final_support_nonempty G H with ⟨x, hx⟩
  exact (Set.disjoint_left.mp hdisj hx (by simpa [hend] using hx)).elim

/--
Two long chains that agree at the previous node and both move into the same
left support must agree at the next node.

The proof separates genuine binary moves from singleton degeneracies, using the
branch-support uniqueness lemmas above.
-/
lemma LongChain_to_Root.next_eq_of_same_left
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {m n i : ℕ}
    {chain₁ chain₂ : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain₁ : LongChain_to_Root G H m chain₁)
    (hchain₂ : LongChain_to_Root G H n chain₂)
    (hi_pos : 0 < i) (him : i ≤ m) (hin : i ≤ n)
    (hprev : chain₁ (i - 1) = chain₂ (i - 1))
    (hprev_nontrivial : (chain₁ (i - 1)).1.1 ≠ (chain₁ (i - 1)).1.2)
    (hleft₁ :
      haarBranchSupport (chain₁ i).1 =
        UnbalancedHaarWavelet.branchSupport (chain₁ (i - 1)).1.1)
    (hleft₂ :
      haarBranchSupport (chain₂ i).1 =
        UnbalancedHaarWavelet.branchSupport (chain₂ (i - 1)).1.1) :
    chain₁ i = chain₂ i := by
  classical
  have hpred_add : i - 1 + 1 = i := Nat.sub_add_cancel hi_pos
  rcases hchain₁ with ⟨hzero₁, hroot_level₁, hmem₁, hlevel₁, hsingle₁, hstep₁⟩
  rcases hchain₂ with ⟨hzero₂, hroot_level₂, hmem₂, hlevel₂, hsingle₂, hstep₂⟩
  have hchain₁' : LongChain_to_Root G H m chain₁ :=
    ⟨hzero₁, hroot_level₁, hmem₁, hlevel₁, hsingle₁, hstep₁⟩
  have hchain₂' : LongChain_to_Root G H n chain₂ :=
    ⟨hzero₂, hroot_level₂, hmem₂, hlevel₂, hsingle₂, hstep₂⟩
  rcases hmem₁ (i - 1) (by omega) with ⟨cell, hcell, hdeg | hsplit_mem⟩
  · rcases hdeg with ⟨_hcard, hleft_eq, hright_eq⟩
    exact (hprev_nontrivial (by rw [hleft_eq, hright_eq])).elim
  · rcases hsplit_mem with ⟨hsplit, hbranch_prev⟩
    let T := H.binaryRefinement.tree (chain₁ (i - 1)).2 cell hcell hsplit
    have hprev_childs :
        (chain₁ (i - 1)).1.1 ⊆ T.Childs ∧ (chain₁ (i - 1)).1.2 ⊆ T.Childs :=
      T.TreeStructureChilds (chain₁ (i - 1)).1 hbranch_prev
    by_cases hcard_left : 2 ≤ (chain₁ (i - 1)).1.1.card
    · have not_degenerate₁ :
          ¬ ∃ c : Set α, ∃ hc : c ∈ G.grid.partitions (chain₁ i).2,
            (G.childrenFinset (chain₁ i).2 c).card = 1 ∧
              (chain₁ i).1.1 = {c} ∧ (chain₁ i).1.2 = {c} := by
        rintro ⟨c, hc, _hcard, hcl, hcr⟩
        have hsupp_c : haarBranchSupport (chain₁ i).1 = c := by
          simp [haarBranchSupport, Combinatorial_Support]
          rw [hcl, hcr]
          simp [UnbalancedHaarWavelet.branchSupport]
        exact (H.branchSupport_left_ne_partition_cell_of_two_le_card G hbranch_prev hcard_left hc)
          (by rw [← hleft₁, hsupp_c])
      have not_degenerate₂ :
          ¬ ∃ c : Set α, ∃ hc : c ∈ G.grid.partitions (chain₂ i).2,
            (G.childrenFinset (chain₂ i).2 c).card = 1 ∧
              (chain₂ i).1.1 = {c} ∧ (chain₂ i).1.2 = {c} := by
        rintro ⟨c, hc, _hcard, hcl, hcr⟩
        have hsupp_c : haarBranchSupport (chain₂ i).1 = c := by
          simp [haarBranchSupport, Combinatorial_Support]
          rw [hcl, hcr]
          simp [UnbalancedHaarWavelet.branchSupport]
        have hside_eq : UnbalancedHaarWavelet.branchSupport (chain₂ (i - 1)).1.1 = c := by
          rw [← hleft₂, hsupp_c]
        exact (H.branchSupport_left_ne_partition_cell_of_two_le_card G hbranch_prev hcard_left hc)
          (by simpa [← hprev] using hside_eq)
      rcases hmem₁ i him with ⟨cell₁, hcell₁, hdeg₁ | hsplit_mem₁⟩
      · exact False.elim (not_degenerate₁ ⟨cell₁, hcell₁, hdeg₁⟩)
      rcases hsplit_mem₁ with ⟨hsplit₁, hbranch₁⟩
      rcases hmem₂ i hin with ⟨cell₂, hcell₂, hdeg₂ | hsplit_mem₂⟩
      · exact False.elim (not_degenerate₂ ⟨cell₂, hcell₂, hdeg₂⟩)
      rcases hsplit_mem₂ with ⟨hsplit₂, hbranch₂⟩
      have hpair_eq : (chain₁ i).1 = (chain₂ i).1 := by
        exact (H.haarBranchSupport_eq_iff_eq_global G
          (chain₁ i).2 (chain₂ i).2 cell₁ cell₂ hcell₁ hcell₂ hsplit₁ hsplit₂
          ({ val := (chain₁ i).1, property := hbranch₁ } :
            {r : Finset (Set α) × Finset (Set α) //
              r ∈ (H.binaryRefinement.tree (chain₁ i).2 cell₁ hcell₁ hsplit₁).Branches})
          ({ val := (chain₂ i).1, property := hbranch₂ } :
            {r : Finset (Set α) × Finset (Set α) //
              r ∈ (H.binaryRefinement.tree (chain₂ i).2 cell₂ hcell₂ hsplit₂).Branches})).1
          (by rw [hleft₁, hleft₂, ← hprev])
      have hcomb_two : 2 ≤ (Combinatorial_Support (chain₁ i).1).card := by
        by_contra hnot
        have hlt : (Combinatorial_Support (chain₁ i).1).card < 2 := by omega
        have hnonempty : (Combinatorial_Support (chain₁ i).1).Nonempty := by
          obtain ⟨s, hs⟩ :=
            ((H.binaryRefinement.tree (chain₁ i).2 cell₁ hcell₁ hsplit₁).NonemptyPairs
              (chain₁ i).1 hbranch₁).1
          exact ⟨s, by
            dsimp [Combinatorial_Support]
            exact Finset.mem_union_left (chain₁ i).1.2 hs⟩
        have hcard_one : (Combinatorial_Support (chain₁ i).1).card = 1 := by
          have hpos : 0 < (Combinatorial_Support (chain₁ i).1).card :=
            Finset.card_pos.2 hnonempty
          omega
        obtain ⟨c, hc_single⟩ := Finset.card_eq_one.mp hcard_one
        have hchilds₁ :
            (chain₁ i).1.1 ⊆
                (H.binaryRefinement.tree (chain₁ i).2 cell₁ hcell₁ hsplit₁).Childs ∧
              (chain₁ i).1.2 ⊆
                (H.binaryRefinement.tree (chain₁ i).2 cell₁ hcell₁ hsplit₁).Childs :=
          (H.binaryRefinement.tree (chain₁ i).2 cell₁ hcell₁ hsplit₁).TreeStructureChilds
            (chain₁ i).1 hbranch₁
        have hc_part : c ∈ G.grid.partitions ((chain₁ i).2 + 1) := by
          have hc_mem : c ∈ Combinatorial_Support (chain₁ i).1 := by
            rw [hc_single]
            simp
          rcases Finset.mem_union.mp (by simpa [Combinatorial_Support] using hc_mem) with hc_left | hc_right
          · exact (H.binaryRefinement.childs_are_children (chain₁ i).2 cell₁ hcell₁ hsplit₁ c).1
              (hchilds₁.1 hc_left) |>.1
          · exact (H.binaryRefinement.childs_are_children (chain₁ i).2 cell₁ hcell₁ hsplit₁ c).1
              (hchilds₁.2 hc_right) |>.1
        have hsupp_c : haarBranchSupport (chain₁ i).1 = c := by
          rw [haarBranchSupport, hc_single]
          simp [UnbalancedHaarWavelet.branchSupport]
        exact (H.branchSupport_left_ne_partition_cell_of_two_le_card G hbranch_prev hcard_left hc_part)
          (by rw [← hleft₁, hsupp_c])
      have hbranch₂_on₁ :
          (chain₁ i).1 ∈
            (H.binaryRefinement.tree (chain₂ i).2 cell₂ hcell₂ hsplit₂).Branches := by
        simpa [hpair_eq] using hbranch₂
      have hlevel_eq : (chain₂ i).2 = (chain₁ i).2 :=
        H.branch_level_eq_of_same_pair_two_le_support G hbranch₁ hbranch₂_on₁ hcomb_two
      ext <;> simp [hpair_eq, hlevel_eq]
    · have hcard_le_one : (chain₁ (i - 1)).1.1.card ≤ 1 := by omega
      have hleft_nonempty : (chain₁ (i - 1)).1.1.Nonempty :=
        (T.NonemptyPairs (chain₁ (i - 1)).1 hbranch_prev).1
      have hcard_one : (chain₁ (i - 1)).1.1.card = 1 := by
        have hpos : 0 < (chain₁ (i - 1)).1.1.card := Finset.card_pos.2 hleft_nonempty
        omega
      obtain ⟨child, hleft_single⟩ := Finset.card_eq_one.mp hcard_one
      have hchild_part : child ∈ G.grid.partitions ((chain₁ (i - 1)).2 + 1) := by
        have hchild_mem : child ∈ (chain₁ (i - 1)).1.1 := by
          rw [hleft_single]
          simp
        exact (H.binaryRefinement.childs_are_children (chain₁ (i - 1)).2 cell hcell hsplit child).1
          (hprev_childs.1 hchild_mem) |>.1
      have hsupp₁ : haarBranchSupport (chain₁ i).1 = child := by
        rw [hleft₁, hleft_single]
        simp [UnbalancedHaarWavelet.branchSupport]
      have hsupp₂ : haarBranchSupport (chain₂ i).1 = child := by
        rw [hleft₂, ← hprev, hleft_single]
        simp [UnbalancedHaarWavelet.branchSupport]
      have hlevel_i₁ : (chain₁ i).2 = (chain₁ (i - 1)).2 + 1 := by
        simpa [hpred_add] using
          hsingle₁ (i - 1) (by omega) child
            (Or.inl ⟨hleft_single, by simpa [hpred_add] using hsupp₁⟩)
      have hlevel_i₂ : (chain₂ i).2 = (chain₁ (i - 1)).2 + 1 := by
        have hleft_single₂ : (chain₂ (i - 1)).1.1 = {child} := by
          simpa [← hprev] using hleft_single
        simpa [hpred_add, hprev] using
          hsingle₂ (i - 1) (by omega) child
            (Or.inl ⟨hleft_single₂, by simpa [hpred_add] using hsupp₂⟩)
      exact hchain₁'.eq_of_support_eq_partition_cell G H hchain₂' him hin
        hlevel_i₁ hlevel_i₂ hchild_part hsupp₁ hsupp₂

/-- If two long chains with the same endpoint have no split before `min m n`, then they agree
up to `min m n`. -/
lemma LongChain_to_Root.eq_on_common_prefix_of_no_split
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {m n : ℕ}
    {chain₁ chain₂ : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain₁ : LongChain_to_Root G H m chain₁)
    (hchain₂ : LongChain_to_Root G H n chain₂)
    (hstart : chain₁ 0 = chain₂ 0)
    (hno_split :
      ∀ i, 0 < i → i ≤ m → i ≤ n →
        chain₁ (i - 1) = chain₂ (i - 1) → chain₁ i = chain₂ i)
    {i : ℕ} (him : i ≤ m) (hin : i ≤ n) :
    chain₁ i = chain₂ i := by
  induction i with
  | zero =>
      exact hstart
  | succ i ih =>
      have hi_pos : 0 < i + 1 := Nat.succ_pos i
      have hi_m : i ≤ m := Nat.le_of_succ_le him
      have hi_n : i ≤ n := Nat.le_of_succ_le hin
      have hprev : chain₁ ((i + 1) - 1) = chain₂ ((i + 1) - 1) := by
        simpa using ih hi_m hi_n
      exact hno_split (i + 1) hi_pos him hin hprev

/--
A long chain never repeats a node.

At a genuine split the support strictly shrinks; through degenerate steps the
grid level strictly increases.  Either way, returning to an earlier node is
impossible.
-/
lemma LongChain_to_Root.no_repeats
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) {n : ℕ}
    {chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain : LongChain_to_Root G H n chain)
    {i j : ℕ} (hij : i < j) (hjn : j ≤ n) :
    chain i ≠ chain j := by
  classical
  intro heq
  by_cases hsplit :
      ∃ k, i ≤ k ∧ k < j ∧ (chain k).1.1 ≠ (chain k).1.2
  · have hstrict := hchain.support_mono_of_exists_nontrivial G H hij hjn hsplit
    exact hstrict.2 (by rw [heq])
  · have hdeg :
        ∀ k, i ≤ k → k < j → (chain k).1.1 = (chain k).1.2 := by
      intro k hik hkj
      by_contra hneq
      exact hsplit ⟨k, hik, hkj, hneq⟩
    rcases hchain with ⟨_hzero, _hroot_level, _hmem, hlevel, _hsingleton, _hstep⟩
    have hlevel_lt : (chain i).2 < (chain j).2 := by
      have hclaim :
          ∀ t, i < t → t ≤ j → (chain i).2 < (chain t).2 := by
        intro t hit htj
        induction t with
        | zero =>
            omega
        | succ t ih =>
            have ht_lt_j_or_eq : t < j ∨ t = j := by omega
            have hstep_level : (chain (t + 1)).2 = (chain t).2 + 1 := by
              have ht_lt_n : t < n := by omega
              exact hlevel t ht_lt_n (hdeg t (by omega) (by omega))
            by_cases hit_eq : i = t
            · subst t
              omega
            · have hi_t : i < t := by omega
              have ht_le_j : t ≤ j := by omega
              have ihlt := ih hi_t ht_le_j
              omega
      exact hclaim j hij le_rfl
    have hlevel_eq : (chain i).2 = (chain j).2 := by
      rw [heq]
    omega

/--
Two long chains that agree at the previous node and choose the same side of the
same split agree at the next node.

This packages the left and right one-step uniqueness arguments into the form
used by the global uniqueness proof for long chains.
-/
lemma LongChain_to_Root.next_eq_of_same_side
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {m n i : ℕ}
    {chain₁ chain₂ : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain₁ : LongChain_to_Root G H m chain₁)
    (hchain₂ : LongChain_to_Root G H n chain₂)
    (hi_pos : 0 < i) (him : i ≤ m) (hin : i ≤ n)
    {level : ℕ} {cell : Set α} {hcell : cell ∈ G.grid.partitions level}
    {hsplit : 2 ≤ (G.childrenFinset level cell).card}
    (hprev_level : (chain₁ (i - 1)).2 = level)
    (hbranch_prev :
      (chain₁ (i - 1)).1 ∈
        (H.binaryRefinement.tree level cell hcell hsplit).Branches)
    {A : Finset (Set α)}
    (hA_childs : A ⊆ (H.binaryRefinement.tree level cell hcell hsplit).Childs)
    (hA_nonempty : A.Nonempty)
    (hA_ne_cell :
      2 ≤ A.card → ∀ {k : ℕ} {c : Set α}, c ∈ G.grid.partitions k →
        UnbalancedHaarWavelet.branchSupport A ≠ c)
    (hsupp₁ : haarBranchSupport (chain₁ i).1 = UnbalancedHaarWavelet.branchSupport A)
    (hsupp₂ : haarBranchSupport (chain₂ i).1 = UnbalancedHaarWavelet.branchSupport A)
    (hlevel_single₁ :
      ∀ child : Set α, A = {child} → (chain₁ i).2 = level + 1)
    (hlevel_single₂ :
      ∀ child : Set α, A = {child} → (chain₂ i).2 = level + 1) :
    chain₁ i = chain₂ i := by
  classical
  rcases hchain₁ with ⟨hzero₁, hroot_level₁, hmem₁, hlevel₁, hsingle₁, hstep₁⟩
  rcases hchain₂ with ⟨hzero₂, hroot_level₂, hmem₂, hlevel₂, hsingle₂, hstep₂⟩
  have hchain₁' : LongChain_to_Root G H m chain₁ :=
    ⟨hzero₁, hroot_level₁, hmem₁, hlevel₁, hsingle₁, hstep₁⟩
  have hchain₂' : LongChain_to_Root G H n chain₂ :=
    ⟨hzero₂, hroot_level₂, hmem₂, hlevel₂, hsingle₂, hstep₂⟩
  by_cases hcardA : 2 ≤ A.card
  · have not_degenerate₁ :
        ¬ ∃ c : Set α, ∃ hc : c ∈ G.grid.partitions (chain₁ i).2,
          (G.childrenFinset (chain₁ i).2 c).card = 1 ∧
            (chain₁ i).1.1 = {c} ∧ (chain₁ i).1.2 = {c} := by
      rintro ⟨c, hc, _hcard, hcl, hcr⟩
      have hsupp_c : haarBranchSupport (chain₁ i).1 = c := by
        simp [haarBranchSupport, Combinatorial_Support]
        rw [hcl, hcr]
        simp [UnbalancedHaarWavelet.branchSupport]
      exact hA_ne_cell hcardA hc (by rw [← hsupp₁, hsupp_c])
    have not_degenerate₂ :
        ¬ ∃ c : Set α, ∃ hc : c ∈ G.grid.partitions (chain₂ i).2,
          (G.childrenFinset (chain₂ i).2 c).card = 1 ∧
            (chain₂ i).1.1 = {c} ∧ (chain₂ i).1.2 = {c} := by
      rintro ⟨c, hc, _hcard, hcl, hcr⟩
      have hsupp_c : haarBranchSupport (chain₂ i).1 = c := by
        simp [haarBranchSupport, Combinatorial_Support]
        rw [hcl, hcr]
        simp [UnbalancedHaarWavelet.branchSupport]
      exact hA_ne_cell hcardA hc (by rw [← hsupp₂, hsupp_c])
    rcases hmem₁ i him with ⟨cell₁, hcell₁, hdeg₁ | hsplit_mem₁⟩
    · exact False.elim (not_degenerate₁ ⟨cell₁, hcell₁, hdeg₁⟩)
    rcases hsplit_mem₁ with ⟨hsplit₁, hbranch₁⟩
    rcases hmem₂ i hin with ⟨cell₂, hcell₂, hdeg₂ | hsplit_mem₂⟩
    · exact False.elim (not_degenerate₂ ⟨cell₂, hcell₂, hdeg₂⟩)
    rcases hsplit_mem₂ with ⟨hsplit₂, hbranch₂⟩
    have hpair_eq : (chain₁ i).1 = (chain₂ i).1 := by
      exact (H.haarBranchSupport_eq_iff_eq_global G
        (chain₁ i).2 (chain₂ i).2 cell₁ cell₂ hcell₁ hcell₂ hsplit₁ hsplit₂
        ({ val := (chain₁ i).1, property := hbranch₁ } :
          {r : Finset (Set α) × Finset (Set α) //
            r ∈ (H.binaryRefinement.tree (chain₁ i).2 cell₁ hcell₁ hsplit₁).Branches})
        ({ val := (chain₂ i).1, property := hbranch₂ } :
          {r : Finset (Set α) × Finset (Set α) //
            r ∈ (H.binaryRefinement.tree (chain₂ i).2 cell₂ hcell₂ hsplit₂).Branches})).1
        (by rw [hsupp₁, hsupp₂])
    have hcomb_two : 2 ≤ (Combinatorial_Support (chain₁ i).1).card := by
      by_contra hnot
      have hlt : (Combinatorial_Support (chain₁ i).1).card < 2 := by omega
      have hnonempty : (Combinatorial_Support (chain₁ i).1).Nonempty := by
        obtain ⟨s, hs⟩ :=
          ((H.binaryRefinement.tree (chain₁ i).2 cell₁ hcell₁ hsplit₁).NonemptyPairs
            (chain₁ i).1 hbranch₁).1
        exact ⟨s, by
          dsimp [Combinatorial_Support]
          exact Finset.mem_union_left (chain₁ i).1.2 hs⟩
      have hcard_one : (Combinatorial_Support (chain₁ i).1).card = 1 := by
        have hpos : 0 < (Combinatorial_Support (chain₁ i).1).card :=
          Finset.card_pos.2 hnonempty
        omega
      obtain ⟨c, hc_single⟩ := Finset.card_eq_one.mp hcard_one
      have hchilds₁ :
          (chain₁ i).1.1 ⊆
              (H.binaryRefinement.tree (chain₁ i).2 cell₁ hcell₁ hsplit₁).Childs ∧
            (chain₁ i).1.2 ⊆
              (H.binaryRefinement.tree (chain₁ i).2 cell₁ hcell₁ hsplit₁).Childs :=
        (H.binaryRefinement.tree (chain₁ i).2 cell₁ hcell₁ hsplit₁).TreeStructureChilds
          (chain₁ i).1 hbranch₁
      have hc_part : c ∈ G.grid.partitions ((chain₁ i).2 + 1) := by
        have hc_mem : c ∈ Combinatorial_Support (chain₁ i).1 := by
          rw [hc_single]
          simp
        rcases Finset.mem_union.mp (by simpa [Combinatorial_Support] using hc_mem) with hc_left | hc_right
        · exact (H.binaryRefinement.childs_are_children (chain₁ i).2 cell₁ hcell₁ hsplit₁ c).1
            (hchilds₁.1 hc_left) |>.1
        · exact (H.binaryRefinement.childs_are_children (chain₁ i).2 cell₁ hcell₁ hsplit₁ c).1
            (hchilds₁.2 hc_right) |>.1
      have hsupp_c : haarBranchSupport (chain₁ i).1 = c := by
        rw [haarBranchSupport, hc_single]
        simp [UnbalancedHaarWavelet.branchSupport]
      exact hA_ne_cell hcardA hc_part (by rw [← hsupp₁, hsupp_c])
    have hbranch₂_on₁ :
        (chain₁ i).1 ∈
          (H.binaryRefinement.tree (chain₂ i).2 cell₂ hcell₂ hsplit₂).Branches := by
      simpa [hpair_eq] using hbranch₂
    have hlevel_eq : (chain₂ i).2 = (chain₁ i).2 :=
      H.branch_level_eq_of_same_pair_two_le_support G hbranch₁ hbranch₂_on₁ hcomb_two
    ext <;> simp [hpair_eq, hlevel_eq]
  · have hcard_one : A.card = 1 := by
      have hpos : 0 < A.card := Finset.card_pos.2 hA_nonempty
      omega
    obtain ⟨child, hA_single⟩ := Finset.card_eq_one.mp hcard_one
    have hchild_part : child ∈ G.grid.partitions (level + 1) := by
      have hchild_mem : child ∈ A := by
        rw [hA_single]
        simp
      exact (H.binaryRefinement.childs_are_children level cell hcell hsplit child).1
        (hA_childs hchild_mem) |>.1
    have hsupp_child₁ : haarBranchSupport (chain₁ i).1 = child := by
      rw [hsupp₁, hA_single]
      simp [UnbalancedHaarWavelet.branchSupport]
    have hsupp_child₂ : haarBranchSupport (chain₂ i).1 = child := by
      rw [hsupp₂, hA_single]
      simp [UnbalancedHaarWavelet.branchSupport]
    exact hchain₁'.eq_of_support_eq_partition_cell G H hchain₂' him hin
      (hlevel_single₁ child hA_single) (hlevel_single₂ child hA_single)
      hchild_part hsupp_child₁ hsupp_child₂

/-- Uniqueness of a long chain ending at a fixed branch. -/
theorem LongChain_to_Root.unique_of_same_final
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {m n : ℕ}
    {chain₁ chain₂ : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain₁ : LongChain_to_Root G H m chain₁)
    (hchain₂ : LongChain_to_Root G H n chain₂)
    (hend : chain₁ m = chain₂ n) :
    m = n ∧ ∀ i ≤ m, chain₁ i = chain₂ i := by
  classical
  rcases hchain₁ with ⟨hzero₁, hroot_level₁, hmem₁, hlevel₁, hsingle₁, hstep₁⟩
  rcases hchain₂ with ⟨hzero₂, hroot_level₂, hmem₂, hlevel₂, hsingle₂, hstep₂⟩
  have hchain₁' : LongChain_to_Root G H m chain₁ :=
    ⟨hzero₁, hroot_level₁, hmem₁, hlevel₁, hsingle₁, hstep₁⟩
  have hchain₂' : LongChain_to_Root G H n chain₂ :=
    ⟨hzero₂, hroot_level₂, hmem₂, hlevel₂, hsingle₂, hstep₂⟩
  have hstart : chain₁ 0 = chain₂ 0 :=
    LongChain_to_Root.start_eq G H hchain₁' hchain₂'
  have hno_split :
      ∀ i, 0 < i → i ≤ m → i ≤ n →
        chain₁ (i - 1) = chain₂ (i - 1) → chain₁ i = chain₂ i := by
    intro i hi_pos him hin hprev
    have hpred_add : i - 1 + 1 = i := Nat.sub_add_cancel hi_pos
    by_cases hprev_same : (chain₁ (i - 1)).1.1 = (chain₁ (i - 1)).1.2
    · exact hchain₁'.next_eq_of_degenerate_prev G H hchain₂'
        hi_pos him hin hprev hprev_same
    rcases hmem₁ (i - 1) (by omega) with ⟨cell, hcell, hdeg | hsplit_mem⟩
    · rcases hdeg with ⟨_hcard, hleft_eq, hright_eq⟩
      exact (hprev_same (by rw [hleft_eq, hright_eq])).elim
    rcases hsplit_mem with ⟨hsplit, hbranch_prev⟩
    let T := H.binaryRefinement.tree (chain₁ (i - 1)).2 cell hcell hsplit
    have hprev_childs :
        (chain₁ (i - 1)).1.1 ⊆ T.Childs ∧ (chain₁ (i - 1)).1.2 ⊆ T.Childs :=
      T.TreeStructureChilds (chain₁ (i - 1)).1 hbranch_prev
    have hprev_nonempty :
        (chain₁ (i - 1)).1.1.Nonempty ∧ (chain₁ (i - 1)).1.2.Nonempty :=
      T.NonemptyPairs (chain₁ (i - 1)).1 hbranch_prev
    rcases hstep₁ (i - 1) (by omega) with h₁_left | h₁_right
    · rcases hstep₂ (i - 1) (by omega) with h₂_left | h₂_right
      · refine hchain₁'.next_eq_of_same_side G H hchain₂' hi_pos him hin
          (hprev_level := rfl) hbranch_prev hprev_childs.1 hprev_nonempty.1
          ?_ (by simpa [hpred_add] using h₁_left)
          (by simpa [hpred_add, ← hprev] using h₂_left) ?_ ?_
        · intro hcard k c hc
          exact H.branchSupport_left_ne_partition_cell_of_two_le_card
            G hbranch_prev hcard hc
        · intro child hsingle
          have hsupp_child : haarBranchSupport (chain₁ i).1 = child := by
            rw [← hpred_add, h₁_left, hsingle]
            simp [UnbalancedHaarWavelet.branchSupport]
          simpa [hpred_add] using
            hsingle₁ (i - 1) (by omega) child
              (Or.inl ⟨hsingle, by simpa [hpred_add] using hsupp_child⟩)
        · intro child hsingle
          have hsingle₂_prev : (chain₂ (i - 1)).1.1 = {child} := by
            simpa [← hprev] using hsingle
          have hsupp_child : haarBranchSupport (chain₂ i).1 = child := by
            rw [← hpred_add, h₂_left, hsingle₂_prev]
            simp [UnbalancedHaarWavelet.branchSupport]
          simpa [hpred_add, hprev] using
            hsingle₂ (i - 1) (by omega) child
              (Or.inl ⟨hsingle₂_prev, by simpa [hpred_add] using hsupp_child⟩)
      · exact False.elim
          ((LongChain_to_Root.ne_final_of_split_left_right
            G H hchain₁' hchain₂' hi_pos him hin hprev hprev_same
            (by simpa [hpred_add] using h₁_left)
            (by simpa [hpred_add] using h₂_right)) hend)
    · rcases hstep₂ (i - 1) (by omega) with h₂_left | h₂_right
      · exact False.elim
          ((LongChain_to_Root.ne_final_of_split_right_left
            G H hchain₁' hchain₂' hi_pos him hin hprev hprev_same
            (by simpa [hpred_add] using h₁_right)
            (by simpa [hpred_add] using h₂_left)) hend)
      · refine hchain₁'.next_eq_of_same_side G H hchain₂' hi_pos him hin
          (hprev_level := rfl) hbranch_prev hprev_childs.2 hprev_nonempty.2
          ?_ (by simpa [hpred_add] using h₁_right)
          (by simpa [hpred_add, ← hprev] using h₂_right) ?_ ?_
        · intro hcard k c hc
          exact H.branchSupport_right_ne_partition_cell_of_two_le_card
            G hbranch_prev hcard hc
        · intro child hsingle
          have hsupp_child : haarBranchSupport (chain₁ i).1 = child := by
            rw [← hpred_add, h₁_right, hsingle]
            simp [UnbalancedHaarWavelet.branchSupport]
          simpa [hpred_add] using
            hsingle₁ (i - 1) (by omega) child
              (Or.inr ⟨hsingle, by simpa [hpred_add] using hsupp_child⟩)
        · intro child hsingle
          have hsingle₂_prev : (chain₂ (i - 1)).1.2 = {child} := by
            simpa [← hprev] using hsingle
          have hsupp_child : haarBranchSupport (chain₂ i).1 = child := by
            rw [← hpred_add, h₂_right, hsingle₂_prev]
            simp [UnbalancedHaarWavelet.branchSupport]
          simpa [hpred_add, hprev] using
            hsingle₂ (i - 1) (by omega) child
              (Or.inr ⟨hsingle₂_prev, by simpa [hpred_add] using hsupp_child⟩)
  have hprefix :
      ∀ {i : ℕ}, i ≤ m → i ≤ n → chain₁ i = chain₂ i := by
    intro i him hin
    exact LongChain_to_Root.eq_on_common_prefix_of_no_split
      G H hchain₁' hchain₂' hstart hno_split him hin
  have hmn : m = n := by
    rcases le_total m n with hmn_le | hnm_le
    · by_contra hne
      have hlt : m < n := lt_of_le_of_ne hmn_le hne
      have hpref : chain₁ m = chain₂ m := hprefix le_rfl hmn_le
      have hrepeat : chain₂ m = chain₂ n := hpref.symm.trans hend
      exact (hchain₂'.no_repeats G H hlt le_rfl) hrepeat
    · by_contra hne
      have hne_nm : n ≠ m := fun h => hne h.symm
      have hlt : n < m := lt_of_le_of_ne hnm_le hne_nm
      have hpref : chain₁ n = chain₂ n := hprefix hnm_le le_rfl
      have hrepeat : chain₁ n = chain₁ m := hpref.trans hend.symm
      exact (hchain₁'.no_repeats G H hlt le_rfl) hrepeat
  refine ⟨hmn, ?_⟩
  intro i hi
  exact hprefix hi (by simpa [← hmn] using hi)

/-- Two long chains with the same length end either at the same support or at disjoint
supports. -/
theorem LongChain_to_Root.eq_or_disjoint_final_of_same_length
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {n : ℕ}
    {chain₁ chain₂ : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain₁ : LongChain_to_Root G H n chain₁)
    (hchain₂ : LongChain_to_Root G H n chain₂) :
    haarBranchSupport (chain₁ n).1 = haarBranchSupport (chain₂ n).1 ∨
      Disjoint (haarBranchSupport (chain₁ n).1) (haarBranchSupport (chain₂ n).1) := by
  classical
  rcases hchain₁ with ⟨hzero₁, hroot_level₁, hmem₁, hlevel₁, hsingle₁, hstep₁⟩
  rcases hchain₂ with ⟨hzero₂, hroot_level₂, hmem₂, hlevel₂, hsingle₂, hstep₂⟩
  have hchain₁' : LongChain_to_Root G H n chain₁ :=
    ⟨hzero₁, hroot_level₁, hmem₁, hlevel₁, hsingle₁, hstep₁⟩
  have hchain₂' : LongChain_to_Root G H n chain₂ :=
    ⟨hzero₂, hroot_level₂, hmem₂, hlevel₂, hsingle₂, hstep₂⟩
  have hstart : chain₁ 0 = chain₂ 0 :=
    LongChain_to_Root.start_eq G H hchain₁' hchain₂'
  by_cases hbad :
      ∃ i, 0 < i ∧ i ≤ n ∧
        chain₁ (i - 1) = chain₂ (i - 1) ∧ chain₁ i ≠ chain₂ i
  · rcases hbad with ⟨i, hi_pos, hin, hprev, hne_i⟩
    have hpred_add : i - 1 + 1 = i := Nat.sub_add_cancel hi_pos
    by_cases hprev_same : (chain₁ (i - 1)).1.1 = (chain₁ (i - 1)).1.2
    · have heq_i :=
        hchain₁'.next_eq_of_degenerate_prev G H hchain₂'
          hi_pos hin hin hprev hprev_same
      exact False.elim (hne_i heq_i)
    rcases hmem₁ (i - 1) (by omega) with ⟨cell, hcell, hdeg | hsplit_mem⟩
    · rcases hdeg with ⟨_hcard, hleft_eq, hright_eq⟩
      exact False.elim (hprev_same (by rw [hleft_eq, hright_eq]))
    rcases hsplit_mem with ⟨hsplit, hbranch_prev⟩
    let T := H.binaryRefinement.tree (chain₁ (i - 1)).2 cell hcell hsplit
    have hprev_childs :
        (chain₁ (i - 1)).1.1 ⊆ T.Childs ∧ (chain₁ (i - 1)).1.2 ⊆ T.Childs :=
      T.TreeStructureChilds (chain₁ (i - 1)).1 hbranch_prev
    have hprev_nonempty :
        (chain₁ (i - 1)).1.1.Nonempty ∧ (chain₁ (i - 1)).1.2.Nonempty :=
      T.NonemptyPairs (chain₁ (i - 1)).1 hbranch_prev
    rcases hstep₁ (i - 1) (by omega) with h₁_left | h₁_right
    · rcases hstep₂ (i - 1) (by omega) with h₂_left | h₂_right
      · have heq_i : chain₁ i = chain₂ i := by
          refine hchain₁'.next_eq_of_same_side G H hchain₂' hi_pos hin hin
            (hprev_level := rfl) hbranch_prev hprev_childs.1 hprev_nonempty.1
            ?_ (by simpa [hpred_add] using h₁_left)
            (by simpa [hpred_add, ← hprev] using h₂_left) ?_ ?_
          · intro hcard k c hc
            exact H.branchSupport_left_ne_partition_cell_of_two_le_card
              G hbranch_prev hcard hc
          · intro child hsingle
            have hsupp_child : haarBranchSupport (chain₁ i).1 = child := by
              rw [← hpred_add, h₁_left, hsingle]
              simp [UnbalancedHaarWavelet.branchSupport]
            simpa [hpred_add] using
              hsingle₁ (i - 1) (by omega) child
                (Or.inl ⟨hsingle, by simpa [hpred_add] using hsupp_child⟩)
          · intro child hsingle
            have hsingle₂_prev : (chain₂ (i - 1)).1.1 = {child} := by
              simpa [← hprev] using hsingle
            have hsupp_child : haarBranchSupport (chain₂ i).1 = child := by
              rw [← hpred_add, h₂_left, hsingle₂_prev]
              simp [UnbalancedHaarWavelet.branchSupport]
            simpa [hpred_add, hprev] using
              hsingle₂ (i - 1) (by omega) child
                (Or.inl ⟨hsingle₂_prev, by simpa [hpred_add] using hsupp_child⟩)
        exact False.elim (hne_i heq_i)
      · right
        exact LongChain_to_Root.disjoint_final_of_split_left_right
          G H hchain₁' hchain₂' hi_pos hin hin hprev hprev_same
          (by simpa [hpred_add] using h₁_left)
          (by simpa [hpred_add] using h₂_right)
    · rcases hstep₂ (i - 1) (by omega) with h₂_left | h₂_right
      · right
        exact LongChain_to_Root.disjoint_final_of_split_right_left
          G H hchain₁' hchain₂' hi_pos hin hin hprev hprev_same
          (by simpa [hpred_add] using h₁_right)
          (by simpa [hpred_add] using h₂_left)
      · have heq_i : chain₁ i = chain₂ i := by
          refine hchain₁'.next_eq_of_same_side G H hchain₂' hi_pos hin hin
            (hprev_level := rfl) hbranch_prev hprev_childs.2 hprev_nonempty.2
            ?_ (by simpa [hpred_add] using h₁_right)
            (by simpa [hpred_add, ← hprev] using h₂_right) ?_ ?_
          · intro hcard k c hc
            exact H.branchSupport_right_ne_partition_cell_of_two_le_card
              G hbranch_prev hcard hc
          · intro child hsingle
            have hsupp_child : haarBranchSupport (chain₁ i).1 = child := by
              rw [← hpred_add, h₁_right, hsingle]
              simp [UnbalancedHaarWavelet.branchSupport]
            simpa [hpred_add] using
              hsingle₁ (i - 1) (by omega) child
                (Or.inr ⟨hsingle, by simpa [hpred_add] using hsupp_child⟩)
          · intro child hsingle
            have hsingle₂_prev : (chain₂ (i - 1)).1.2 = {child} := by
              simpa [← hprev] using hsingle
            have hsupp_child : haarBranchSupport (chain₂ i).1 = child := by
              rw [← hpred_add, h₂_right, hsingle₂_prev]
              simp [UnbalancedHaarWavelet.branchSupport]
            simpa [hpred_add, hprev] using
              hsingle₂ (i - 1) (by omega) child
                (Or.inr ⟨hsingle₂_prev, by simpa [hpred_add] using hsupp_child⟩)
        exact False.elim (hne_i heq_i)
  · left
    have hno_split :
        ∀ i, 0 < i → i ≤ n → i ≤ n →
          chain₁ (i - 1) = chain₂ (i - 1) → chain₁ i = chain₂ i := by
      intro i hi_pos hin _ hprev
      by_contra hne
      exact hbad ⟨i, hi_pos, hin, hprev, hne⟩
    have hfinal : chain₁ n = chain₂ n :=
      LongChain_to_Root.eq_on_common_prefix_of_no_split
        G H hchain₁' hchain₂' hstart hno_split le_rfl le_rfl
    rw [hfinal]

/-- Append one branch to a long chain, provided its support is one side of the previous
endpoint. -/
lemma LongChain_to_Root.extend_one
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {n : ℕ} {chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain : LongChain_to_Root G H n chain)
    {level : ℕ} {cell : Set α} {hcell : cell ∈ G.grid.partitions level}
    {hsplit : 2 ≤ (G.childrenFinset level cell).card}
    {q : Finset (Set α) × Finset (Set α)}
    (hq : q ∈ (H.binaryRefinement.tree level cell hcell hsplit).Branches)
    (hlevel :
      (chain n).1.1 = (chain n).1.2 → level = (chain n).2 + 1)
    (hsingleton :
      ∀ child : Set α,
        (((chain n).1.1 = {child} ∧ haarBranchSupport q = child) ∨
          ((chain n).1.2 = {child} ∧ haarBranchSupport q = child)) →
          level = (chain n).2 + 1)
    (hstep :
      haarBranchSupport q = UnbalancedHaarWavelet.branchSupport (chain n).1.1 ∨
      haarBranchSupport q = UnbalancedHaarWavelet.branchSupport (chain n).1.2) :
    LongChain_to_Root G H (n + 1)
        (fun k => if h : k ≤ n then chain k else (q, level)) ∧
      (fun k => if h : k ≤ n then chain k else (q, level)) (n + 1) = (q, level) := by
  classical
  let chain' : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ :=
    fun k => if h : k ≤ n then chain k else (q, level)
  have hlast_not : ¬ n + 1 ≤ n := Nat.not_succ_le_self n
  rcases hchain with ⟨hzero, hroot_level, hmem, hlevel_old, hsingleton_old, hstep_old⟩
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 : 0 ≤ n := Nat.zero_le n
      simpa [chain', h0] using hzero
    · have h0 : 0 ≤ n := Nat.zero_le n
      simpa [chain', h0] using hroot_level
    · intro i hi
      by_cases hin : i ≤ n
      · simpa [chain', hin] using hmem i hin
      · have hi_last : i = n + 1 := by omega
        rw [hi_last]
        simpa [chain', hlast_not] using
          (show ∃ cell : Set α, ∃ hcell : cell ∈ G.grid.partitions level,
              ((G.childrenFinset level cell).card = 1 ∧
                q.1 = {cell} ∧ q.2 = {cell}) ∨
              (∃ hsplit : 2 ≤ (G.childrenFinset level cell).card,
                q ∈ (H.binaryRefinement.tree level cell hcell hsplit).Branches) from
            ⟨cell, hcell, Or.inr ⟨hsplit, hq⟩⟩)
    · intro i hi heq
      by_cases hin : i < n
      · have hi_le_n : i ≤ n := Nat.le_of_lt hin
        have hi1_le_n : i + 1 ≤ n := Nat.succ_le_of_lt hin
        have heq_old : (chain i).1.1 = (chain i).1.2 := by
          simpa [chain', hi_le_n] using heq
        simpa [chain', hi_le_n, hi1_le_n] using hlevel_old i hin heq_old
      · have hi_eq : i = n := by omega
        have hn_le : n ≤ n := le_rfl
        have heq_old : (chain n).1.1 = (chain n).1.2 := by
          simpa [chain', hi_eq, hn_le] using heq
        simpa [chain', hi_eq, hn_le, hlast_not] using hlevel heq_old
    · intro i hi child hside
      by_cases hin : i < n
      · have hi_le_n : i ≤ n := Nat.le_of_lt hin
        have hi1_le_n : i + 1 ≤ n := Nat.succ_le_of_lt hin
        have hside_old :
            (((chain i).1.1 = {child} ∧ haarBranchSupport (chain (i + 1)).1 = child) ∨
              ((chain i).1.2 = {child} ∧ haarBranchSupport (chain (i + 1)).1 = child)) := by
          simpa [chain', hi_le_n, hi1_le_n] using hside
        simpa [chain', hi_le_n, hi1_le_n] using hsingleton_old i hin child hside_old
      · have hi_eq : i = n := by omega
        have hn_le : n ≤ n := le_rfl
        have hside_new :
            (((chain n).1.1 = {child} ∧ haarBranchSupport q = child) ∨
              ((chain n).1.2 = {child} ∧ haarBranchSupport q = child)) := by
          simpa [chain', hi_eq, hn_le, hlast_not] using hside
        simpa [chain', hi_eq, hn_le, hlast_not] using hsingleton child hside_new
    · intro i hi
      by_cases hin : i < n
      · have hi_le_n : i ≤ n := Nat.le_of_lt hin
        have hi1_le_n : i + 1 ≤ n := Nat.succ_le_of_lt hin
        simpa [chain', hi_le_n, hi1_le_n] using hstep_old i hin
      · have hi_eq : i = n := by omega
        have hn_le : n ≤ n := le_rfl
        simpa [chain', hi_eq, hn_le, hlast_not] using hstep
  · simpa [chain', hlast_not]

/-- Append one formal degenerate node to a long chain.  This is the unary analogue of
`LongChain_to_Root.extend_one`, used when the next grid cell has exactly one child. -/
lemma LongChain_to_Root.extend_one_degenerate
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {n : ℕ} {chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain : LongChain_to_Root G H n chain)
    {level : ℕ} {cell : Set α}
    (hcell : cell ∈ G.grid.partitions level)
    (hcard : (G.childrenFinset level cell).card = 1)
    (hlevel :
      (chain n).1.1 = (chain n).1.2 → level = (chain n).2 + 1)
    (hsingleton :
      ∀ child : Set α,
        (((chain n).1.1 = {child} ∧ cell = child) ∨
          ((chain n).1.2 = {child} ∧ cell = child)) →
          level = (chain n).2 + 1)
    (hstep :
      cell = UnbalancedHaarWavelet.branchSupport (chain n).1.1 ∨
      cell = UnbalancedHaarWavelet.branchSupport (chain n).1.2) :
    LongChain_to_Root G H (n + 1)
        (fun k => if h : k ≤ n then chain k
          else ((({cell} : Finset (Set α)), ({cell} : Finset (Set α))), level)) ∧
      (fun k => if h : k ≤ n then chain k
          else ((({cell} : Finset (Set α)), ({cell} : Finset (Set α))), level))
        (n + 1) =
        ((({cell} : Finset (Set α)), ({cell} : Finset (Set α))), level) := by
  classical
  let q : (Finset (Set α) × Finset (Set α)) × ℕ :=
    ((({cell} : Finset (Set α)), ({cell} : Finset (Set α))), level)
  let chain' : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ :=
    fun k => if h : k ≤ n then chain k else q
  have hlast_not : ¬ n + 1 ≤ n := Nat.not_succ_le_self n
  rcases hchain with ⟨hzero, hroot_level, hmem, hlevel_old, hsingleton_old, hstep_old⟩
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 : 0 ≤ n := Nat.zero_le n
      simpa [chain', q, h0] using hzero
    · have h0 : 0 ≤ n := Nat.zero_le n
      simpa [chain', q, h0] using hroot_level
    · intro i hi
      by_cases hin : i ≤ n
      · simpa [chain', q, hin] using hmem i hin
      · have hi_last : i = n + 1 := by omega
        rw [hi_last]
        refine ⟨cell, ?_, Or.inl ?_⟩
        · simpa [chain', q, hlast_not] using hcell
        · simpa [chain', q, hlast_not] using (show
            (G.childrenFinset level cell).card = 1 ∧
              (({cell} : Finset (Set α)), ({cell} : Finset (Set α))).1 = {cell} ∧
              (({cell} : Finset (Set α)), ({cell} : Finset (Set α))).2 = {cell} from
            ⟨hcard, rfl, rfl⟩)
    · intro i hi heq
      by_cases hin : i < n
      · have hi_le_n : i ≤ n := Nat.le_of_lt hin
        have hi1_le_n : i + 1 ≤ n := Nat.succ_le_of_lt hin
        have heq_old : (chain i).1.1 = (chain i).1.2 := by
          simpa [chain', q, hi_le_n] using heq
        simpa [chain', q, hi_le_n, hi1_le_n] using hlevel_old i hin heq_old
      · have hi_eq : i = n := by omega
        have hn_le : n ≤ n := le_rfl
        have heq_old : (chain n).1.1 = (chain n).1.2 := by
          simpa [chain', q, hi_eq, hn_le] using heq
        simpa [chain', q, hi_eq, hn_le, hlast_not] using hlevel heq_old
    · intro i hi child hside
      by_cases hin : i < n
      · have hi_le_n : i ≤ n := Nat.le_of_lt hin
        have hi1_le_n : i + 1 ≤ n := Nat.succ_le_of_lt hin
        have hside_old :
            (((chain i).1.1 = {child} ∧ haarBranchSupport (chain (i + 1)).1 = child) ∨
              ((chain i).1.2 = {child} ∧ haarBranchSupport (chain (i + 1)).1 = child)) := by
          simpa [chain', q, hi_le_n, hi1_le_n] using hside
        simpa [chain', q, hi_le_n, hi1_le_n] using hsingleton_old i hin child hside_old
      · have hi_eq : i = n := by omega
        have hn_le : n ≤ n := le_rfl
        have hside_new :
            (((chain n).1.1 = {child} ∧ cell = child) ∨
              ((chain n).1.2 = {child} ∧ cell = child)) := by
          simpa [chain', q, hi_eq, hn_le, hlast_not] using hside
        simpa [chain', q, hi_eq, hn_le, hlast_not] using hsingleton child hside_new
    · intro i hi
      by_cases hin : i < n
      · have hi_le_n : i ≤ n := Nat.le_of_lt hin
        have hi1_le_n : i + 1 ≤ n := Nat.succ_le_of_lt hin
        simpa [chain', q, hi_le_n, hi1_le_n] using hstep_old i hin
      · have hi_eq : i = n := by omega
        have hn_le : n ≤ n := le_rfl
        rcases hstep with hleft | hright
        · left
          simpa [chain', q, hi_eq, hn_le, hlast_not] using hleft
        · right
          simpa [chain', q, hi_eq, hn_le, hlast_not] using hright
  · simpa [chain', q, hlast_not]

/-- Append a finite loc chain inside one binary refinement tree to an already constructed
long chain ending at the first loc node. -/
lemma LongChain_to_Root.extend_local_chain
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {n : ℕ} {chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain : LongChain_to_Root G H n chain)
    {level : ℕ} {cell : Set α} {hcell : cell ∈ G.grid.partitions level}
    {hsplit : 2 ≤ (G.childrenFinset level cell).card}
    {m : ℕ} {loc : ℕ → Finset (Set α) × Finset (Set α)}
    (hend₀ : chain n = (loc 0, level))
    (hmem :
      ∀ i ≤ m, loc i ∈ (H.binaryRefinement.tree level cell hcell hsplit).Branches)
    (hstep :
      ∀ i < m,
        haarBranchSupport (loc (i + 1)) =
            UnbalancedHaarWavelet.branchSupport (loc i).1 ∨
          haarBranchSupport (loc (i + 1)) =
            UnbalancedHaarWavelet.branchSupport (loc i).2) :
    ∃ N : ℕ, ∃ chain' : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ,
      LongChain_to_Root G H N chain' ∧ chain' N = (loc m, level) := by
  classical
  induction m with
  | zero =>
      exact ⟨n, chain, hchain, by simpa using hend₀⟩
  | succ m ih =>
      let T := H.binaryRefinement.tree level cell hcell hsplit
      rcases ih
          (fun i hi => hmem i (by omega))
          (fun i hi => hstep i (by omega)) with
        ⟨N, chainN, hchainN, hendN⟩
      have hq : loc (m + 1) ∈ T.Branches := hmem (m + 1) le_rfl
      have hlevel :
          (chainN N).1.1 = (chainN N).1.2 → level = (chainN N).2 + 1 := by
        intro heq
        have heq_local : (loc m).1 = (loc m).2 := by
          simpa [hendN] using heq
        exact False.elim (branch_components_ne_of_mem
          (T := T) (hmem m (by omega)) heq_local)
      have hsingleton :
          ∀ child : Set α,
            (((chainN N).1.1 = {child} ∧ haarBranchSupport (loc (m + 1)) = child) ∨
              ((chainN N).1.2 = {child} ∧ haarBranchSupport (loc (m + 1)) = child)) →
              level = (chainN N).2 + 1 := by
        intro child hside
        exfalso
        have hside_local :
            (((loc m).1 = {child} ∧ haarBranchSupport (loc (m + 1)) = child) ∨
              ((loc m).2 = {child} ∧ haarBranchSupport (loc (m + 1)) = child)) := by
          simpa [hendN] using hside
        have hprev_childs : (loc m).1 ⊆ T.Childs ∧ (loc m).2 ⊆ T.Childs :=
          T.TreeStructureChilds (loc m) (hmem m (by omega))
        rcases hside_local with hside_left | hside_right
        · have hchild_mem : child ∈ (loc m).1 := by
            have : child ∈ ({child} : Finset (Set α)) := Finset.mem_singleton_self child
            simpa [hside_left.1] using this
          have hchild_part : child ∈ G.grid.partitions (level + 1) :=
            (H.binaryRefinement.childs_are_children level cell hcell hsplit child).1
              (hprev_childs.1 hchild_mem) |>.1
          exact (H.haarBranchSupport_branch_ne_child_cell G hq hchild_part) hside_left.2
        · have hchild_mem : child ∈ (loc m).2 := by
            have : child ∈ ({child} : Finset (Set α)) := Finset.mem_singleton_self child
            simpa [hside_right.1] using this
          have hchild_part : child ∈ G.grid.partitions (level + 1) :=
            (H.binaryRefinement.childs_are_children level cell hcell hsplit child).1
              (hprev_childs.2 hchild_mem) |>.1
          exact (H.haarBranchSupport_branch_ne_child_cell G hq hchild_part) hside_right.2
      have hstep_last :
          haarBranchSupport (loc (m + 1)) =
              UnbalancedHaarWavelet.branchSupport (chainN N).1.1 ∨
            haarBranchSupport (loc (m + 1)) =
              UnbalancedHaarWavelet.branchSupport (chainN N).1.2 := by
        simpa [hendN] using hstep m (Nat.lt_succ_self m)
      refine ⟨N + 1,
        (fun k => if h : k ≤ N then chainN k else (loc (m + 1), level)), ?_, ?_⟩
      · exact (LongChain_to_Root.extend_one G H hchainN hq hlevel hsingleton hstep_last).1
      · exact (LongChain_to_Root.extend_one G H hchainN hq hlevel hsingleton hstep_last).2

/-- Every grid cell has a canonical representative in a long chain: the root branch of its
binary refinement tree if it has at least two children, and the formal degenerate node
`({cell}, {cell})` otherwise. -/
lemma HaarSystem.exists_LongChain_to_Root_finish_canonical_cell
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) :
    ∀ level cell (hcell : cell ∈ G.grid.partitions level),
      ∃ n : ℕ, ∃ chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ,
        LongChain_to_Root G H n chain ∧
          chain n =
            if hsplit : 2 ≤ (G.childrenFinset level cell).card then
              ((H.binaryRefinement.tree level cell hcell hsplit).Root, level)
            else
              ((({cell} : Finset (Set α)), ({cell} : Finset (Set α))), level) := by
  classical
  intro level
  induction level with
  | zero =>
      intro cell hcell
      have hcell_univ : cell = Set.univ := by
        have : cell ∈ ({Set.univ} : Finset (Set α)) := by
          simpa [G.grid.first_partition_eq_univ] using hcell
        simpa using this
      subst cell
      by_cases hsplit : 2 ≤ (G.childrenFinset 0 Set.univ).card
      · let root := (H.binaryRefinement.tree 0 Set.univ hcell hsplit).Root
        refine ⟨0, fun _ => (root, 0), ?_, ?_⟩
        · refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
          · simpa [root] using H.haarBranchSupport_root_eq_cell G hsplit
          · intro i hi
            have hi0 : i = 0 := by omega
            subst i
            refine ⟨Set.univ, hcell, Or.inr ?_⟩
            exact ⟨hsplit, by
              simpa [root] using
                (H.binaryRefinement.tree 0 Set.univ hcell hsplit).RootinBranches⟩
          · intro i hi
            omega
          · intro i hi
            omega
          · intro i hi
            omega
        · simp [hsplit, root]
      · have hcard : (G.childrenFinset 0 Set.univ).card = 1 :=
          G.children_card_eq_one_of_not_ge_two 0 Set.univ hcell hsplit
        refine ⟨0,
          fun _ => ((({Set.univ} : Finset (Set α)), ({Set.univ} : Finset (Set α))), 0),
          ?_, ?_⟩
        · refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
          · simp
          · intro i hi
            have hi0 : i = 0 := by omega
            subst i
            exact ⟨Set.univ, hcell, Or.inl ⟨hcard, rfl, rfl⟩⟩
          · intro i hi
            omega
          · intro i hi
            omega
          · intro i hi
            omega
        · simp [hsplit]
  | succ level ih =>
      intro cell hcell
      obtain ⟨parent, hparent, hcell_subset_parent⟩ := G.grid.nested level cell hcell
      have hcell_child : cell ∈ G.children level parent :=
        ⟨hcell, hcell_subset_parent⟩
      rcases ih parent hparent with ⟨n, chain, hchain, hend_parent⟩
      by_cases hparent_split : 2 ≤ (G.childrenFinset level parent).card
      · let T := H.binaryRefinement.tree level parent hparent hparent_split
        have hend_root : chain n = (T.Root, level) := by
          simpa [T, hparent_split] using hend_parent
        have hcell_top : cell ∈ T.Tops := by
          exact (H.binaryRefinement.tops_are_children level parent hparent hparent_split cell).2
            hcell_child
        rcases exists_chain_from_root_to_top (T := T) hcell_top with
          ⟨m, loc, hlocal0, hlocal_top, hlocal_mem, hlocal_step_comb⟩
        have hlocal_step :
            ∀ i < m,
              haarBranchSupport (loc (i + 1)) =
                  UnbalancedHaarWavelet.branchSupport (loc i).1 ∨
                haarBranchSupport (loc (i + 1)) =
                  UnbalancedHaarWavelet.branchSupport (loc i).2 := by
          intro i hi
          rcases hlocal_step_comb i hi with hleft | hright
          · left
            simp [haarBranchSupport, hleft]
          · right
            simp [haarBranchSupport, hright]
        rcases LongChain_to_Root.extend_local_chain G H hchain
            (level := level) (cell := parent) (hcell := hparent) (hsplit := hparent_split)
            (m := m) (loc := loc)
            (by simpa [hlocal0] using hend_root) hlocal_mem hlocal_step with
          ⟨N, chainN, hchainN, hendN⟩
        by_cases hsplit : 2 ≤ (G.childrenFinset (level + 1) cell).card
        · let root := (H.binaryRefinement.tree (level + 1) cell hcell hsplit).Root
          have hroot_support : haarBranchSupport root = cell := by
            simpa [root] using H.haarBranchSupport_root_eq_cell G hsplit
          have hlevel :
              (chainN N).1.1 = (chainN N).1.2 →
                level + 1 = (chainN N).2 + 1 := by
            intro heq
            have heq_local : (loc m).1 = (loc m).2 := by
              simpa [hendN] using heq
            exact False.elim (branch_components_ne_of_mem
              (T := T) (hlocal_mem m le_rfl) heq_local)
          have hsingleton :
              ∀ child : Set α,
                (((chainN N).1.1 = {child} ∧ haarBranchSupport root = child) ∨
                  ((chainN N).1.2 = {child} ∧ haarBranchSupport root = child)) →
                  level + 1 = (chainN N).2 + 1 := by
            intro child _hside
            simpa [hendN]
          have hstep :
              haarBranchSupport root =
                  UnbalancedHaarWavelet.branchSupport (chainN N).1.1 ∨
                haarBranchSupport root =
                  UnbalancedHaarWavelet.branchSupport (chainN N).1.2 := by
            rcases hlocal_top with htop | htop
            · left
              rw [hendN, hroot_support, ← htop]
              simp [UnbalancedHaarWavelet.branchSupport]
            · right
              rw [hendN, hroot_support, ← htop]
              simp [UnbalancedHaarWavelet.branchSupport]
          rcases LongChain_to_Root.extend_one G H hchainN
              (show root ∈
                (H.binaryRefinement.tree (level + 1) cell hcell hsplit).Branches by
                  simpa [root] using
                    (H.binaryRefinement.tree (level + 1) cell hcell hsplit).RootinBranches)
              hlevel hsingleton hstep with
            ⟨hchain', hend'⟩
          refine ⟨N + 1,
            (fun k => if h : k ≤ N then chainN k else (root, level + 1)),
            hchain', ?_⟩
          simpa [hsplit, root] using hend'
        · have hcard : (G.childrenFinset (level + 1) cell).card = 1 :=
            G.children_card_eq_one_of_not_ge_two (level + 1) cell hcell hsplit
          have hlevel :
              (chainN N).1.1 = (chainN N).1.2 →
                level + 1 = (chainN N).2 + 1 := by
            intro heq
            have heq_local : (loc m).1 = (loc m).2 := by
              simpa [hendN] using heq
            exact False.elim (branch_components_ne_of_mem
              (T := T) (hlocal_mem m le_rfl) heq_local)
          have hsingleton :
              ∀ child : Set α,
                (((chainN N).1.1 = {child} ∧ cell = child) ∨
                  ((chainN N).1.2 = {child} ∧ cell = child)) →
                  level + 1 = (chainN N).2 + 1 := by
            intro child _hside
            simpa [hendN]
          have hstep :
              cell = UnbalancedHaarWavelet.branchSupport (chainN N).1.1 ∨
                cell = UnbalancedHaarWavelet.branchSupport (chainN N).1.2 := by
            rcases hlocal_top with htop | htop
            · left
              rw [hendN, ← htop]
              simp [UnbalancedHaarWavelet.branchSupport]
            · right
              rw [hendN, ← htop]
              simp [UnbalancedHaarWavelet.branchSupport]
          rcases LongChain_to_Root.extend_one_degenerate G H hchainN hcell hcard
              hlevel hsingleton hstep with
            ⟨hchain', hend'⟩
          refine ⟨N + 1,
            (fun k => if h : k ≤ N then chainN k
              else ((({cell} : Finset (Set α)), ({cell} : Finset (Set α))), level + 1)),
            hchain', ?_⟩
          simpa [hsplit] using hend'
      · have hparent_card : (G.childrenFinset level parent).card = 1 :=
          G.children_card_eq_one_of_not_ge_two level parent hparent hparent_split
        have hcell_eq_parent : cell = parent :=
          G.child_eq_cell_of_children_card_eq_one level parent cell
            hparent_card hparent hcell_child
        have hend_degenerate :
            chain n =
              ((({parent} : Finset (Set α)), ({parent} : Finset (Set α))), level) := by
          simpa [hparent_split] using hend_parent
        by_cases hsplit : 2 ≤ (G.childrenFinset (level + 1) cell).card
        · let root := (H.binaryRefinement.tree (level + 1) cell hcell hsplit).Root
          have hroot_support : haarBranchSupport root = cell := by
            simpa [root] using H.haarBranchSupport_root_eq_cell G hsplit
          have hlevel :
              (chain n).1.1 = (chain n).1.2 →
                level + 1 = (chain n).2 + 1 := by
            intro _heq
            simpa [hend_degenerate]
          have hsingleton :
              ∀ child : Set α,
                (((chain n).1.1 = {child} ∧ haarBranchSupport root = child) ∨
                  ((chain n).1.2 = {child} ∧ haarBranchSupport root = child)) →
                  level + 1 = (chain n).2 + 1 := by
            intro child _hside
            simpa [hend_degenerate]
          have hstep :
              haarBranchSupport root =
                  UnbalancedHaarWavelet.branchSupport (chain n).1.1 ∨
                haarBranchSupport root =
                  UnbalancedHaarWavelet.branchSupport (chain n).1.2 := by
            left
            rw [hroot_support, hcell_eq_parent, hend_degenerate]
            simp [UnbalancedHaarWavelet.branchSupport]
          rcases LongChain_to_Root.extend_one G H hchain
              (show root ∈
                (H.binaryRefinement.tree (level + 1) cell hcell hsplit).Branches by
                  simpa [root] using
                    (H.binaryRefinement.tree (level + 1) cell hcell hsplit).RootinBranches)
              hlevel hsingleton hstep with
            ⟨hchain', hend'⟩
          refine ⟨n + 1,
            (fun k => if h : k ≤ n then chain k else (root, level + 1)),
            hchain', ?_⟩
          simpa [hsplit, root] using hend'
        · have hcard : (G.childrenFinset (level + 1) cell).card = 1 :=
            G.children_card_eq_one_of_not_ge_two (level + 1) cell hcell hsplit
          have hlevel :
              (chain n).1.1 = (chain n).1.2 →
                level + 1 = (chain n).2 + 1 := by
            intro _heq
            simpa [hend_degenerate]
          have hsingleton :
              ∀ child : Set α,
                (((chain n).1.1 = {child} ∧ cell = child) ∨
                  ((chain n).1.2 = {child} ∧ cell = child)) →
                  level + 1 = (chain n).2 + 1 := by
            intro child _hside
            simpa [hend_degenerate]
          have hstep :
              cell = UnbalancedHaarWavelet.branchSupport (chain n).1.1 ∨
                cell = UnbalancedHaarWavelet.branchSupport (chain n).1.2 := by
            left
            rw [hcell_eq_parent, hend_degenerate]
            simp [UnbalancedHaarWavelet.branchSupport]
          rcases LongChain_to_Root.extend_one_degenerate G H hchain hcell hcard
              hlevel hsingleton hstep with
            ⟨hchain', hend'⟩
          refine ⟨n + 1,
            (fun k => if h : k ≤ n then chain k
              else ((({cell} : Finset (Set α)), ({cell} : Finset (Set α))), level + 1)),
            hchain', ?_⟩
          simpa [hsplit] using hend'

/-- Every branch in every binary refinement tree is the endpoint of a finite long chain
starting at the root branch of the unique element of the first partition. -/
theorem HaarSystem.exists_LongChain_to_Root_finish_branch
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {level : ℕ} {cell : Set α} (hcell : cell ∈ G.grid.partitions level)
    (hsplit : 2 ≤ (G.childrenFinset level cell).card)
    {branch : Finset (Set α) × Finset (Set α)}
    (hbranch : branch ∈ (H.binaryRefinement.tree level cell hcell hsplit).Branches) :
    ∃ n : ℕ, ∃ chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ,
      LongChain_to_Root G H n chain ∧ chain n = (branch, level) := by
  classical
  rcases H.exists_LongChain_to_Root_finish_canonical_cell G level cell hcell with
    ⟨n, chain, hchain, hend_root⟩
  have hend_root' :
      chain n = ((H.binaryRefinement.tree level cell hcell hsplit).Root, level) := by
    simpa [hsplit] using hend_root
  have hlocal_step :
      ∀ i < chainLength hbranch,
        haarBranchSupport (ChainToRoot hbranch (i + 1)) =
            UnbalancedHaarWavelet.branchSupport (ChainToRoot hbranch i).1 ∨
          haarBranchSupport (ChainToRoot hbranch (i + 1)) =
            UnbalancedHaarWavelet.branchSupport (ChainToRoot hbranch i).2 := by
    intro i hi
    rcases ChainToRoot_step hbranch hi with hleft | hright
    · left
      simp [haarBranchSupport, hleft]
    · right
      simp [haarBranchSupport, hright]
  rcases LongChain_to_Root.extend_local_chain G H hchain
      (level := level) (cell := cell) (hcell := hcell) (hsplit := hsplit)
      (m := chainLength hbranch) (loc := ChainToRoot hbranch)
      (by simpa [ChainToRoot_zero hbranch] using hend_root')
      (fun i hi => ChainToRoot_mem hbranch hi) hlocal_step with
    ⟨N, chain', hchain', hend'⟩
  refine ⟨N, chain', hchain', ?_⟩
  simpa [ChainToRoot_end hbranch] using hend'

/-- A degenerate cell, with exactly one child, is represented by the formal branch
`({cell}, {cell})` at its own grid level, and this formal branch can occur as the endpoint
of a long chain. -/
theorem HaarSystem.exists_LongChain_to_Root_finish_degenerate_cell
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {level : ℕ} {cell : Set α} (hcell : cell ∈ G.grid.partitions level)
    (hcard : (G.childrenFinset level cell).card = 1) :
    ∃ n : ℕ, ∃ chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ,
      LongChain_to_Root G H n chain ∧
        chain n = ((({cell} : Finset (Set α)), ({cell} : Finset (Set α))), level) := by
  classical
  rcases H.exists_LongChain_to_Root_finish_canonical_cell G level cell hcell with
    ⟨n, chain, hchain, hend⟩
  have hnot_split : ¬ 2 ≤ (G.childrenFinset level cell).card := by
    omega
  refine ⟨n, chain, hchain, ?_⟩
  simpa [hnot_split] using hend


/-- The deepness of a globally indexed Haar branch.

It is the length of the unique long chain, starting at the global root branch, whose endpoint
is the indexed branch. -/
noncomputable def HaarSystem.Index.deepness
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (i : H.Index) : ℕ :=
  Classical.choose
    (H.exists_LongChain_to_Root_finish_branch G i.hcell i.hsplit i.branch.2)
/-- Unfolding `deepness` on an explicitly constructed index. -/
@[simp]
lemma HaarSystem.Index.deepness_mk
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (level : ℕ) (cell : Set α) (hcell : cell ∈ G.grid.partitions level)
    (hsplit : 2 ≤ (G.childrenFinset level cell).card)
    (branch : {r : Finset (Set α) × Finset (Set α) //
      r ∈ (H.binaryRefinement.tree level cell hcell hsplit).Branches}) :
    (HaarSystem.Index.deepness G H
      (HaarSystem.Index.mk level cell hcell hsplit branch))
      =
        Classical.choose
          (H.exists_LongChain_to_Root_finish_branch G hcell hsplit branch.2) := by
  rfl

/-- The chosen deepness is characterized by any long chain ending at the indexed branch. -/
lemma HaarSystem.Index.deepness_eq_of_LongChain_to_Root
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (i : H.Index)
    {n : ℕ} {chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ}
    (hchain : LongChain_to_Root G H n chain)
    (hend : chain n = (i.branch.1, i.level)) :
    i.deepness G H = n := by
  classical
  let h_exists := H.exists_LongChain_to_Root_finish_branch G i.hcell i.hsplit i.branch.2
  let n₀ := Classical.choose h_exists
  let chain₀ := Classical.choose (Classical.choose_spec h_exists)
  have hchosen :
      LongChain_to_Root G H n₀ chain₀ ∧ chain₀ n₀ = (i.branch.1, i.level) :=
    Classical.choose_spec (Classical.choose_spec h_exists)
  have huniq :=
    LongChain_to_Root.unique_of_same_final G H hchosen.1 hchain
      (by rw [hchosen.2, hend])
  exact huniq.1

/-- If the support of `j` is one side of the branch indexed by `i`, then `j` lies one level
deeper in the induced binary grid. -/
lemma HaarSystem.Index.deepness_eq_succ_of_haarBranchSupport_eq_side
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (i j : H.Index)
    (hsingleton :
      ∀ child : Set α,
        ((i.branch.1.1 = {child} ∧ haarBranchSupport j.branch.1 = child) ∨
          (i.branch.1.2 = {child} ∧ haarBranchSupport j.branch.1 = child)) →
          j.level = i.level + 1)
    (hstep :
      haarBranchSupport j.branch.1 = UnbalancedHaarWavelet.branchSupport i.branch.1.1 ∨
      haarBranchSupport j.branch.1 = UnbalancedHaarWavelet.branchSupport i.branch.1.2) :
    j.deepness G H = i.deepness G H + 1 := by
  classical
  let h_exists := H.exists_LongChain_to_Root_finish_branch G i.hcell i.hsplit i.branch.2
  let chain := Classical.choose (Classical.choose_spec h_exists)
  have hchain :
      LongChain_to_Root G H (i.deepness G H) chain ∧
        chain (i.deepness G H) = (i.branch.1, i.level) := by
    simpa [HaarSystem.Index.deepness, h_exists, chain] using
      (Classical.choose_spec (Classical.choose_spec h_exists))
  have hstep' :
      haarBranchSupport j.branch.1 =
          UnbalancedHaarWavelet.branchSupport (chain (i.deepness G H)).1.1 ∨
      haarBranchSupport j.branch.1 =
          UnbalancedHaarWavelet.branchSupport (chain (i.deepness G H)).1.2 := by
    simpa [hchain.2] using hstep
  let chain' : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ :=
    fun k => if h : k ≤ i.deepness G H then chain k else (j.branch.1, j.level)
  have hext :
      LongChain_to_Root G H (i.deepness G H + 1) chain' ∧
        chain' (i.deepness G H + 1) = (j.branch.1, j.level) := by
    have hlevel' :
        (chain (i.deepness G H)).1.1 = (chain (i.deepness G H)).1.2 →
          j.level = (chain (i.deepness G H)).2 + 1 := by
      intro hdeg
      let T := H.binaryRefinement.tree i.level i.cell i.hcell i.hsplit
      obtain ⟨s, hs_left⟩ := (T.NonemptyPairs i.branch.1 i.branch.2).1
      have hs_right : s ∈ i.branch.1.2 := by
        have hdeg_i : i.branch.1.1 = i.branch.1.2 := by
          simpa [hchain.2] using hdeg
        simpa [hdeg_i] using hs_left
      exact False.elim
        ((Finset.disjoint_left.mp (T.DisjointComponents i.branch.1 i.branch.2))
          hs_left hs_right)
    have hsingleton' :
        ∀ child : Set α,
          (((chain (i.deepness G H)).1.1 = {child} ∧
              haarBranchSupport j.branch.1 = child) ∨
            ((chain (i.deepness G H)).1.2 = {child} ∧
              haarBranchSupport j.branch.1 = child)) →
            j.level = (chain (i.deepness G H)).2 + 1 := by
      intro child hside
      have hside_i :
          ((i.branch.1.1 = {child} ∧ haarBranchSupport j.branch.1 = child) ∨
            (i.branch.1.2 = {child} ∧ haarBranchSupport j.branch.1 = child)) := by
        simpa [hchain.2] using hside
      simpa [hchain.2] using hsingleton child hside_i
    simpa [chain'] using
      LongChain_to_Root.extend_one G H hchain.1 j.branch.2 hlevel' hsingleton' hstep'
  exact j.deepness_eq_of_LongChain_to_Root G H hext.1 hext.2

omit [MeasurableSpace α] in
/-- The support of a singleton family of sets is that set itself. -/
lemma branchSupport_singleton [DecidableEq (Set α)] (s : Set α) :
    UnbalancedHaarWavelet.branchSupport ({s} : Finset (Set α)) = s := by
  ext x
  simp [branchSupport]

/-- If a branch has loc chain length zero, then its support is exactly its ambient cell. -/
lemma HaarSystem.Index.branchSupport_eq_cell_of_chainLength_zero
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (i : H.Index)
    (hzero : chainLength i.branch.2 = 0) :
    i.branchSupport G H = i.cell := by
  classical
  rcases i with ⟨level, cell, hcell, hsplit, branch⟩
  let T := H.binaryRefinement.tree level cell hcell hsplit
  have hbranch_root : branch.1 = T.Root := by
    have hroot := ChainToRoot_zero branch.2
    have hend := ChainToRoot_end branch.2
    rw [hzero] at hend
    exact hend.symm.trans hroot
  dsimp [HaarSystem.Index.branchSupport]
  simpa [T, hbranch_root] using
    (H.haarBranchSupport_root_eq_cell G
      (level := level) (cell := cell) (hcell := hcell) hsplit)

/-- Any indexed branch of positive loc chain length has a parent branch support one deepness
level above containing it. -/
lemma HaarSystem.Index.exists_parent_branchSupport_of_chainLength_pos
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (i : H.Index)
    (hpos : 0 < chainLength i.branch.2) :
    ∃ j : H.Index,
      j.deepness G H + 1 = i.deepness G H ∧
      i.branchSupport G H ⊆ j.branchSupport G H := by
  classical
  rcases i with ⟨level, cell, hcell, hsplit, branch⟩
  let T := H.binaryRefinement.tree level cell hcell hsplit
  let parentBranch : Finset (Set α) × Finset (Set α) :=
    ChainToRoot branch.2 (chainLength branch.2 - 1)
  have hparent_le : chainLength branch.2 - 1 ≤ chainLength branch.2 := by omega
  have hparent_mem : parentBranch ∈ T.Branches :=
    ChainToRoot_mem branch.2 hparent_le
  let parentIndex : H.Index :=
    { level := level
      cell := cell
      hcell := hcell
      hsplit := hsplit
      branch := ⟨parentBranch, hparent_mem⟩ }
  refine ⟨parentIndex, ?_, ?_⟩
  · have hpred : chainLength branch.2 - 1 + 1 = chainLength branch.2 :=
      Nat.succ_pred_eq_of_pos hpos
    have hlocal_step :=
      ChainToRoot_step branch.2 (i := chainLength branch.2 - 1) (by omega)
    have hside :
        haarBranchSupport branch.1 =
            UnbalancedHaarWavelet.branchSupport parentBranch.1 ∨
          haarBranchSupport branch.1 =
            UnbalancedHaarWavelet.branchSupport parentBranch.2 := by
      rw [hpred, ChainToRoot_end branch.2] at hlocal_step
      rcases hlocal_step with hleft | hright
      · left
        simpa [parentBranch, haarBranchSupport] using
          congrArg UnbalancedHaarWavelet.branchSupport hleft
      · right
        simpa [parentBranch, haarBranchSupport] using
          congrArg UnbalancedHaarWavelet.branchSupport hright
    let currentIndex : H.Index :=
      { level := level
        cell := cell
        hcell := hcell
        hsplit := hsplit
        branch := branch }
    have hsingleton_impossible :
        ∀ child : Set α,
          ((parentIndex.branch.1.1 = {child} ∧
              haarBranchSupport currentIndex.branch.1 = child) ∨
            (parentIndex.branch.1.2 = {child} ∧
              haarBranchSupport currentIndex.branch.1 = child)) →
            currentIndex.level = parentIndex.level + 1 := by
      intro child hchild
      have hsupport_singleton :
          haarBranchSupport branch.1 = child := by
        simpa [currentIndex] using hchild.elim (fun h => h.2) (fun h => h.2)
      have hchild_part : child ∈ G.grid.partitions (level + 1) := by
        rcases hchild with hleft | hright
        · have hmem : child ∈ parentBranch.1 := by
            have : child ∈ ({child} : Finset (Set α)) := Finset.mem_singleton_self child
            simpa [parentIndex] using hleft.1 ▸ this
          exact (H.binaryRefinement.childs_are_children level cell hcell hsplit child).1
            ((T.TreeStructureChilds parentBranch hparent_mem).1 hmem) |>.1
        · have hmem : child ∈ parentBranch.2 := by
            have : child ∈ ({child} : Finset (Set α)) := Finset.mem_singleton_self child
            simpa [parentIndex] using hright.1 ▸ this
          exact (H.binaryRefinement.childs_are_children level cell hcell hsplit child).1
            ((T.TreeStructureChilds parentBranch hparent_mem).2 hmem) |>.1
      have hsupport_cell_eq_child :
          ∀ s, s ∈ Combinatorial_Support branch.1 → s = child := by
        intro s hs
        have hs_part : s ∈ G.grid.partitions (level + 1) := by
          have hchilds := T.TreeStructureChilds branch.1 branch.2
          rcases Finset.mem_union.mp (by simpa [Combinatorial_Support] using hs) with hs₁ | hs₂
          · exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
              (hchilds.1 hs₁) |>.1
          · exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).1
              (hchilds.2 hs₂) |>.1
        by_contra hne
        have hdisj : Disjoint s child :=
          G.grid.disjoint (level + 1) s child hs_part hchild_part hne
        obtain ⟨x, hx⟩ := G.partition_nonempty (level + 1) s hs_part
        have hx_child : x ∈ child := by
          have hx_support : x ∈ haarBranchSupport branch.1 := by
            rw [haarBranchSupport, UnbalancedHaarWavelet.branchSupport]
            exact Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs, hx⟩⟩
          simpa [hsupport_singleton] using hx_support
        exact (Set.disjoint_left.mp hdisj hx hx_child).elim
      have hcomb_singleton : Combinatorial_Support branch.1 = {child} := by
        apply Finset.eq_singleton_iff_unique_mem.2
        constructor
        · obtain ⟨x, hx⟩ := (T.NonemptyPairs branch.1 branch.2).1
          have hx_support : x ∈ Combinatorial_Support branch.1 :=
            Finset.mem_union_left branch.1.2 hx
          simpa [hsupport_cell_eq_child x hx_support] using hx_support
        · intro s hs
          exact hsupport_cell_eq_child s hs
      have hleft_nonempty := (T.NonemptyPairs branch.1 branch.2).1
      have hright_nonempty := (T.NonemptyPairs branch.1 branch.2).2
      obtain ⟨x, hx_left⟩ := hleft_nonempty
      obtain ⟨y, hy_right⟩ := hright_nonempty
      have hx_support : x ∈ Combinatorial_Support branch.1 := Finset.mem_union_left branch.1.2 hx_left
      have hy_support : y ∈ Combinatorial_Support branch.1 := Finset.mem_union_right branch.1.1 hy_right
      have hx_eq : x = child := by
        have : x ∈ ({child} : Finset (Set α)) := by simpa [hcomb_singleton] using hx_support
        simpa using this
      have hy_eq : y = child := by
        have : y ∈ ({child} : Finset (Set α)) := by simpa [hcomb_singleton] using hy_support
        simpa using this
      have hx_right : x ∈ branch.1.2 := by simpa [hx_eq, hy_eq] using hy_right
      exact False.elim
        ((Finset.disjoint_left.mp (T.DisjointComponents branch.1 branch.2)) hx_left hx_right)
    have hdeep :=
      HaarSystem.Index.deepness_eq_succ_of_haarBranchSupport_eq_side
        G H parentIndex currentIndex hsingleton_impossible hside
    simpa [parentIndex, currentIndex] using hdeep.symm
  · have hsub_combinatorial :
        Combinatorial_Support branch.1 ⊆ Combinatorial_Support parentBranch := by
      have hend : ChainToRoot branch.2 (chainLength branch.2) = branch.1 :=
        ChainToRoot_end branch.2
      have hstep := chain_endpoint_support_subset
        (T := T) (p := branch.1)
        (n := chainLength branch.2)
        (c := ChainToRoot branch.2)
        hend
        (by
          intro k hk
          exact ChainToRoot_step branch.2 hk)
        (chainLength branch.2 - 1)
        (by omega)
      simpa [parentBranch] using hstep
    exact haarBranchSupport_subset_of_combinatorial_subset hsub_combinatorial

/-- The set of all supports of branches of a Haar system. -/
noncomputable def HaarSystem.branchSupports
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) : Set (Set α) :=
  Set.range (fun i : H.Index => i.branchSupport G H)

/-- The supports of all Haar branches whose induced binary-grid deepness is `n`. -/
noncomputable def HaarSystem.supportsAtDeepness
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) (n : ℕ) : Set (Set α) :=
  {S | ∃ i : H.Index, i.branchSupport G H = S ∧ i.deepness G H = n}

/-- Membership in `supportsAtDeepness` is exactly the existence of an index with the prescribed
support and deepness. -/
lemma HaarSystem.mem_supportsAtDeepness_iff
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) (n : ℕ) (S : Set α) :
    S ∈ H.supportsAtDeepness G n ↔
      ∃ i : H.Index, i.branchSupport G H = S ∧ i.deepness G H = n := by
  rfl

/-- Every support appearing at a fixed deepness has positive measure. -/
lemma HaarSystem.measure_pos_of_mem_supportsAtDeepness
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) {n : ℕ} {S : Set α}
    (hS : S ∈ H.supportsAtDeepness G n) :
    0 < G.μ S := by
  rcases hS with ⟨i, rfl, _hi⟩
  exact i.measure_branchSupport_pos G H

/-- The nodes of the binary grid induced by a Haar system at deepness `n`.

These are the supports of endpoints of long chains of length `n`.  This includes genuine
Haar branches and also the formal degenerate nodes `({cell}, {cell})` used when a grid cell
has exactly one child. -/
noncomputable def HaarSystem.nodesAtDeepness
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) (n : ℕ) : Set (Set α) :=
  {S | ∃ chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ,
    LongChain_to_Root G H n chain ∧ haarBranchSupport (chain n).1 = S}

/-- Membership in `nodesAtDeepness` is exactly the existence of a long-chain endpoint with
the prescribed support and deepness. -/
lemma HaarSystem.mem_nodesAtDeepness_iff
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) (n : ℕ) (S : Set α) :
    S ∈ H.nodesAtDeepness G n ↔
      ∃ chain : ℕ → (Finset (Set α) × Finset (Set α)) × ℕ,
        LongChain_to_Root G H n chain ∧ haarBranchSupport (chain n).1 = S := by
  rfl

/-- Every indexed branch support belongs to the level determined by its deepness. -/
lemma HaarSystem.branchSupport_mem_nodesAtDeepness
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (i : H.Index) :
    i.branchSupport G H ∈ H.nodesAtDeepness G (i.deepness G H) := by
  classical
  let h_exists := H.exists_LongChain_to_Root_finish_branch G i.hcell i.hsplit i.branch.2
  let chain := Classical.choose (Classical.choose_spec h_exists)
  have hchain :
      LongChain_to_Root G H (i.deepness G H) chain ∧
        chain (i.deepness G H) = (i.branch.1, i.level) := by
    simpa [HaarSystem.Index.deepness, h_exists, chain] using
      (Classical.choose_spec (Classical.choose_spec h_exists))
  exact ⟨chain, hchain.1, by simp [HaarSystem.Index.branchSupport, hchain.2]⟩

/-- Genuine branch supports are included among the formal nodes at the same deepness. -/
lemma HaarSystem.supportsAtDeepness_subset_nodesAtDeepness
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) (n : ℕ) :
    H.supportsAtDeepness G n ⊆ H.nodesAtDeepness G n := by
  intro S hS
  rcases hS with ⟨i, rfl, hi⟩
  simpa [hi] using H.branchSupport_mem_nodesAtDeepness G i

/-- A grid cell with exactly one child contributes its formal degenerate node to some
deepness level of the induced grid. -/
lemma HaarSystem.degenerateCell_mem_nodesAtDeepness
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {level : ℕ} {cell : Set α} (hcell : cell ∈ G.grid.partitions level)
    (hcard : (G.childrenFinset level cell).card = 1) :
    ∃ n, cell ∈ H.nodesAtDeepness G n := by
  classical
  rcases H.exists_LongChain_to_Root_finish_degenerate_cell G hcell hcard with
    ⟨n, chain, hchain, hfinal⟩
  refine ⟨n, chain, hchain, ?_⟩
  rw [hfinal]
  simp

/-- Every node of the induced binary grid has positive measure. -/
lemma HaarSystem.measure_pos_of_mem_nodesAtDeepness
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) {n : ℕ} {S : Set α}
    (hS : S ∈ H.nodesAtDeepness G n) :
    0 < G.μ S := by
  classical
  rcases hS with ⟨chain, hchain, hsupp⟩
  rcases hchain with ⟨_hzero, _hroot_level, hmem, _hlevel, _hsingleton, _hstep⟩
  rcases hmem n le_rfl with ⟨cell, hcell, hdeg | hsplit_mem⟩
  · rcases hdeg with ⟨_hcard, hleft, hright⟩
    have hsupp_cell : haarBranchSupport (chain n).1 = cell := by
      simp [haarBranchSupport, Combinatorial_Support]
      rw [hleft, hright]
      simp [UnbalancedHaarWavelet.branchSupport]
    simpa [← hsupp, hsupp_cell] using G.positive_measure (chain n).2 cell hcell
  · rcases hsplit_mem with ⟨hsplit, hbranch⟩
    let T := H.binaryRefinement.tree (chain n).2 cell hcell hsplit
    have hchilds : (chain n).1.1 ⊆ T.Childs ∧ (chain n).1.2 ⊆ T.Childs :=
      T.TreeStructureChilds (chain n).1 hbranch
    have hpart :
        ∀ s, s ∈ Combinatorial_Support (chain n).1 →
          s ∈ G.grid.partitions ((chain n).2 + 1) := by
      intro s hs
      rcases Finset.mem_union.mp (by simpa [Combinatorial_Support] using hs) with hs₁ | hs₂
      · exact (H.binaryRefinement.childs_are_children (chain n).2 cell hcell hsplit s).1
          (hchilds.1 hs₁) |>.1
      · exact (H.binaryRefinement.childs_are_children (chain n).2 cell hcell hsplit s).1
          (hchilds.2 hs₂) |>.1
    simpa [← hsupp] using
      measure_haarBranchSupport_pos G hbranch hpart









/-- General laminarity of supports of two globally indexed Haar branches.

For any two branches in a Haar system, either they are the same global index, or one
support is contained in the other and the two measures differ, or the supports are disjoint. -/
theorem HaarSystem.haarBranchSupport_laminar_indices
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (i j : H.Index) :
    i = j ∨
      (i.branchSupport G H ⊆ j.branchSupport G H ∧
        G.μ (i.branchSupport G H) ≠ G.μ (j.branchSupport G H)) ∨
      (j.branchSupport G H ⊆ i.branchSupport G H ∧
        G.μ (j.branchSupport G H) ≠ G.μ (i.branchSupport G H)) ∨
      Disjoint (i.branchSupport G H) (j.branchSupport G H) := by
  classical
  rcases i with ⟨n, Q, hQ, hQsplit, q⟩
  rcases j with ⟨m, P, hP, hPsplit, p⟩
  by_cases hsupport : haarBranchSupport q.1 = haarBranchSupport p.1
  · left
    have hn_eq : n = m := by
      rcases lt_trichotomy n m with hnm | hnm | hmn
      · have hlam := H.haarBranchSupport_laminar_of_lt_level
          G n m hnm Q hQ hQsplit q P hP hPsplit p
        rcases hlam with hsub | hdisj
        · exact False.elim (hsub.2 (by rw [hsupport]))
        · have hp_nonempty := H.haarBranchSupport_nonempty G m P hP hPsplit p
          rcases hp_nonempty with ⟨x, hx⟩
          exact False.elim
            ((Set.disjoint_left.mp hdisj) hx (by simpa [hsupport] using hx))
      · exact hnm
      · have hlam := H.haarBranchSupport_laminar_of_lt_level
          G m n hmn P hP hPsplit p Q hQ hQsplit q
        rcases hlam with hsub | hdisj
        · exact False.elim (hsub.2 (by rw [hsupport]))
        · have hp_nonempty := H.haarBranchSupport_nonempty G m P hP hPsplit p
          rcases hp_nonempty with ⟨x, hx⟩
          exact False.elim
            ((Set.disjoint_left.mp hdisj) (by simpa [hsupport] using hx) hx)
    subst m
    have hQ_eq_P : Q = P := by
      by_contra hQP
      have hQP_disj : Disjoint Q P := G.grid.disjoint n Q P hQ hP hQP
      have hdisj := H.haarBranchSupport_disjoint_of_cells_disjoint G q p hQP_disj
      have hp_nonempty := H.haarBranchSupport_nonempty G n P hP hPsplit p
      rcases hp_nonempty with ⟨x, hx⟩
      exact ((Set.disjoint_left.mp hdisj) (by simpa [hsupport] using hx) hx).elim
    subst P
    have hp_mem :
        p.1 ∈ (H.binaryRefinement.tree n Q hQ hQsplit).Branches := by
      simpa using p.2
    have hqp :
        q.1 = p.1 :=
      (H.haarBranchSupport_eq_iff_eq_same_tree G n Q hQ hQsplit
        q ({ val := p.1, property := hp_mem } :
          {r : Finset (Set α) × Finset (Set α) //
            r ∈ (H.binaryRefinement.tree n Q hQ hQsplit).Branches})).1 hsupport
        |> congrArg Subtype.val
    cases q
    cases p
    simp at hqp
    subst hqp
    rfl
  · right
    rcases lt_trichotomy n m with hnm | hnm | hmn
    · right
      rcases H.haarBranchSupport_laminar_of_lt_level
          G n m hnm Q hQ hQsplit q P hP hPsplit p with hsub | hdisj
      · left
        simpa [HaarSystem.Index.branchSupport] using hsub
      · right
        simpa [HaarSystem.Index.branchSupport] using hdisj.symm
    · subst m
      by_cases hQP : Q = P
      · subst P
        have hp_mem :
            p.1 ∈ (H.binaryRefinement.tree n Q hQ hQsplit).Branches := by
          simpa using p.2
        rcases H.haarBranchSupport_laminar_same_tree G n Q hQ hQsplit
            q ({ val := p.1, property := hp_mem } :
              {r : Finset (Set α) × Finset (Set α) //
                r ∈ (H.binaryRefinement.tree n Q hQ hQsplit).Branches}) with
          hqp | hsub | hsub | hdisj
        · exfalso
          exact hsupport (by
            have hv := congrArg Subtype.val hqp
            simpa [hv])
        · left
          simpa [HaarSystem.Index.branchSupport] using hsub
        · right
          left
          simpa [HaarSystem.Index.branchSupport] using hsub
        · right
          right
          simpa [HaarSystem.Index.branchSupport] using hdisj
      · have hQP_disj : Disjoint Q P := G.grid.disjoint n Q P hQ hP hQP
        right
        right
        simpa [HaarSystem.Index.branchSupport] using
          H.haarBranchSupport_disjoint_of_cells_disjoint G q p hQP_disj
    · rcases H.haarBranchSupport_laminar_of_lt_level
          G m n hmn P hP hPsplit p Q hQ hQsplit q with hsub | hdisj
      · left
        simpa [HaarSystem.Index.branchSupport] using hsub
      · right
        right
        simpa [HaarSystem.Index.branchSupport] using hdisj




end UnbalancedHaarWavelet

namespace UnbalancedHaarWavelet

variable {α : Type*} [MeasurableSpace α]

omit [MeasurableSpace α] in
/-- If the combinatorial support of `q` is the left side of `p`, then `q` is exactly one level
below `p` in loc chain length. -/
lemma chainLength_eq_succ_of_support_eq_left
    [DecidableEq (Set α)]
    {T : BinaryTreeWithRootandTops (Set α)}
    {p q : Finset (Set α) × Finset (Set α)}
    (hp : p ∈ T.Branches) (hq : q ∈ T.Branches)
    (hqp : Combinatorial_Support q = p.1) :
    chainLength hq = chainLength hp + 1 := by
  let c : ℕ → Finset (Set α) × Finset (Set α) :=
    fun k => if h : k ≤ chainLength hp then ChainToRoot hp k else q
  have hc0 : c 0 = T.Root := by
    have h0 : 0 ≤ chainLength hp := Nat.zero_le _
    simpa [c, h0] using ChainToRoot_zero hp
  have hcend : c (chainLength hp + 1) = q := by
    have hnot : ¬ chainLength hp + 1 ≤ chainLength hp := Nat.not_succ_le_self _
    simp [c, hnot]
  have hcmem : ∀ k ≤ chainLength hp + 1, c k ∈ T.Branches := by
    intro k hk
    by_cases hk_le : k ≤ chainLength hp
    · simpa [c, hk_le] using ChainToRoot_mem hp hk_le
    · have hk_last : k = chainLength hp + 1 := by omega
      simpa [c, hk_last, Nat.not_succ_le_self] using hq
  have hcstep :
      ∀ k < chainLength hp + 1,
        Combinatorial_Support (c (k + 1)) = (c k).1 ∨
        Combinatorial_Support (c (k + 1)) = (c k).2 := by
    intro k hk
    by_cases hk_lt : k < chainLength hp
    · have hk_le : k ≤ chainLength hp := Nat.le_of_lt hk_lt
      have hks_le : k + 1 ≤ chainLength hp := Nat.succ_le_of_lt hk_lt
      simpa [c, hk_le, hks_le] using ChainToRoot_step hp hk_lt
    · have hk_eq : k = chainLength hp := by omega
      have hk_le : k ≤ chainLength hp := by omega
      have hks_not : ¬ k + 1 ≤ chainLength hp := by omega
      have hc_k : c k = p := by
        simpa [c, hk_eq, hk_le] using ChainToRoot_end hp
      have hc_ks : c (k + 1) = q := by
        simpa [c, hks_not]
      rw [hc_k, hc_ks]
      exact Or.inl hqp
  have huniq := ChainToRoot_unique hq hc0 hcend hcmem hcstep
  omega

omit [MeasurableSpace α] in
/-- If the combinatorial support of `q` is the right side of `p`, then `q` is exactly one level
below `p` in loc chain length. -/
lemma chainLength_eq_succ_of_support_eq_right
    [DecidableEq (Set α)]
    {T : BinaryTreeWithRootandTops (Set α)}
    {p q : Finset (Set α) × Finset (Set α)}
    (hp : p ∈ T.Branches) (hq : q ∈ T.Branches)
    (hqp : Combinatorial_Support q = p.2) :
    chainLength hq = chainLength hp + 1 := by
  let c : ℕ → Finset (Set α) × Finset (Set α) :=
    fun k => if h : k ≤ chainLength hp then ChainToRoot hp k else q
  have hc0 : c 0 = T.Root := by
    have h0 : 0 ≤ chainLength hp := Nat.zero_le _
    simpa [c, h0] using ChainToRoot_zero hp
  have hcend : c (chainLength hp + 1) = q := by
    have hnot : ¬ chainLength hp + 1 ≤ chainLength hp := Nat.not_succ_le_self _
    simp [c, hnot]
  have hcmem : ∀ k ≤ chainLength hp + 1, c k ∈ T.Branches := by
    intro k hk
    by_cases hk_le : k ≤ chainLength hp
    · simpa [c, hk_le] using ChainToRoot_mem hp hk_le
    · have hk_last : k = chainLength hp + 1 := by omega
      simpa [c, hk_last, Nat.not_succ_le_self] using hq
  have hcstep :
      ∀ k < chainLength hp + 1,
        Combinatorial_Support (c (k + 1)) = (c k).1 ∨
        Combinatorial_Support (c (k + 1)) = (c k).2 := by
    intro k hk
    by_cases hk_lt : k < chainLength hp
    · have hk_le : k ≤ chainLength hp := Nat.le_of_lt hk_lt
      have hks_le : k + 1 ≤ chainLength hp := Nat.succ_le_of_lt hk_lt
      simpa [c, hk_le, hks_le] using ChainToRoot_step hp hk_lt
    · have hk_eq : k = chainLength hp := by omega
      have hk_le : k ≤ chainLength hp := by omega
      have hks_not : ¬ k + 1 ≤ chainLength hp := by omega
      have hc_k : c k = p := by
        simpa [c, hk_eq, hk_le] using ChainToRoot_end hp
      have hc_ks : c (k + 1) = q := by
        simpa [c, hks_not]
      rw [hc_k, hc_ks]
      exact Or.inr hqp
  have huniq := ChainToRoot_unique hq hc0 hcend hcmem hcstep
  omega

/-- Local copy of the combinatorial existence lemma, using the ambient `DecidableEq`
instance for `Set α`. -/
lemma exists_branch_support_eq_left_of_two_le_card_local
    [DecidableEq (Set α)]
    {T : BinaryTreeWithRootandTops (Set α)}
    {p : Finset (Set α) × Finset (Set α)}
    (hp : p ∈ T.Branches)
    (hcard : 2 ≤ p.1.card)
    (childs_eq_tops : T.Childs = T.Tops) :
    ∃ q ∈ T.Branches, Combinatorial_Support q = p.1 := by
  have hp1_pos : 0 < p.1.card := lt_of_lt_of_le (by decide : 0 < 2) hcard
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hp1_pos
  have hx_childs : x ∈ T.Childs := (T.TreeStructureChilds p hp).1 hx
  have hx_tops : x ∈ T.Tops := by simpa [childs_eq_tops] using hx_childs
  obtain ⟨q, hq, hx_singleton⟩ := T.TopsareTops x hx_tops
  have hx_in_qsupport : x ∈ Combinatorial_Support q := singleton_in_support q hx_singleton
  have hq_ne_p : q ≠ p := by
    intro hqp
    subst hqp
    have hx_cases : ({x} : Finset (Set α)) = q.1 ∨ ({x} : Finset (Set α)) = q.2 := by
      dsimp [pairToFinset] at hx_singleton
      simpa [Finset.mem_insert, Finset.mem_singleton] using hx_singleton
    rcases hx_cases with hleft | hright
    · have hq1_card_one : q.1.card = 1 := by rw [← hleft]; simp
      omega
    · have hx_in_q2 : x ∈ q.2 := by
        rw [← hright]
        exact Finset.mem_singleton_self x
      exact (Finset.disjoint_left.mp (T.DisjointComponents q hq) hx hx_in_q2).elim
  have hq_sub_p1 : Combinatorial_Support q ⊆ p.1 := by
    rcases T.SupportProperty q hq p hp hq_ne_p with hdisj | hrest
    · exfalso
      have hx_in_psupport : x ∈ Combinatorial_Support p := Finset.mem_union_left p.2 hx
      exact Finset.disjoint_left.mp hdisj hx_in_qsupport hx_in_psupport
    rcases hrest with hq_sub_p1 | hrest
    · exact hq_sub_p1
    rcases hrest with hq_sub_p2 | hrest
    · exfalso
      have hx_in_p2 : x ∈ p.2 := hq_sub_p2 hx_in_qsupport
      exact Finset.disjoint_left.mp (T.DisjointComponents p hp) hx hx_in_p2
    rcases hrest with hp_sub_q1 | hp_sub_q2
    · exfalso
      have hx_in_psup : x ∈ Combinatorial_Support p := Finset.mem_union_left p.2 hx
      have hx_in_q1 : x ∈ q.1 := hp_sub_q1 hx_in_psup
      have hx_cases2 : ({x} : Finset (Set α)) = q.1 ∨ ({x} : Finset (Set α)) = q.2 := by
        dsimp [pairToFinset] at hx_singleton
        simpa [Finset.mem_insert, Finset.mem_singleton] using hx_singleton
      rcases hx_cases2 with hxeqq1 | hxeqq2
      · have hcard_q1 : q.1.card = 1 := by rw [← hxeqq1]; simp
        have : p.1.card ≤ q.1.card :=
          Finset.card_le_card (Finset.subset_union_left.trans hp_sub_q1)
        omega
      · have hx_in_q2 : x ∈ q.2 := hxeqq2 ▸ Finset.mem_singleton_self x
        exact absurd hx_in_q2 (Finset.disjoint_left.mp (T.DisjointComponents q hq) hx_in_q1)
    · exfalso
      have hx_in_psup : x ∈ Combinatorial_Support p := Finset.mem_union_left p.2 hx
      have hx_in_q2 : x ∈ q.2 := hp_sub_q2 hx_in_psup
      have hx_cases2 : ({x} : Finset (Set α)) = q.1 ∨ ({x} : Finset (Set α)) = q.2 := by
        dsimp [pairToFinset] at hx_singleton
        simpa [Finset.mem_insert, Finset.mem_singleton] using hx_singleton
      rcases hx_cases2 with hxeqq1 | hxeqq2
      · have hx_in_q1 : x ∈ q.1 := hxeqq1 ▸ Finset.mem_singleton_self x
        exact absurd hx_in_q2 (Finset.disjoint_left.mp (T.DisjointComponents q hq) hx_in_q1)
      · have hcard_q2 : q.2.card = 1 := by rw [← hxeqq2]; simp
        have : p.1.card ≤ q.2.card :=
          Finset.card_le_card (Finset.subset_union_left.trans hp_sub_q2)
        omega
  exact maximal_compact_inside_p1 hp ⟨q, hq, hq_sub_p1⟩

/-- Local copy of the right-side combinatorial existence lemma, using the ambient
`DecidableEq` instance for `Set α`. -/
lemma exists_branch_support_eq_right_of_two_le_card_local
    [DecidableEq (Set α)]
    {T : BinaryTreeWithRootandTops (Set α)}
    {p : Finset (Set α) × Finset (Set α)}
    (hp : p ∈ T.Branches)
    (hcard : 2 ≤ p.2.card)
    (childs_eq_tops : T.Childs = T.Tops) :
    ∃ q ∈ T.Branches, Combinatorial_Support q = p.2 := by
  have hp2_pos : 0 < p.2.card := lt_of_lt_of_le (by decide : 0 < 2) hcard
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hp2_pos
  have hx_childs : x ∈ T.Childs := (T.TreeStructureChilds p hp).2 hx
  have hx_tops : x ∈ T.Tops := by simpa [childs_eq_tops] using hx_childs
  obtain ⟨q, hq, hx_singleton⟩ := T.TopsareTops x hx_tops
  have hx_in_qsupport : x ∈ Combinatorial_Support q := singleton_in_support q hx_singleton
  have hq_ne_p : q ≠ p := by
    intro hqp
    subst hqp
    have hx_cases : ({x} : Finset (Set α)) = q.1 ∨ ({x} : Finset (Set α)) = q.2 := by
      dsimp [pairToFinset] at hx_singleton
      simpa [Finset.mem_insert, Finset.mem_singleton] using hx_singleton
    rcases hx_cases with hleft | hright
    · have hx_in_q1 : x ∈ q.1 := hleft ▸ Finset.mem_singleton_self x
      exact absurd hx (Finset.disjoint_left.mp (T.DisjointComponents q hq) hx_in_q1)
    · have hq2_card_one : q.2.card = 1 := by rw [← hright]; simp
      omega
  have hq_sub_p2 : Combinatorial_Support q ⊆ p.2 := by
    rcases T.SupportProperty q hq p hp hq_ne_p with hdisj | hrest
    · exfalso
      have hx_in_psupport : x ∈ Combinatorial_Support p := Finset.mem_union_right p.1 hx
      exact Finset.disjoint_left.mp hdisj hx_in_qsupport hx_in_psupport
    rcases hrest with hq_sub_p1 | hrest
    · exfalso
      have hx_in_p1 : x ∈ p.1 := hq_sub_p1 hx_in_qsupport
      exact absurd hx (Finset.disjoint_left.mp (T.DisjointComponents p hp) hx_in_p1)
    rcases hrest with hq_sub_p2 | hrest
    · exact hq_sub_p2
    rcases hrest with hp_sub_q1 | hp_sub_q2
    · exfalso
      have hx_in_psup : x ∈ Combinatorial_Support p := Finset.mem_union_right p.1 hx
      have hx_in_q1 : x ∈ q.1 := hp_sub_q1 hx_in_psup
      have hx_cases2 : ({x} : Finset (Set α)) = q.1 ∨ ({x} : Finset (Set α)) = q.2 := by
        dsimp [pairToFinset] at hx_singleton
        simpa [Finset.mem_insert, Finset.mem_singleton] using hx_singleton
      rcases hx_cases2 with hxeqq1 | hxeqq2
      · have hcard_q1 : q.1.card = 1 := by rw [← hxeqq1]; simp
        have : p.2.card ≤ q.1.card :=
          Finset.card_le_card (Finset.subset_union_right.trans hp_sub_q1)
        omega
      · have hx_in_q2 : x ∈ q.2 := hxeqq2 ▸ Finset.mem_singleton_self x
        exact absurd hx_in_q2 (Finset.disjoint_left.mp (T.DisjointComponents q hq) hx_in_q1)
    · exfalso
      have hx_in_psup : x ∈ Combinatorial_Support p := Finset.mem_union_right p.1 hx
      have hx_in_q2 : x ∈ q.2 := hp_sub_q2 hx_in_psup
      have hx_cases2 : ({x} : Finset (Set α)) = q.1 ∨ ({x} : Finset (Set α)) = q.2 := by
        dsimp [pairToFinset] at hx_singleton
        simpa [Finset.mem_insert, Finset.mem_singleton] using hx_singleton
      rcases hx_cases2 with hxeqq1 | hxeqq2
      · have hx_in_q1 : x ∈ q.1 := hxeqq1 ▸ Finset.mem_singleton_self x
        exact absurd hx_in_q2 (Finset.disjoint_left.mp (T.DisjointComponents q hq) hx_in_q1)
      · have hcard_q2 : q.2.card = 1 := by rw [← hxeqq2]; simp
        have : p.2.card ≤ q.2.card :=
          Finset.card_le_card (Finset.subset_union_right.trans hp_sub_q2)
        omega
  exact maximal_compact_inside_p2 hp ⟨q, hq, hq_sub_p2⟩

/--
The two sides of an indexed Haar branch are distinct.

The binary refinement tree gives nonempty disjoint components, so equality of
the two finite sets would contradict disjointness.
-/
lemma HaarSystem.Index.branch_components_ne
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (i : H.Index) :
    i.branch.1.1 ≠ i.branch.1.2 := by
  classical
  let T := H.binaryRefinement.tree i.level i.cell i.hcell i.hsplit
  obtain ⟨s, hs⟩ := (T.NonemptyPairs i.branch.1 i.branch.2).1
  intro hsame
  have hs_right : s ∈ i.branch.1.2 := by
    simpa [hsame] using hs
  exact (Finset.disjoint_left.mp (T.DisjointComponents i.branch.1 i.branch.2))
    hs hs_right

/--
For the binary refinement trees used here, the combinatorial children and tops
are the same finite family of grid children.
-/
lemma HaarSystem.binaryRefinement_childs_eq_tops
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {level : ℕ} {cell : Set α} {hcell : cell ∈ G.grid.partitions level}
    {hsplit : 2 ≤ (G.childrenFinset level cell).card} :
    (H.binaryRefinement.tree level cell hcell hsplit).Childs =
      (H.binaryRefinement.tree level cell hcell hsplit).Tops := by
  classical
  ext s
  constructor
  · intro hs
    exact (H.binaryRefinement.tops_are_children level cell hcell hsplit s).2
      ((H.binaryRefinement.childs_are_children level cell hcell hsplit s).1 hs)
  · intro hs
    exact (H.binaryRefinement.childs_are_children level cell hcell hsplit s).2
      ((H.binaryRefinement.tops_are_children level cell hcell hsplit s).1 hs)

/-- The support of the left side of any indexed branch appears at the next deepness level. -/
lemma HaarSystem.Index.left_branchSupport_mem_nodesAtDeepness_succ
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (i : H.Index) :
    UnbalancedHaarWavelet.branchSupport i.branch.1.1 ∈
      H.nodesAtDeepness G (i.deepness G H + 1) := by
  classical
  let T := H.binaryRefinement.tree i.level i.cell i.hcell i.hsplit
  let h_exists := H.exists_LongChain_to_Root_finish_branch G i.hcell i.hsplit i.branch.2
  let chain := Classical.choose (Classical.choose_spec h_exists)
  have hchain :
      LongChain_to_Root G H (i.deepness G H) chain ∧
        chain (i.deepness G H) = (i.branch.1, i.level) := by
    simpa [HaarSystem.Index.deepness, h_exists, chain] using
      (Classical.choose_spec (Classical.choose_spec h_exists))
  have hlevel_false :
      (chain (i.deepness G H)).1.1 = (chain (i.deepness G H)).1.2 →
        i.level = (chain (i.deepness G H)).2 + 1 := by
    intro hsame
    exact False.elim ((HaarSystem.Index.branch_components_ne G H i) (by
      simpa [hchain.2] using hsame))
  by_cases hleft_two : 2 ≤ i.branch.1.1.card
  · rcases exists_branch_support_eq_left_of_two_le_card_local
      (T := T) i.branch.2 hleft_two
      (H.binaryRefinement_childs_eq_tops G) with ⟨q, hq, hq_support⟩
    have hsingleton_false :
        ∀ child : Set α,
          (((chain (i.deepness G H)).1.1 = {child} ∧ haarBranchSupport q = child) ∨
            ((chain (i.deepness G H)).1.2 = {child} ∧ haarBranchSupport q = child)) →
            i.level = (chain (i.deepness G H)).2 + 1 := by
      intro child hside
      exfalso
      rcases hside with hside | hside
      · have hcard_one : i.branch.1.1.card = 1 := by
          rw [show i.branch.1.1 = {child} by simpa [hchain.2] using hside.1]
          simp
        omega
      · have hchild_mem_right : child ∈ i.branch.1.2 := by
          have : child ∈ ({child} : Finset (Set α)) := Finset.mem_singleton_self child
          simpa [show i.branch.1.2 = {child} by simpa [hchain.2] using hside.1] using this
        have hchild_part : child ∈ G.grid.partitions (i.level + 1) :=
          (H.binaryRefinement.childs_are_children i.level i.cell i.hcell i.hsplit child).1
            ((T.TreeStructureChilds i.branch.1 i.branch.2).2 hchild_mem_right) |>.1
        have hq_support_left :
            haarBranchSupport q = UnbalancedHaarWavelet.branchSupport i.branch.1.1 := by
          simpa [haarBranchSupport, hq_support]
        exact (H.branchSupport_left_ne_partition_cell_of_two_le_card G i.branch.2
          hleft_two hchild_part) (by simpa [hq_support_left] using hside.2)
    have hext :=
      LongChain_to_Root.extend_one G H hchain.1 hq hlevel_false hsingleton_false
        (Or.inl (by simpa [haarBranchSupport, hchain.2, hq_support]))
    refine ⟨(fun k => if h : k ≤ i.deepness G H then chain k else (q, i.level)),
      hext.1, ?_⟩
    rw [hext.2]
    simpa [haarBranchSupport, hq_support]
  · have hleft_card_one : i.branch.1.1.card = 1 := by
      have hpos : 0 < i.branch.1.1.card := Finset.card_pos.2 (T.NonemptyPairs i.branch.1 i.branch.2).1
      omega
    obtain ⟨child, hleft_singleton⟩ := Finset.card_eq_one.mp hleft_card_one
    have hchild_mem_left : child ∈ i.branch.1.1 := by
      rw [hleft_singleton]
      simp
    have hchild_part : child ∈ G.grid.partitions (i.level + 1) :=
      (H.binaryRefinement.childs_are_children i.level i.cell i.hcell i.hsplit child).1
        ((T.TreeStructureChilds i.branch.1 i.branch.2).1 hchild_mem_left) |>.1
    have hleft_support_child :
        UnbalancedHaarWavelet.branchSupport i.branch.1.1 = child := by
      rw [hleft_singleton]
      simp [UnbalancedHaarWavelet.branchSupport]
    by_cases hchild_split : 2 ≤ (G.childrenFinset (i.level + 1) child).card
    · let q := (H.binaryRefinement.tree (i.level + 1) child hchild_part hchild_split).Root
      have hsingleton :
          ∀ c : Set α,
            (((chain (i.deepness G H)).1.1 = {c} ∧ haarBranchSupport q = c) ∨
              ((chain (i.deepness G H)).1.2 = {c} ∧ haarBranchSupport q = c)) →
              i.level + 1 = (chain (i.deepness G H)).2 + 1 := by
        intro c _hside
        simp [hchain.2]
      have hq_support : haarBranchSupport q = child := by
        simpa [q] using H.haarBranchSupport_root_eq_cell G hchild_split
      have hext :=
        LongChain_to_Root.extend_one G H hchain.1
          (show q ∈ (H.binaryRefinement.tree (i.level + 1) child hchild_part hchild_split).Branches by
            simpa [q] using
              (H.binaryRefinement.tree (i.level + 1) child hchild_part hchild_split).RootinBranches)
          (by intro hsame; exact False.elim ((HaarSystem.Index.branch_components_ne G H i)
            (by simpa [hchain.2] using hsame)))
          hsingleton
          (Or.inl (by simpa [hchain.2, hleft_support_child, hq_support]))
      refine ⟨(fun k => if h : k ≤ i.deepness G H then chain k else (q, i.level + 1)),
        hext.1, ?_⟩
      rw [hext.2]
      simpa [q, hleft_support_child] using hq_support
    · have hchild_card : (G.childrenFinset (i.level + 1) child).card = 1 :=
        G.children_card_eq_one_of_not_ge_two (i.level + 1) child hchild_part hchild_split
      have hsingleton :
          ∀ c : Set α,
            (((chain (i.deepness G H)).1.1 = {c} ∧ child = c) ∨
              ((chain (i.deepness G H)).1.2 = {c} ∧ child = c)) →
              i.level + 1 = (chain (i.deepness G H)).2 + 1 := by
        intro c _hside
        simp [hchain.2]
      have hext :=
        LongChain_to_Root.extend_one_degenerate G H hchain.1 hchild_part hchild_card
          (by intro hsame; exact False.elim ((HaarSystem.Index.branch_components_ne G H i)
            (by simpa [hchain.2] using hsame)))
          hsingleton
          (Or.inl (by simpa [hchain.2, hleft_support_child]))
      refine ⟨(fun k => if h : k ≤ i.deepness G H then chain k
          else ((({child} : Finset (Set α)), ({child} : Finset (Set α))), i.level + 1)),
        hext.1, ?_⟩
      rw [hext.2]
      simpa [hleft_support_child]

/-- The support of the right side of any indexed branch appears at the next deepness level. -/
lemma HaarSystem.Index.right_branchSupport_mem_nodesAtDeepness_succ
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (i : H.Index) :
    UnbalancedHaarWavelet.branchSupport i.branch.1.2 ∈
      H.nodesAtDeepness G (i.deepness G H + 1) := by
  classical
  let T := H.binaryRefinement.tree i.level i.cell i.hcell i.hsplit
  let h_exists := H.exists_LongChain_to_Root_finish_branch G i.hcell i.hsplit i.branch.2
  let chain := Classical.choose (Classical.choose_spec h_exists)
  have hchain :
      LongChain_to_Root G H (i.deepness G H) chain ∧
        chain (i.deepness G H) = (i.branch.1, i.level) := by
    simpa [HaarSystem.Index.deepness, h_exists, chain] using
      (Classical.choose_spec (Classical.choose_spec h_exists))
  have hlevel_false :
      (chain (i.deepness G H)).1.1 = (chain (i.deepness G H)).1.2 →
        i.level = (chain (i.deepness G H)).2 + 1 := by
    intro hsame
    exact False.elim ((HaarSystem.Index.branch_components_ne G H i) (by
      simpa [hchain.2] using hsame))
  by_cases hright_two : 2 ≤ i.branch.1.2.card
  · rcases exists_branch_support_eq_right_of_two_le_card_local
      (T := T) i.branch.2 hright_two
      (H.binaryRefinement_childs_eq_tops G) with ⟨q, hq, hq_support⟩
    have hsingleton_false :
        ∀ child : Set α,
          (((chain (i.deepness G H)).1.1 = {child} ∧ haarBranchSupport q = child) ∨
            ((chain (i.deepness G H)).1.2 = {child} ∧ haarBranchSupport q = child)) →
            i.level = (chain (i.deepness G H)).2 + 1 := by
      intro child hside
      exfalso
      rcases hside with hside | hside
      · have hchild_mem_left : child ∈ i.branch.1.1 := by
          have : child ∈ ({child} : Finset (Set α)) := Finset.mem_singleton_self child
          simpa [show i.branch.1.1 = {child} by simpa [hchain.2] using hside.1] using this
        have hchild_part : child ∈ G.grid.partitions (i.level + 1) :=
          (H.binaryRefinement.childs_are_children i.level i.cell i.hcell i.hsplit child).1
            ((T.TreeStructureChilds i.branch.1 i.branch.2).1 hchild_mem_left) |>.1
        have hq_support_right :
            haarBranchSupport q = UnbalancedHaarWavelet.branchSupport i.branch.1.2 := by
          simpa [haarBranchSupport, hq_support]
        exact (H.branchSupport_right_ne_partition_cell_of_two_le_card G i.branch.2
          hright_two hchild_part) (by simpa [hq_support_right] using hside.2)
      · have hcard_one : i.branch.1.2.card = 1 := by
          rw [show i.branch.1.2 = {child} by simpa [hchain.2] using hside.1]
          simp
        omega
    have hext :=
      LongChain_to_Root.extend_one G H hchain.1 hq hlevel_false hsingleton_false
        (Or.inr (by simpa [haarBranchSupport, hchain.2, hq_support]))
    refine ⟨(fun k => if h : k ≤ i.deepness G H then chain k else (q, i.level)),
      hext.1, ?_⟩
    rw [hext.2]
    simpa [haarBranchSupport, hq_support]
  · have hright_card_one : i.branch.1.2.card = 1 := by
      have hpos : 0 < i.branch.1.2.card := Finset.card_pos.2 (T.NonemptyPairs i.branch.1 i.branch.2).2
      omega
    obtain ⟨child, hright_singleton⟩ := Finset.card_eq_one.mp hright_card_one
    have hchild_mem_right : child ∈ i.branch.1.2 := by
      rw [hright_singleton]
      simp
    have hchild_part : child ∈ G.grid.partitions (i.level + 1) :=
      (H.binaryRefinement.childs_are_children i.level i.cell i.hcell i.hsplit child).1
        ((T.TreeStructureChilds i.branch.1 i.branch.2).2 hchild_mem_right) |>.1
    have hright_support_child :
        UnbalancedHaarWavelet.branchSupport i.branch.1.2 = child := by
      rw [hright_singleton]
      simp [UnbalancedHaarWavelet.branchSupport]
    by_cases hchild_split : 2 ≤ (G.childrenFinset (i.level + 1) child).card
    · let q := (H.binaryRefinement.tree (i.level + 1) child hchild_part hchild_split).Root
      have hsingleton :
          ∀ c : Set α,
            (((chain (i.deepness G H)).1.1 = {c} ∧ haarBranchSupport q = c) ∨
              ((chain (i.deepness G H)).1.2 = {c} ∧ haarBranchSupport q = c)) →
              i.level + 1 = (chain (i.deepness G H)).2 + 1 := by
        intro c _hside
        simp [hchain.2]
      have hq_support : haarBranchSupport q = child := by
        simpa [q] using H.haarBranchSupport_root_eq_cell G hchild_split
      have hext :=
        LongChain_to_Root.extend_one G H hchain.1
          (show q ∈ (H.binaryRefinement.tree (i.level + 1) child hchild_part hchild_split).Branches by
            simpa [q] using
              (H.binaryRefinement.tree (i.level + 1) child hchild_part hchild_split).RootinBranches)
          (by intro hsame; exact False.elim ((HaarSystem.Index.branch_components_ne G H i)
            (by simpa [hchain.2] using hsame)))
          hsingleton
          (Or.inr (by simpa [hchain.2, hright_support_child, hq_support]))
      refine ⟨(fun k => if h : k ≤ i.deepness G H then chain k else (q, i.level + 1)),
        hext.1, ?_⟩
      rw [hext.2]
      simpa [q, hright_support_child] using hq_support
    · have hchild_card : (G.childrenFinset (i.level + 1) child).card = 1 :=
        G.children_card_eq_one_of_not_ge_two (i.level + 1) child hchild_part hchild_split
      have hsingleton :
          ∀ c : Set α,
            (((chain (i.deepness G H)).1.1 = {c} ∧ child = c) ∨
              ((chain (i.deepness G H)).1.2 = {c} ∧ child = c)) →
              i.level + 1 = (chain (i.deepness G H)).2 + 1 := by
        intro c _hside
        simp [hchain.2]
      have hext :=
        LongChain_to_Root.extend_one_degenerate G H hchain.1 hchild_part hchild_card
          (by intro hsame; exact False.elim ((HaarSystem.Index.branch_components_ne G H i)
            (by simpa [hchain.2] using hsame)))
          hsingleton
          (Or.inr (by simpa [hchain.2, hright_support_child]))
      refine ⟨(fun k => if h : k ≤ i.deepness G H then chain k
          else ((({child} : Finset (Set α)), ({child} : Finset (Set α))), i.level + 1)),
        hext.1, ?_⟩
      rw [hext.2]
      simpa [hright_support_child]

/-- The zero-th level of the induced binary grid consists only of the whole ambient space. -/
lemma HaarSystem.nodesAtDeepness_zero_eq_singleton
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) :
    H.nodesAtDeepness G 0 = {Set.univ} := by
  ext S
  constructor
  · intro hS
    rcases hS with ⟨chain, hchain, hsupp⟩
    rcases hchain with ⟨hzero, _hroot_level, _hmem, _hlevel, _hsingleton, _hstep⟩
    simp [← hsupp, hzero]
  · intro hS
    have hSuniv : S = Set.univ := by simpa using hS
    rw [hSuniv]
    have hcell : Set.univ ∈ G.grid.partitions 0 := by
      simp [G.grid.first_partition_eq_univ]
    by_cases hsplit : 2 ≤ (G.childrenFinset 0 Set.univ).card
    · let root := (H.binaryRefinement.tree 0 Set.univ hcell hsplit).Root
      refine ⟨fun _ => (root, 0), ?_, ?_⟩
      · refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
        · simpa [root] using H.haarBranchSupport_root_eq_cell G hsplit
        · intro i hi
          have hi0 : i = 0 := by omega
          subst i
          refine ⟨Set.univ, hcell, Or.inr ?_⟩
          exact ⟨hsplit, by
            simpa [root] using
              (H.binaryRefinement.tree 0 Set.univ hcell hsplit).RootinBranches⟩
        · intro i hi
          omega
        · intro i hi
          omega
        · intro i hi
          omega
      · simpa [root] using H.haarBranchSupport_root_eq_cell G hsplit
    · have hcard : (G.childrenFinset 0 Set.univ).card = 1 :=
        G.children_card_eq_one_of_not_ge_two 0 Set.univ hcell hsplit
      refine ⟨fun _ => ((({Set.univ} : Finset (Set α)), ({Set.univ} : Finset (Set α))), 0), ?_, ?_⟩
      · refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
        · simp
        · intro i hi
          have hi0 : i = 0 := by omega
          subst i
          exact ⟨Set.univ, hcell, Or.inl ⟨hcard, rfl, rfl⟩⟩
        · intro i hi
          omega
        · intro i hi
          omega
        · intro i hi
          omega
      · simp

/-- Two nodes at the same deepness are either identical or disjoint. -/
lemma HaarSystem.nodesAtDeepness_eq_or_disjoint
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    (n : ℕ) (S₁ S₂ : Set α)
    (hS₁ : S₁ ∈ H.nodesAtDeepness G n)
    (hS₂ : S₂ ∈ H.nodesAtDeepness G n) :
    S₁ = S₂ ∨ Disjoint S₁ S₂ := by
  classical
  rcases hS₁ with ⟨chain₁, hchain₁, hsupp₁⟩
  rcases hS₂ with ⟨chain₂, hchain₂, hsupp₂⟩
  have hcases :=
    LongChain_to_Root.eq_or_disjoint_final_of_same_length G H hchain₁ hchain₂
  simpa [hsupp₁, hsupp₂] using hcases

/-- Any two binary decompositions of the same node into children at the next deepness agree up
to swapping the two children. -/
lemma HaarSystem.binaryChildren_unique_up_to_swap
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G))
    {n : ℕ} {S : Set α} {AB CD : Set α × Set α}
    (hAB_ne : AB.1 ≠ AB.2)
    (hAB1 : AB.1 ∈ H.nodesAtDeepness G (n + 1))
    (hAB2 : AB.2 ∈ H.nodesAtDeepness G (n + 1))
    (hAB1_sub : AB.1 ⊆ S) (hAB2_sub : AB.2 ⊆ S)
    (hAB_union : S = AB.1 ∪ AB.2)
    (hAB_disj : Disjoint AB.1 AB.2)
    (hCD_ne : CD.1 ≠ CD.2)
    (hCD1 : CD.1 ∈ H.nodesAtDeepness G (n + 1))
    (hCD2 : CD.2 ∈ H.nodesAtDeepness G (n + 1))
    (hCD1_sub : CD.1 ⊆ S) (hCD2_sub : CD.2 ⊆ S)
    (hCD_union : S = CD.1 ∪ CD.2)
    (hCD_disj : Disjoint CD.1 CD.2) :
    CD = AB ∨ CD = (AB.2, AB.1) := by
  classical
  have hCD1_nonempty : CD.1.Nonempty := by
    by_contra h_empty
    have h_eq_empty : CD.1 = ∅ := Set.not_nonempty_iff_eq_empty.mp h_empty
    have hμ_zero : G.μ CD.1 = 0 := by simp [h_eq_empty]
    have hμ_pos : 0 < G.μ CD.1 :=
      H.measure_pos_of_mem_nodesAtDeepness G hCD1
    rw [hμ_zero] at hμ_pos
    exact (lt_irrefl 0 hμ_pos).elim
  have hCD1_eq_left_or_right : CD.1 = AB.1 ∨ CD.1 = AB.2 := by
    have hleft := H.nodesAtDeepness_eq_or_disjoint G (n + 1) CD.1 AB.1 hCD1 hAB1
    have hright := H.nodesAtDeepness_eq_or_disjoint G (n + 1) CD.1 AB.2 hCD1 hAB2
    rcases hleft with hleft_eq | hleft_disj
    · exact Or.inl hleft_eq
    rcases hright with hright_eq | hright_disj
    · exact Or.inr hright_eq
    exfalso
    rcases hCD1_nonempty with ⟨x, hx⟩
    have hxS : x ∈ S := hCD1_sub hx
    have hxAB : x ∈ AB.1 ∪ AB.2 := by simpa [hAB_union] using hxS
    rcases hxAB with hxAB1 | hxAB2
    · exact (Set.disjoint_left.mp hleft_disj hx hxAB1).elim
    · exact (Set.disjoint_left.mp hright_disj hx hxAB2).elim
  rcases hCD1_eq_left_or_right with hCD1_left | hCD1_right
  · left
    have hCD2_right : CD.2 = AB.2 := by
      ext x
      constructor
      · intro hx
        have hxS : x ∈ S := hCD2_sub hx
        have hxAB : x ∈ AB.1 ∪ AB.2 := by simpa [hAB_union] using hxS
        rcases hxAB with hxAB1 | hxAB2
        · have hxCD1 : x ∈ CD.1 := by simpa [hCD1_left] using hxAB1
          exact (Set.disjoint_left.mp hCD_disj hxCD1 hx).elim
        · exact hxAB2
      · intro hx
        have hxS : x ∈ S := by
          rw [hAB_union]
          exact Or.inr hx
        have hxCD : x ∈ CD.1 ∪ CD.2 := by simpa [hCD_union] using hxS
        rcases hxCD with hxCD1 | hxCD2
        · have hxAB1 : x ∈ AB.1 := by simpa [hCD1_left] using hxCD1
          exact (Set.disjoint_left.mp hAB_disj hxAB1 hx).elim
        · exact hxCD2
    ext <;> simp [hCD1_left, hCD2_right]
  · right
    have hCD2_left : CD.2 = AB.1 := by
      ext x
      constructor
      · intro hx
        have hxS : x ∈ S := hCD2_sub hx
        have hxAB : x ∈ AB.1 ∪ AB.2 := by simpa [hAB_union] using hxS
        rcases hxAB with hxAB1 | hxAB2
        · exact hxAB1
        · have hxCD1 : x ∈ CD.1 := by simpa [hCD1_right] using hxAB2
          exact (Set.disjoint_left.mp hCD_disj hxCD1 hx).elim
      · intro hx
        have hxS : x ∈ S := by
          rw [hAB_union]
          exact Or.inl hx
        have hxCD : x ∈ CD.1 ∪ CD.2 := by simpa [hCD_union] using hxS
        rcases hxCD with hxCD1 | hxCD2
        · have hxAB2 : x ∈ AB.2 := by simpa [hCD1_right] using hxCD1
          exact (Set.disjoint_left.mp hAB_disj hx hxAB2).elim
        · exact hxCD2
    ext <;> simp [hCD1_right, hCD2_left]








/-- Consecutive deepness levels refine each other. -/
lemma HaarSystem.nodesAtDeepness_refines_succ
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) :
    ∀ n T, T ∈ H.nodesAtDeepness G (n + 1) →
      ∃ S ∈ H.nodesAtDeepness G n, T ⊆ S := by
  classical
  intro n T hT
  rcases (H.mem_nodesAtDeepness_iff G (n + 1) T).1 hT with
    ⟨chain, hchain, hT_supp⟩
  have hchain_n : LongChain_to_Root G H n chain := by
    rcases hchain with ⟨hzero, hroot_level, hmem, hlevel, hsingleton, hstep⟩
    exact ⟨hzero, hroot_level,
      (fun i hi => hmem i (by omega)),
      (fun i hi => hlevel i (by omega)),
      (fun i hi => hsingleton i (by omega)),
      (fun i hi => hstep i (by omega))⟩
  refine ⟨haarBranchSupport (chain n).1, ?_, ?_⟩
  · exact (H.mem_nodesAtDeepness_iff G n (haarBranchSupport (chain n).1)).2
      ⟨chain, hchain_n, rfl⟩
  · intro x hx
    have hsub := hchain.support_succ_subset G H (k := n) (by omega)
    exact hsub (by simpa [hT_supp] using hx)

/-- A node at deepness `n` has either one degenerate child, equal to itself, or two
genuine branch children given by the two sides of a Haar branch. -/
lemma HaarSystem.node_has_one_or_two_children
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) {n : ℕ} {S : Set α}
    (hS : S ∈ H.nodesAtDeepness G n) :
    (∃ C : Set α,
      C ∈ H.nodesAtDeepness G (n + 1) ∧ C = S ∧
        ∃ (level : ℕ) (cell : Set α),
          cell ∈ G.grid.partitions level ∧
            (G.childrenFinset level cell).card = 1 ∧ S = cell) ∨
    (∃ i : H.Index,
      i.deepness G H = n ∧ i.branchSupport G H = S ∧
        UnbalancedHaarWavelet.branchSupport i.branch.1.1 ≠
          UnbalancedHaarWavelet.branchSupport i.branch.1.2 ∧
        UnbalancedHaarWavelet.branchSupport i.branch.1.1 ∈
          H.nodesAtDeepness G (n + 1) ∧
        UnbalancedHaarWavelet.branchSupport i.branch.1.2 ∈
          H.nodesAtDeepness G (n + 1) ∧
        UnbalancedHaarWavelet.branchSupport i.branch.1.1 ⊆ S ∧
        UnbalancedHaarWavelet.branchSupport i.branch.1.2 ⊆ S ∧
        S =
          UnbalancedHaarWavelet.branchSupport i.branch.1.1 ∪
            UnbalancedHaarWavelet.branchSupport i.branch.1.2 ∧
        Disjoint
          (UnbalancedHaarWavelet.branchSupport i.branch.1.1)
          (UnbalancedHaarWavelet.branchSupport i.branch.1.2)) := by
  classical
  rcases (H.mem_nodesAtDeepness_iff G n S).1 hS with
    ⟨chain, hchain, hS_supp⟩
  rcases hchain.2.2.1 n le_rfl with
    ⟨cell, hcell, hdeg_or_branch⟩
  rcases hdeg_or_branch with hdeg | hbranch
  · rcases hdeg with ⟨hcard, hleft, hright⟩
    left
    have hcell_supp :
        haarBranchSupport (chain n).1 = cell := by
      simp [haarBranchSupport, Combinatorial_Support, hleft, hright,
        UnbalancedHaarWavelet.branchSupport]
    have hS_cell : S = cell := by
      rw [← hS_supp, hcell_supp]
    obtain ⟨child, hchild_mem, hcell_eq_child⟩ :=
      G.eq_only_child_of_children_card_eq_one (chain n).2 cell hcard hcell
    have hcell_next : cell ∈ G.grid.partitions ((chain n).2 + 1) := by
      simpa [← hcell_eq_child] using hchild_mem.1
    by_cases hsplit_next : 2 ≤ (G.childrenFinset ((chain n).2 + 1) cell).card
    · let q :=
        (H.binaryRefinement.tree ((chain n).2 + 1) cell hcell_next hsplit_next).Root
      have hq :
          q ∈
            (H.binaryRefinement.tree ((chain n).2 + 1) cell hcell_next
              hsplit_next).Branches :=
        (H.binaryRefinement.tree ((chain n).2 + 1) cell hcell_next
          hsplit_next).RootinBranches
      have hq_supp : haarBranchSupport q = cell :=
        H.haarBranchSupport_root_eq_cell G hsplit_next
      have hlevel :
          (chain n).1.1 = (chain n).1.2 →
            (chain n).2 + 1 = (chain n).2 + 1 := by
        intro _; rfl
      have hsingleton :
          ∀ child' : Set α,
            (((chain n).1.1 = {child'} ∧ haarBranchSupport q = child') ∨
              ((chain n).1.2 = {child'} ∧ haarBranchSupport q = child')) →
              (chain n).2 + 1 = (chain n).2 + 1 := by
        intro _ _; rfl
      have hstep :
          haarBranchSupport q =
              UnbalancedHaarWavelet.branchSupport (chain n).1.1 ∨
            haarBranchSupport q =
              UnbalancedHaarWavelet.branchSupport (chain n).1.2 := by
        left
        calc
          haarBranchSupport q = cell := hq_supp
          _ = UnbalancedHaarWavelet.branchSupport (chain n).1.1 := by
                rw [hleft]
                simp [UnbalancedHaarWavelet.branchSupport]
      rcases LongChain_to_Root.extend_one G H hchain hq hlevel hsingleton hstep with
        ⟨hchain', hlast⟩
      refine ⟨cell, ?_, by simpa [hS_cell], (chain n).2, cell, hcell, hcard, hS_cell⟩
      exact (H.mem_nodesAtDeepness_iff G (n + 1) cell).2
        ⟨_, hchain', by simpa [hlast, q, hq_supp]⟩
    · have hcard_next : (G.childrenFinset ((chain n).2 + 1) cell).card = 1 :=
        G.children_card_eq_one_of_not_ge_two ((chain n).2 + 1) cell hcell_next hsplit_next
      have hlevel :
          (chain n).1.1 = (chain n).1.2 →
            (chain n).2 + 1 = (chain n).2 + 1 := by
        intro _; rfl
      have hsingleton :
          ∀ child' : Set α,
            (((chain n).1.1 = {child'} ∧ cell = child') ∨
              ((chain n).1.2 = {child'} ∧ cell = child')) →
              (chain n).2 + 1 = (chain n).2 + 1 := by
        intro _ _; rfl
      have hstep :
          cell = UnbalancedHaarWavelet.branchSupport (chain n).1.1 ∨
            cell = UnbalancedHaarWavelet.branchSupport (chain n).1.2 := by
        left
        rw [hleft]
        simp [UnbalancedHaarWavelet.branchSupport]
      rcases LongChain_to_Root.extend_one_degenerate G H hchain hcell_next hcard_next
          hlevel hsingleton hstep with
        ⟨hchain', hlast⟩
      refine ⟨cell, ?_, by simpa [hS_cell], (chain n).2, cell, hcell, hcard, hS_cell⟩
      exact (H.mem_nodesAtDeepness_iff G (n + 1) cell).2
        ⟨_, hchain', by
          simpa [hlast, haarBranchSupport_degenerate_singleton]⟩
  · rcases hbranch with ⟨hsplit, hmem_branch⟩
    right
    let i : H.Index :=
      { level := (chain n).2
        cell := cell
        hcell := hcell
        hsplit := hsplit
        branch := ⟨(chain n).1, hmem_branch⟩ }
    have hi_end : chain n = (i.branch.1, i.level) := by rfl
    have hideep : i.deepness G H = n :=
      i.deepness_eq_of_LongChain_to_Root G H hchain hi_end
    have hbranchSupport : i.branchSupport G H = S := by
      simpa [i, HaarSystem.Index.branchSupport] using hS_supp
    have hleft_mem :
        UnbalancedHaarWavelet.branchSupport i.branch.1.1 ∈
          H.nodesAtDeepness G (n + 1) := by
      simpa [hideep] using i.left_branchSupport_mem_nodesAtDeepness_succ G H
    have hright_mem :
        UnbalancedHaarWavelet.branchSupport i.branch.1.2 ∈
          H.nodesAtDeepness G (n + 1) := by
      simpa [hideep] using i.right_branchSupport_mem_nodesAtDeepness_succ G H
    have hdisj :
        Disjoint
          (UnbalancedHaarWavelet.branchSupport i.branch.1.1)
          (UnbalancedHaarWavelet.branchSupport i.branch.1.2) :=
      H.branchSupport_components_disjoint G i.branch
    have hleft_sub :
        UnbalancedHaarWavelet.branchSupport i.branch.1.1 ⊆ S := by
      intro x hx
      exact by
        rw [← hbranchSupport]
        exact branchSupport_left_subset_haarBranchSupport i.branch.1 hx
    have hright_sub :
        UnbalancedHaarWavelet.branchSupport i.branch.1.2 ⊆ S := by
      intro x hx
      exact by
        rw [← hbranchSupport]
        exact branchSupport_right_subset_haarBranchSupport i.branch.1 hx
    have hunion :
        S =
          UnbalancedHaarWavelet.branchSupport i.branch.1.1 ∪
            UnbalancedHaarWavelet.branchSupport i.branch.1.2 := by
      calc
        S = i.branchSupport G H := hbranchSupport.symm
        _ = UnbalancedHaarWavelet.branchSupport i.branch.1.1 ∪
              UnbalancedHaarWavelet.branchSupport i.branch.1.2 := by
            simpa [HaarSystem.Index.branchSupport] using
              haarBranchSupport_eq_union_branchSupport i.branch.1
    have hne :
        UnbalancedHaarWavelet.branchSupport i.branch.1.1 ≠
          UnbalancedHaarWavelet.branchSupport i.branch.1.2 := by
      intro heq
      have hself :
          Disjoint
            (UnbalancedHaarWavelet.branchSupport i.branch.1.1)
            (UnbalancedHaarWavelet.branchSupport i.branch.1.1) := by
        simpa [heq] using hdisj
      have hempty :
          UnbalancedHaarWavelet.branchSupport i.branch.1.1 = ∅ := by
        ext x
        constructor
        · intro hx
          exact (Set.disjoint_left.mp hself hx hx).elim
        · intro hx
          simpa using hx
      have hμpos :=
        H.measure_pos_of_mem_nodesAtDeepness G hleft_mem
      have hμzero :
          G.μ (UnbalancedHaarWavelet.branchSupport i.branch.1.1) = 0 := by
        simp [hempty]
      rw [hμzero] at hμpos
      exact (lt_irrefl _ hμpos).elim
    exact ⟨i, hideep, hbranchSupport, hne, hleft_mem, hright_mem,
      hleft_sub, hright_sub, hunion, hdisj⟩

/-- Every deepness level covers the whole space. -/
lemma HaarSystem.nodesAtDeepness_cover_univ
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) :
    ∀ n, (⋃ S : Set α, ⋃ _ : S ∈ H.nodesAtDeepness G n, S) = Set.univ := by
  classical
  intro n
  induction n with
  | zero =>
      rw [H.nodesAtDeepness_zero_eq_singleton G]
      ext x
      simp
  | succ n ih =>
      ext x
      constructor
      · intro _
        trivial
      · intro _
        have hx_level_n :
            x ∈ (⋃ S : Set α, ⋃ _ : S ∈ H.nodesAtDeepness G n, S) := by
          rw [ih]
          trivial
        rcases Set.mem_iUnion.1 hx_level_n with ⟨S, hxS'⟩
        rcases Set.mem_iUnion.1 hxS' with ⟨hS, hxS⟩
        rcases HaarSystem.node_has_one_or_two_children G H hS with hunary | hbinary
        · rcases hunary with ⟨C, hC, hCeq, _⟩
          exact Set.mem_iUnion.2
            ⟨C, Set.mem_iUnion.2 ⟨hC, by simpa [hCeq] using hxS⟩⟩
        · rcases hbinary with
            ⟨i, hideep, hbranchSupport, _hne, hleft_mem, hright_mem,
              _hleft_sub, _hright_sub, hunion, _hdisj⟩
          have hx_union :
              x ∈
                UnbalancedHaarWavelet.branchSupport i.branch.1.1 ∪
                  UnbalancedHaarWavelet.branchSupport i.branch.1.2 := by
            simpa [hunion] using hxS
          rcases hx_union with hx_left | hx_right
          · exact Set.mem_iUnion.2
              ⟨UnbalancedHaarWavelet.branchSupport i.branch.1.1,
                Set.mem_iUnion.2 ⟨by simpa [hideep] using hleft_mem, hx_left⟩⟩
          · exact Set.mem_iUnion.2
              ⟨UnbalancedHaarWavelet.branchSupport i.branch.1.2,
                Set.mem_iUnion.2 ⟨by simpa [hideep] using hright_mem, hx_right⟩⟩

/-- Main structure theorem for the unary-binary grid induced by Haar-branch supports.

At each deepness level the supports form a partition of the space.  The next level
refines the previous one, and every node has either a single degenerate child equal to
itself, or two genuine children given by the two sides of a Haar branch. -/
theorem HaarSystem.binaryGrid_structure
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (H : HaarSystem (G := G)) :
  H.nodesAtDeepness G 0 = {Set.univ} ∧
  (∀ n S₁ S₂,
    S₁ ∈ H.nodesAtDeepness G n → S₂ ∈ H.nodesAtDeepness G n →
    S₁ = S₂ ∨ Disjoint S₁ S₂) ∧
  (∀ n, (⋃ S : Set α, ⋃ _ : S ∈ H.nodesAtDeepness G n, S) = Set.univ) ∧
  (∀ n T, T ∈ H.nodesAtDeepness G (n + 1) →
    ∃ S ∈ H.nodesAtDeepness G n, T ⊆ S) ∧
  (∀ n S, S ∈ H.nodesAtDeepness G n →
    (∃ C : Set α,
      C ∈ H.nodesAtDeepness G (n + 1) ∧ C = S ∧
        ∃ (level : ℕ) (cell : Set α),
          cell ∈ G.grid.partitions level ∧
            (G.childrenFinset level cell).card = 1 ∧ S = cell) ∨
    (∃ i : H.Index,
      i.deepness G H = n ∧ i.branchSupport G H = S ∧
        UnbalancedHaarWavelet.branchSupport i.branch.1.1 ≠
          UnbalancedHaarWavelet.branchSupport i.branch.1.2 ∧
        UnbalancedHaarWavelet.branchSupport i.branch.1.1 ∈
          H.nodesAtDeepness G (n + 1) ∧
        UnbalancedHaarWavelet.branchSupport i.branch.1.2 ∈
          H.nodesAtDeepness G (n + 1) ∧
        UnbalancedHaarWavelet.branchSupport i.branch.1.1 ⊆ S ∧
        UnbalancedHaarWavelet.branchSupport i.branch.1.2 ⊆ S ∧
        S =
          UnbalancedHaarWavelet.branchSupport i.branch.1.1 ∪
            UnbalancedHaarWavelet.branchSupport i.branch.1.2 ∧
        Disjoint
          (UnbalancedHaarWavelet.branchSupport i.branch.1.1)
          (UnbalancedHaarWavelet.branchSupport i.branch.1.2))) := by
  exact ⟨H.nodesAtDeepness_zero_eq_singleton G,
    (fun n S₁ S₂ hS₁ hS₂ => H.nodesAtDeepness_eq_or_disjoint G n S₁ S₂ hS₁ hS₂),
    H.nodesAtDeepness_cover_univ G,
    H.nodesAtDeepness_refines_succ G,
    (fun n S hS => HaarSystem.node_has_one_or_two_children G H hS)⟩

end UnbalancedHaarWavelet
