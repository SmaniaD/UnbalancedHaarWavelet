import UnbalancedHaarWavelet.Basic
import LaminarFamiliesMaximalBinaryTrees
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Denumerable
import UnbalancedHaarWavelet.GridDefinition
import UnbalancedHaarWavelet.HaarWavelets_def_Martingale
import UnbalancedHaarWavelet.HaarWaveletsDenseSpan
import UnbalancedHaarWavelet.HaarWaveletsOrthogonality
import UnbalancedHaarWavelet.HaarWaveletsUnconditionalBasis


/-!
Coefficient formulas for the full Haar family.

This file defines the concrete Haar coefficient functional: pair a function
with the selected full-Haar vector and divide by its `L²` square norm.  For a
wavelet supported on a branch split `(L, R)`, that square norm is written
explicitly as `1 / μ(L) + 1 / μ(R)`.

The main results say that these concrete formulas are the only possible
coefficients in several common `Lp` convergence situations.  We identify the
coefficients of a `HasSum` expansion over the full Haar index set, identify the
coefficients of a strongly convergent sequence of partial sums along any
injective sequence of Haar indices, and then use the unconditional Schauder
basis theorem to get the concrete full-Haar expansion for every `L^p` function
when `1 < p < ∞`.
-/
set_option linter.style.header false

namespace UnbalancedHaarWavelet

open UnconditionalCriterion
open MeasureTheory
open Filter

open scoped Topology

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- The explicit `L²` square norm of the local Haar wavelet on a branch split `(L, R)`. -/
def haarWaveletL2NormSq
    (μ : Measure α) (L R : Set α) : ℝ :=
  1 / (μ L).toReal + 1 / (μ R).toReal

/--
The formal Haar coefficient of a function against the local wavelet on `(L, R)`.

Mathematically this is
`∫ f ψ_(L,R) dμ / ‖ψ_(L,R)‖₂²`, with
`‖ψ_(L,R)‖₂² = 1 / μ(L) + 1 / μ(R)` in the normalization used here.
-/
def haarWaveletCoeff
    (μ : Measure α) (L R : Set α) (f : α → ℝ) : ℝ :=
  (∫ x, f x * haarWavelet μ L R x ∂μ) / haarWaveletL2NormSq μ L R

/-- Unfolds the explicit local Haar square norm. -/
@[simp]
lemma haarWaveletL2NormSq_def
    (μ : Measure α) (L R : Set α) :
    haarWaveletL2NormSq μ L R =
      1 / (μ L).toReal + 1 / (μ R).toReal := rfl

/-- Unfolds the local Haar coefficient into its integral-over-square-norm formula. -/
@[simp]
lemma haarWaveletCoeff_def
    (μ : Measure α) (L R : Set α) (f : α → ℝ) :
    haarWaveletCoeff μ L R f =
      (∫ x, f x * haarWavelet μ L R x ∂μ) /
        (1 / (μ L).toReal + 1 / (μ R).toReal) := rfl

/-- The explicit denominator agrees with the square integral already proved for Haar wavelets. -/
theorem integral_haarWavelet_mul_self_eq_l2NormSq
    (μ : Measure α) [IsFiniteMeasure μ]
    (L R : Set α)
    (hLR : Disjoint L R)
    (hL_meas : MeasurableSet L)
    (hR_meas : MeasurableSet R)
    (hL_pos : 0 < μ L)
    (hR_pos : 0 < μ R) :
    ∫ x, haarWavelet μ L R x * haarWavelet μ L R x ∂μ =
      haarWaveletL2NormSq μ L R := by
  simpa [haarWaveletL2NormSq] using
    integral_haarWavelet_mul_self_eq μ L R hLR hL_meas hR_meas hL_pos hR_pos

/-- The explicit `L²` square norm of a full-Haar-system vector. -/
def FullHaarSystem.indexL2NormSq
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G)) :
    F.Index → ℝ
  | .alpha => 1 / (G.μ Set.univ).toReal
  | .wavelet j =>
      haarWaveletL2NormSq G.μ
        (branchSupport j.branch.1.1)
        (branchSupport j.branch.1.2)

/--
The concrete coefficient formula for the full Haar system:
`coeff_i(f) = ∫ f φ_i dμ / ‖φ_i‖₂²`.

For wavelet indices, `‖φ_i‖₂²` unfolds to
`1 / μ(L_i) + 1 / μ(R_i)`, where `L_i` and `R_i` are the two branch supports.
-/
def FullHaarSystem.coeff
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (f : α → ℝ) (i : F.Index) : ℝ :=
  (∫ x, f x * F.function G i x ∂G.μ) / F.indexL2NormSq G i

/-- The square norm of the father function is the reciprocal of the total mass. -/
@[simp]
lemma FullHaarSystem.indexL2NormSq_alpha
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G)) :
    F.indexL2NormSq G .alpha = 1 / (G.μ Set.univ).toReal := rfl

/-- The square norm of a wavelet index is the sum of the reciprocal side masses. -/
@[simp]
lemma FullHaarSystem.indexL2NormSq_wavelet
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (j : F.toHaarSystem.Index) :
    F.indexL2NormSq G (.wavelet j) =
      1 / (G.μ (branchSupport j.branch.1.1)).toReal +
        1 / (G.μ (branchSupport j.branch.1.2)).toReal := rfl

/-- The full-Haar coefficient of the father function is its normalized integral pairing. -/
@[simp]
lemma FullHaarSystem.coeff_alpha
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (f : α → ℝ) :
    F.coeff G f .alpha =
      (∫ x, f x * F.alphaFunction x ∂G.μ) /
        (1 / (G.μ Set.univ).toReal) := rfl

/-- The full-Haar coefficient of a wavelet is its normalized integral pairing. -/
@[simp]
lemma FullHaarSystem.coeff_wavelet
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (f : α → ℝ) (j : F.toHaarSystem.Index) :
    F.coeff G f (.wavelet j) =
      (∫ x, f x * HaarSystem.wavelet G F.toHaarSystem j x ∂G.μ) /
        (1 / (G.μ (branchSupport j.branch.1.1)).toReal +
          1 / (G.μ (branchSupport j.branch.1.2)).toReal) := rfl

/-- The square integral of the father function. -/
theorem FullHaarSystem.integral_alpha_mul_self_eq_indexL2NormSq
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G)) :
    ∫ x, F.function G .alpha x * F.function G .alpha x ∂G.μ =
      F.indexL2NormSq G .alpha := by
  letI : IsFiniteMeasure G.μ := G.isFinite
  let c : ℝ := 1 / (G.μ Set.univ).toReal
  have hμuniv_pos : 0 < G.μ Set.univ := by
    simpa [G.grid.first_partition_eq_univ] using
      G.positive_measure 0 Set.univ (by simp [G.grid.first_partition_eq_univ])
  have hμreal_ne : (G.μ Set.univ).toReal ≠ 0 := by
    exact (ENNReal.toReal_pos hμuniv_pos.ne'
      (MeasureTheory.measure_lt_top (μ := G.μ) Set.univ).ne).ne'
  have hfun :
      (fun x => F.function G .alpha x * F.function G .alpha x)
        = fun _ => c * c := by
    funext x
    simp [FullHaarSystem.function, F.alphaFunction_def, normalizedAlphaFunction, c]
  rw [hfun, MeasureTheory.integral_const]
  rw [MeasureTheory.measureReal_def]
  simp [FullHaarSystem.indexL2NormSq, c, smul_eq_mul, div_eq_mul_inv]
  field_simp [hμreal_ne]

/-- The square integral of a full Haar vector is exactly the explicit denominator. -/
theorem FullHaarSystem.integral_function_mul_self_eq_indexL2NormSq
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (i : F.Index) :
    ∫ x, F.function G i x * F.function G i x ∂G.μ =
      F.indexL2NormSq G i := by
  letI : IsFiniteMeasure G.μ := G.isFinite
  cases i with
  | alpha =>
      exact F.integral_alpha_mul_self_eq_indexL2NormSq G
  | wavelet j =>
      simpa [FullHaarSystem.function, FullHaarSystem.indexL2NormSq, haarWaveletL2NormSq,
        HaarSystem.wavelet, F.haarWavelets_def] using
        integral_haarWavelet_mul_self_eq_l2NormSq G.μ
          (branchSupport j.branch.1.1) (branchSupport j.branch.1.2)
          (by
            rcases j with ⟨n, Q, hQ, hsplit, p⟩
            let T := F.binaryRefinement.tree n Q hQ hsplit
            have hp_childs : p.1.1 ⊆ T.Childs ∧ p.1.2 ⊆ T.Childs :=
              T.TreeStructureChilds p.1 p.2
            have hp1_part : ∀ s, s ∈ p.1.1 → s ∈ G.grid.partitions (n + 1) := by
              intro s hs
              exact (F.binaryRefinement.childs_are_children n Q hQ hsplit s).1
                (hp_childs.1 hs) |>.1
            have hp2_part : ∀ s, s ∈ p.1.2 → s ∈ G.grid.partitions (n + 1) := by
              intro s hs
              exact (F.binaryRefinement.childs_are_children n Q hQ hsplit s).1
                (hp_childs.2 hs) |>.1
            have hAB_cells : Disjoint p.1.1 p.1.2 := T.DisjointComponents p.1 p.2
            exact disjoint_branchSupport_of_finset_disjoint
              G n p.1.1 p.1.2 hp1_part hp2_part hAB_cells)
          (by
            rcases j with ⟨n, Q, hQ, hsplit, p⟩
            let T := F.binaryRefinement.tree n Q hQ hsplit
            have hp_childs : p.1.1 ⊆ T.Childs ∧ p.1.2 ⊆ T.Childs :=
              T.TreeStructureChilds p.1 p.2
            have hp1_part : ∀ s, s ∈ p.1.1 → s ∈ G.grid.partitions (n + 1) := by
              intro s hs
              exact (F.binaryRefinement.childs_are_children n Q hQ hsplit s).1
                (hp_childs.1 hs) |>.1
            exact measurableSet_branchSupport_of_partition G n p.1.1 hp1_part)
          (by
            rcases j with ⟨n, Q, hQ, hsplit, p⟩
            let T := F.binaryRefinement.tree n Q hQ hsplit
            have hp_childs : p.1.1 ⊆ T.Childs ∧ p.1.2 ⊆ T.Childs :=
              T.TreeStructureChilds p.1 p.2
            have hp2_part : ∀ s, s ∈ p.1.2 → s ∈ G.grid.partitions (n + 1) := by
              intro s hs
              exact (F.binaryRefinement.childs_are_children n Q hQ hsplit s).1
                (hp_childs.2 hs) |>.1
            exact measurableSet_branchSupport_of_partition G n p.1.2 hp2_part)
          (by
            rcases j with ⟨n, Q, hQ, hsplit, p⟩
            let T := F.binaryRefinement.tree n Q hQ hsplit
            have hp_childs : p.1.1 ⊆ T.Childs ∧ p.1.2 ⊆ T.Childs :=
              T.TreeStructureChilds p.1 p.2
            have hp_nonempty : p.1.1.Nonempty ∧ p.1.2.Nonempty := T.NonemptyPairs p.1 p.2
            have hp1_part : ∀ s, s ∈ p.1.1 → s ∈ G.grid.partitions (n + 1) := by
              intro s hs
              exact (F.binaryRefinement.childs_are_children n Q hQ hsplit s).1
                (hp_childs.1 hs) |>.1
            have hp1_pos_cells : ∀ s, s ∈ p.1.1 → 0 < G.μ s := by
              intro s hs
              exact G.positive_measure (n + 1) s (hp1_part s hs)
            exact measure_branchSupport_pos_of_nonempty G p.1.1 hp1_pos_cells hp_nonempty.1)
          (by
            rcases j with ⟨n, Q, hQ, hsplit, p⟩
            let T := F.binaryRefinement.tree n Q hQ hsplit
            have hp_childs : p.1.1 ⊆ T.Childs ∧ p.1.2 ⊆ T.Childs :=
              T.TreeStructureChilds p.1 p.2
            have hp_nonempty : p.1.1.Nonempty ∧ p.1.2.Nonempty := T.NonemptyPairs p.1 p.2
            have hp2_part : ∀ s, s ∈ p.1.2 → s ∈ G.grid.partitions (n + 1) := by
              intro s hs
              exact (F.binaryRefinement.childs_are_children n Q hQ hsplit s).1
                (hp_childs.2 hs) |>.1
            have hp2_pos_cells : ∀ s, s ∈ p.1.2 → 0 < G.μ s := by
              intro s hs
              exact G.positive_measure (n + 1) s (hp2_part s hs)
            exact measure_branchSupport_pos_of_nonempty G p.1.2 hp2_pos_cells hp_nonempty.2)

/-- The explicit denominator of every full Haar vector is nonzero. -/
theorem FullHaarSystem.indexL2NormSq_ne_zero
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (i : F.Index) :
    F.indexL2NormSq G i ≠ 0 := by
  letI : IsFiniteMeasure G.μ := G.isFinite
  cases i with
  | alpha =>
      have hμuniv_pos : 0 < G.μ Set.univ := by
        simpa [G.grid.first_partition_eq_univ] using
          G.positive_measure 0 Set.univ (by simp [G.grid.first_partition_eq_univ])
      have hμreal_ne : (G.μ Set.univ).toReal ≠ 0 := by
        exact (ENNReal.toReal_pos hμuniv_pos.ne'
          (MeasureTheory.measure_lt_top (μ := G.μ) Set.univ).ne).ne'
      simp [FullHaarSystem.indexL2NormSq, hμreal_ne]
  | wavelet j =>
      have hpos : 0 < ∫ x, F.function G (.wavelet j) x *
          F.function G (.wavelet j) x ∂G.μ := by
        simpa [FullHaarSystem.function] using
          HaarSystem.integral_wavelet_mul_self_pos G F.toHaarSystem j
      have hself := F.integral_function_mul_self_eq_indexL2NormSq G (.wavelet j)
      rw [hself] at hpos
      exact ne_of_gt hpos

/-- Full Haar functions are orthogonal, with their explicit square norm on the diagonal. -/
theorem FullHaarSystem.integral_function_mul_function_eq
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    [DecidableEq F.Index]
    (i j : F.Index) :
    ∫ x, F.function G i x * F.function G j x ∂G.μ =
      if i = j then F.indexL2NormSq G i else 0 := by
  classical
  by_cases hij : i = j
  · subst hij
    simp [F.integral_function_mul_self_eq_indexL2NormSq G i]
  · simp [hij, F.integral_mul_function_eq_zero_of_ne G i j hij]

/-- Products of two full Haar functions are integrable. -/
theorem FullHaarSystem.integrable_function_mul_function
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (i j : F.Index) :
    Integrable (fun x => F.function G i x * F.function G j x) G.μ := by
  letI : IsFiniteMeasure G.μ := G.isFinite
  cases i with
  | alpha =>
      cases j with
      | alpha =>
          rw [FullHaarSystem.function, F.alphaFunction_def]
          let c : ℝ := 1 / (G.μ Set.univ).toReal
          have hfun :
              (fun x => normalizedAlphaFunction G x * normalizedAlphaFunction G x)
                = fun _ => c * c := by
            funext x
            simp [normalizedAlphaFunction, c]
          rw [hfun]
          exact integrable_const (c * c)
      | wavelet jw =>
          rw [FullHaarSystem.function, FullHaarSystem.function, F.alphaFunction_def]
          let c : ℝ := 1 / (G.μ Set.univ).toReal
          have hfun :
              (fun x => normalizedAlphaFunction G x *
                HaarSystem.wavelet G F.toHaarSystem jw x)
                = fun x => c * HaarSystem.wavelet G F.toHaarSystem jw x := by
            funext x
            simp [normalizedAlphaFunction, c]
          rw [hfun]
          exact (HaarSystem.integrable_wavelet G F.toHaarSystem jw).const_mul c
  | wavelet iw =>
      cases j with
      | alpha =>
          rw [FullHaarSystem.function, FullHaarSystem.function, F.alphaFunction_def]
          let c : ℝ := 1 / (G.μ Set.univ).toReal
          have hfun :
              (fun x => HaarSystem.wavelet G F.toHaarSystem iw x *
                normalizedAlphaFunction G x)
                = fun x => c * HaarSystem.wavelet G F.toHaarSystem iw x := by
            funext x
            simp [normalizedAlphaFunction, c, mul_comm]
          rw [hfun]
          exact (HaarSystem.integrable_wavelet G F.toHaarSystem iw).const_mul c
      | wavelet jw =>
          simpa [FullHaarSystem.function] using
            HaarSystem.integrable_wavelet_mul_wavelet G F.toHaarSystem iw jw

/--
Finite coefficient recovery: pairing a finite Haar linear combination with `φ_i`
recovers the coefficient of `φ_i` times its explicit square norm.
-/
theorem FullHaarSystem.integral_finset_sum_mul_function_eq
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    [DecidableEq F.Index]
    (s : Finset F.Index) (a : F.Index → ℝ) (i : F.Index) :
    ∫ x, (∑ j ∈ s, a j * F.function G j x) * F.function G i x ∂G.μ =
      if i ∈ s then a i * F.indexL2NormSq G i else 0 := by
  classical
  have hfun :
      (fun x => (∑ j ∈ s, a j * F.function G j x) * F.function G i x)
        =
      fun x => ∑ j ∈ s, a j * (F.function G j x * F.function G i x) := by
    funext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j hj
    ring
  rw [hfun]
  rw [MeasureTheory.integral_finsetSum]
  · calc
      ∑ j ∈ s, ∫ x, a j * (F.function G j x * F.function G i x) ∂G.μ
          = ∑ j ∈ s, a j * (∫ x, F.function G j x * F.function G i x ∂G.μ) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [MeasureTheory.integral_const_mul]
      _ = ∑ j ∈ s, a j * (if j = i then F.indexL2NormSq G j else 0) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [F.integral_function_mul_function_eq G j i]
      _ = if i ∈ s then a i * F.indexL2NormSq G i else 0 := by
              by_cases hi : i ∈ s
              · rw [Finset.sum_eq_single i]
                · simp [hi]
                · intro j hj hji
                  simp [hji]
                · intro hi_not
                  exact (hi_not hi).elim
              · rw [Finset.sum_eq_zero]
                · simp [hi]
                · intro j hj
                  have hji : j ≠ i := by
                    intro h
                    exact hi (h ▸ hj)
                  simp [hji]
  · intro j hj
    exact (F.integrable_function_mul_function G j i).const_mul (a j)

/-- Finite coefficient recovery in normalized form, i.e. using `coeff`. -/
theorem FullHaarSystem.coeff_finset_sum
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    [DecidableEq F.Index]
    (s : Finset F.Index) (a : F.Index → ℝ) (i : F.Index) :
    F.coeff G (fun x => ∑ j ∈ s, a j * F.function G j x) i =
      if i ∈ s then a i else 0 := by
  classical
  rw [FullHaarSystem.coeff]
  rw [F.integral_finset_sum_mul_function_eq G s a i]
  by_cases hi : i ∈ s
  · simp [hi, F.indexL2NormSq_ne_zero G i]
  · simp [hi]

/--
Coefficient identification from convergence of the integral pairings.

This is the analytic bridge behind the later `Lp` coefficient-identification
theorems.  If the finite Haar sums with coefficients `a` converge, after
pairing against every full-Haar test function, to the corresponding pairing of
`f`, then each `a i` must be the concrete formula `∫ f φ_i / ‖φ_i‖₂²`.
-/
theorem FullHaarSystem.coeff_eq_of_tendsto_integrals
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    [DecidableEq F.Index]
    (f : α → ℝ) (a : F.Index → ℝ)
    (hlim : ∀ i : F.Index,
      Tendsto
        (fun s : Finset F.Index =>
          ∫ x, (∑ j ∈ s, a j * F.function G j x) * F.function G i x ∂G.μ)
        atTop
        (𝓝 (∫ x, f x * F.function G i x ∂G.μ))) :
    ∀ i : F.Index, a i = F.coeff G f i := by
  classical
  intro i
  have h_event_mem : ∀ᶠ s : Finset F.Index in atTop, i ∈ s := by
    exact eventually_atTop.2 ⟨{i}, by
      intro s hs
      exact hs (by simp)⟩
  have h_event_integral :
      (fun s : Finset F.Index =>
          ∫ x, (∑ j ∈ s, a j * F.function G j x) * F.function G i x ∂G.μ)
        =ᶠ[atTop]
      (fun _ : Finset F.Index => a i * F.indexL2NormSq G i) := by
    filter_upwards [h_event_mem] with s his
    simpa [his] using F.integral_finset_sum_mul_function_eq G s a i
  have hlim_coeff :
      Tendsto
        (fun s : Finset F.Index =>
          ∫ x, (∑ j ∈ s, a j * F.function G j x) * F.function G i x ∂G.μ)
        atTop
        (𝓝 (a i * F.indexL2NormSq G i)) := by
    exact (tendsto_const_nhds.congr' h_event_integral.symm)
  have hpair :
      a i * F.indexL2NormSq G i =
        ∫ x, f x * F.function G i x ∂G.μ :=
    tendsto_nhds_unique hlim_coeff (hlim i)
  have hden : F.indexL2NormSq G i ≠ 0 := F.indexL2NormSq_ne_zero G i
  calc
    a i = (a i * F.indexL2NormSq G i) / F.indexL2NormSq G i := by
      field_simp [hden]
    _ = (∫ x, f x * F.function G i x ∂G.μ) / F.indexL2NormSq G i := by
      rw [hpair]
    _ = F.coeff G f i := rfl

/-- The continuous `Lp` functional obtained by pairing with the `i`th full Haar function. -/
def FullHaarSystem.lpPairingFunctional
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (i : F.Index) :
    FullHaarLpSpace G p →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing G.μ p q).flip
    ((FullHaarSystem.memLp_function G F q i).toLp (F.function G i))

/-- The `Lp` pairing functional is the concrete integral pairing on representatives. -/
theorem FullHaarSystem.lpPairingFunctional_toLp
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (g : α → ℝ) (hg : MemLp g p G.μ) (i : F.Index) :
    F.lpPairingFunctional G p q i (hg.toLp g) =
      ∫ x, g x * F.function G i x ∂G.μ := by
  let htest : MemLp (F.function G i) q G.μ :=
    FullHaarSystem.memLp_function G F q i
  rw [FullHaarSystem.lpPairingFunctional]
  change (ContinuousLinearMap.mul ℝ ℝ).lpPairing G.μ p q (hg.toLp g)
      (htest.toLp (F.function G i)) =
    ∫ x, g x * F.function G i x ∂G.μ
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hg, MemLp.coeFn_toLp htest] with x hxg hxi
  simp [hxg, hxi]

/--
The concrete Haar coefficient is a bounded linear functional on `L¹`.

This is the `L¹`-`L∞` pairing with the Haar function `φ_i`, divided by
`‖φ_i‖₂²`.
-/
def FullHaarSystem.coeffFunctionalL1
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (i : F.Index) :
    FullHaarLpSpace G 1 →L[ℝ] ℝ :=
  (F.indexL2NormSq G i)⁻¹ • F.lpPairingFunctional G 1 (⊤ : ENNReal) i

/-- On representatives, the bounded `L¹` coefficient functional is `F.coeff`. -/
theorem FullHaarSystem.coeffFunctionalL1_toLp
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (f : α → ℝ) (hf : MemLp f 1 G.μ) (i : F.Index) :
    F.coeffFunctionalL1 G i (hf.toLp f) = F.coeff G f i := by
  rw [FullHaarSystem.coeffFunctionalL1]
  simp only [ContinuousLinearMap.smul_apply]
  rw [F.lpPairingFunctional_toLp G 1 (⊤ : ENNReal) f hf i]
  rw [FullHaarSystem.coeff]
  rw [div_eq_mul_inv]
  ring

/--
If a full-Haar `Lp` expansion with coefficients `a` has sum `f`, then those
coefficients are exactly the concrete formulas `∫ f φ_i / ‖φ_i‖₂²`.

Here `HasSum` is the unordered sum over the full Haar index type.  The proof
applies the continuous `Lp` pairing functionals to the expansion and then uses
the finite orthogonality computation above.
-/
theorem FullHaarSystem.coeff_eq_of_hasSum_Lp
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    [DecidableEq F.Index]
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (f : α → ℝ) (hf : MemLp f p G.μ)
    (a : F.Index → ℝ)
    (hsum :
      HasSum
        (fun i : F.Index =>
          a i • (FullHaarSystem.memLp_function G F p i).toLp (F.function G i))
        (hf.toLp f)) :
    ∀ i : F.Index, a i = F.coeff G f i := by
  classical
  let hhaar : ∀ i : F.Index, MemLp (F.function G i) p G.μ :=
    fun i => FullHaarSystem.memLp_function G F p i
  refine F.coeff_eq_of_tendsto_integrals G f a ?_
  intro i
  let L : FullHaarLpSpace G p →L[ℝ] ℝ := F.lpPairingFunctional G p q i
  have hsumL :
      HasSum
        (fun j : F.Index => L (a j • (hhaar j).toLp (F.function G j)))
        (L (hf.toLp f)) :=
    hsum.mapL L
  have htarget : L (hf.toLp f) = ∫ x, f x * F.function G i x ∂G.μ := by
    exact F.lpPairingFunctional_toLp G p q f hf i
  have hpartial :
      (fun s : Finset F.Index =>
          ∑ j ∈ s, L (a j • (hhaar j).toLp (F.function G j)))
        =
      (fun s : Finset F.Index =>
          ∫ x, (∑ j ∈ s, a j * F.function G j x) * F.function G i x ∂G.μ) := by
    funext s
    calc
      ∑ j ∈ s, L (a j • (hhaar j).toLp (F.function G j))
          = L (∑ j ∈ s, a j • (hhaar j).toLp (F.function G j)) := by
              rw [map_sum]
      _ = L (((MeasureTheory.memLp_finsetSum s
              (fun j _ => (hhaar j).const_smul (a j)))).toLp
              (fun x => ∑ j ∈ s, a j * F.function G j x)) := by
              rw [toLp_finsetSum_const_smul p s (fun j => F.function G j) hhaar a]
      _ = ∫ x, (∑ j ∈ s, a j * F.function G j x) * F.function G i x ∂G.μ := by
              exact F.lpPairingFunctional_toLp G p q
                (fun x => ∑ j ∈ s, a j * F.function G j x)
                (MeasureTheory.memLp_finsetSum s
                  (fun j _ => (hhaar j).const_smul (a j))) i
  rw [← htarget]
  rw [← hpartial]
  exact hsumL

/--
Coefficient identification for a strongly convergent subseries of the full Haar
family.

Here `e : ℕ → F.Index` selects Haar indices without repetition.  If the partial
sums of the selected Haar vectors with coefficients `a n` converge strongly in
`L^p` to `f`, then each `a n` is the concrete Haar coefficient of `f` at the
selected index `e n`.  No surjectivity of `e` is required.
-/
theorem FullHaarSystem.coeff_eq_of_tendsto_Lp_injective
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    [DecidableEq F.Index]
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (f : α → ℝ) (hf : MemLp f p G.μ)
    (e : ℕ → F.Index) (he : Function.Injective e)
    (a : ℕ → ℝ)
    (hlim :
      Tendsto
        (fun N : ℕ =>
          ∑ n ∈ Finset.range N,
            a n • (FullHaarSystem.memLp_function G F p (e n)).toLp (F.function G (e n)))
        atTop
        (𝓝 (hf.toLp f))) :
    ∀ n : ℕ, a n = F.coeff G f (e n) := by
  classical
  intro n
  let hhaar : ∀ i : F.Index, MemLp (F.function G i) p G.μ :=
    fun i => FullHaarSystem.memLp_function G F p i
  let L : FullHaarLpSpace G p →L[ℝ] ℝ := F.lpPairingFunctional G p q (e n)
  have hlimL :
      Tendsto
        (fun N : ℕ =>
          L (∑ m ∈ Finset.range N, a m • (hhaar (e m)).toLp (F.function G (e m))))
        atTop
        (𝓝 (L (hf.toLp f))) := by
    exact (L.continuous.tendsto (hf.toLp f)).comp hlim
  have hlimL_sum :
      Tendsto
        (fun N : ℕ =>
          ∑ m ∈ Finset.range N, L (a m • (hhaar (e m)).toLp (F.function G (e m))))
        atTop
        (𝓝 (L (hf.toLp f))) := by
    simpa [hhaar, map_sum] using hlimL
  have hterm :
      (fun m : ℕ => L (a m • (hhaar (e m)).toLp (F.function G (e m))))
        =
      (fun m : ℕ =>
        if m = n then a n * F.indexL2NormSq G (e n) else 0) := by
    funext m
    by_cases hmn : m = n
    · subst m
      rw [map_smul]
      rw [F.lpPairingFunctional_toLp G p q (F.function G (e n)) (hhaar (e n)) (e n)]
      rw [F.integral_function_mul_function_eq G (e n) (e n)]
      simp
    · rw [map_smul]
      rw [F.lpPairingFunctional_toLp G p q (F.function G (e m)) (hhaar (e m)) (e n)]
      have hemn : e m ≠ e n := fun h => hmn (he h)
      rw [F.integral_function_mul_function_eq G (e m) (e n)]
      simp [hmn, hemn]
  have hpartial_event :
      (fun N : ℕ =>
          ∑ m ∈ Finset.range N,
            if m = n then a n * F.indexL2NormSq G (e n) else 0)
        =ᶠ[atTop]
      (fun _ : ℕ => a n * F.indexL2NormSq G (e n)) := by
    exact eventually_atTop.2 ⟨n + 1, by
      intro N hN
      have hnmem : n ∈ Finset.range N := by
        rw [Finset.mem_range]
        exact Nat.lt_of_succ_le hN
      show
        (∑ m ∈ Finset.range N,
          if m = n then a n * F.indexL2NormSq G (e n) else 0)
          = a n * F.indexL2NormSq G (e n)
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hm
        simp [hm]
      · intro hnnot
        exact False.elim (hnnot hnmem)⟩
  have hlim_single :
      Tendsto
        (fun N : ℕ =>
          ∑ m ∈ Finset.range N,
            if m = n then a n * F.indexL2NormSq G (e n) else 0)
        atTop
        (𝓝 (a n * F.indexL2NormSq G (e n))) := by
    exact tendsto_const_nhds.congr' hpartial_event.symm
  have hlimL_single :
      Tendsto
        (fun N : ℕ =>
          ∑ m ∈ Finset.range N,
            if m = n then a n * F.indexL2NormSq G (e n) else 0)
        atTop
        (𝓝 (L (hf.toLp f))) := by
    change
      Tendsto
        (fun N : ℕ =>
          ∑ m ∈ Finset.range N,
            (fun m : ℕ => if m = n then a n * F.indexL2NormSq G (e n) else 0) m)
        atTop
        (𝓝 (L (hf.toLp f)))
    rw [← hterm]
    exact hlimL_sum
  have hpair :
      a n * F.indexL2NormSq G (e n) =
        L (hf.toLp f) := by
    exact tendsto_nhds_unique hlim_single hlimL_single
  have htarget :
      L (hf.toLp f) = ∫ x, f x * F.function G (e n) x ∂G.μ := by
    exact F.lpPairingFunctional_toLp G p q f hf (e n)
  have hden : F.indexL2NormSq G (e n) ≠ 0 :=
    F.indexL2NormSq_ne_zero G (e n)
  calc
    a n = (a n * F.indexL2NormSq G (e n)) / F.indexL2NormSq G (e n) := by
      field_simp [hden]
    _ = (∫ x, f x * F.function G (e n) x ∂G.μ) / F.indexL2NormSq G (e n) := by
      rw [hpair, htarget]
    _ = F.coeff G f (e n) := rfl

/--
Consequently, any unordered full-Haar `Lp` representation of `f` can be
rewritten using the concrete coefficient formula.

This is the representation-level version of `coeff_eq_of_hasSum_Lp`: once the
coefficients in a `HasSum` expansion are identified, the same `HasSum` may be
written with `F.coeff G f i`.
-/
theorem FullHaarSystem.hasSum_coeff_of_hasSum_Lp
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    [DecidableEq F.Index]
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (f : α → ℝ) (hf : MemLp f p G.μ)
    (a : F.Index → ℝ)
    (hsum :
      HasSum
        (fun i : F.Index =>
          a i • (FullHaarSystem.memLp_function G F p i).toLp (F.function G i))
        (hf.toLp f)) :
    HasSum
      (fun i : F.Index =>
        F.coeff G f i • (FullHaarSystem.memLp_function G F p i).toLp (F.function G i))
      (hf.toLp f) := by
  let hhaar : ∀ i : F.Index, MemLp (F.function G i) p G.μ :=
    fun i => FullHaarSystem.memLp_function G F p i
  have hsum' :
      HasSum
        (fun i : F.Index => a i • (hhaar i).toLp (F.function G i))
        (hf.toLp f) := hsum
  have hcoeff := F.coeff_eq_of_hasSum_Lp G p q f hf a hsum'
  have hterms :
      (fun i : F.Index => a i • (hhaar i).toLp (F.function G i))
        =
      (fun i : F.Index =>
        F.coeff G f i • (hhaar i).toLp (F.function G i)) := by
    funext i
    rw [hcoeff i]
  simpa [hhaar, hterms] using hsum'

/--
Every `L^p` function has the full-Haar expansion with the concrete Haar
coefficients.

For `1 < p < ∞`, the full Haar family is already known to be an unconditional
Schauder basis of `L^p`, indexed by `F.Index`.  This theorem combines that
abstract basis expansion with the coefficient-identification theorem above, so
the Schauder coordinates are replaced by the explicit formulas `F.coeff G f i`.
-/
theorem FullHaarSystem.hasSum_coeff_of_memLp
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    [DecidableEq F.Index]
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp_one : 1 < p) (hp_top : p < ⊤)
    (f : α → ℝ) (hf : MemLp f p G.μ) :
    HasSum
      (fun i : F.Index =>
        F.coeff G f i • (FullHaarSystem.memLp_function G F p i).toLp (F.function G i))
      (hf.toLp f) := by
  classical
  let hhaar : ∀ i : F.Index, MemLp (F.function G i) p G.μ :=
    fun i => FullHaarSystem.memLp_function G F p i
  rcases exists_fullHaarSystem_unconditionalSchauderBasisAbstractIndex_Real
      G F p hp_one hp_top with
    ⟨b, hbasis⟩
  let a : F.Index → ℝ := fun i => b.coeff i (hf.toLp f)
  have hsum_basis :
      HasSum
        (fun i : F.Index => b.coeff i (hf.toLp f) • b.basis i)
        (hf.toLp f) :=
    b.hasSum_repr (hf.toLp f)
  have hsum_haar :
      HasSum
        (fun i : F.Index => a i • (hhaar i).toLp (F.function G i))
        (hf.toLp f) := by
    simpa [a, hhaar, fullHaarLpFamily, hbasis] using hsum_basis
  exact F.hasSum_coeff_of_hasSum_Lp G p q f hf a hsum_haar

end



end UnbalancedHaarWavelet
