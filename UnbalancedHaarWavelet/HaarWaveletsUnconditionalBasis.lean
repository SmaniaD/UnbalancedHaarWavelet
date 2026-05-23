import UnbalancedHaarWavelet.Basic
import LaminarFamiliesMaximalBinaryTrees
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Denumerable
import UnbalancedHaarWavelet.GridDefinition
import UnbalancedHaarWavelet.HaarWavelets_def_Martingale
import UnbalancedHaarWavelet.HaarWaveletsDenseSpan
import UnconditionalSchauderBasis

/-!
This file proves the unconditional-basis result for the full Haar family in `L^p`,
in the range `1 < p < ∞`, over a finite-measure grid setting.

The main mathematical statement is the following.

Let `G` be a finite-measure grid and let `F : FullHaarSystem (G := G)` be the
full Haar system, i.e. the constant normalized `alpha` function together with
all Haar wavelets coming from the binary refinements of the grid cells.  Then,
for every `1 < p < ∞`, the full Haar family is an unconditional Schauder basis
of `L^p(G.μ)`.

There are two versions of the final statement.

* `...AbstractIndex...` is indexed by the natural type `F.Index`.  This is the
  robust statement: it works whether the Haar family is finite or infinite.
* the `ℕ`-indexed statements require `[Countable F.Index] [Infinite F.Index]`,
  because an equivalence `ℕ ≃ F.Index` exists only for countably infinite
  index types.

The proof has four conceptual stages.

1. **Finite Burkholder estimate.**  We prove finite-sign estimates for finite
   sums of full Haar functions.  The wavelet-only part is supplied by the
   martingale-transform file; this file splits off the `alpha` term and then
   applies Burkholder.
2. **Pass to `Lp`.**  The finite function estimate is transported to finite
   sums of `Lp` vectors using the `toLp_finsetSum_const_smul` lemmas from the
   dense-span file.
3. **Complexification.**  The complex-valued estimate is obtained by splitting
   complex coefficients into real and imaginary parts.  The projections
   `f ↦ f.re` and `f ↦ f.im` are contractive on `Lp`, so the complex constant is
   `2 * (Burkholder.pStar p.toReal - 1)`.
4. **Abstract unconditional-basis criterion.**  The external
   `UnconditionalSchauderBasis` package says that dense span, nonzero basis
   vectors, and a finite-sign bound imply an unconditional Schauder basis.  The
   Haar-specific density and nonzero facts are proved in
   `HaarWaveletsDenseSpan` and in this file.
-/
set_option linter.style.header false

namespace UnbalancedHaarWavelet

open UnconditionalCriterion

/-! ## Elementary complex `Lp` estimates -/

/--
Coercing a real-valued `Lp` function to a complex-valued `Lp` function preserves
its norm.

Pointwise, `‖(f x : ℂ)‖ = ‖f x‖`, so the `eLpNorm` is unchanged.  The lemma is
used in the complex finite-sign estimate after decomposing a complex-valued
finite sum into its real and imaginary parts.
-/
lemma norm_toLp_ofReal_complex_eq
    {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {p : ENNReal} [Fact (1 ≤ p)]
    {f : α → ℝ} (hf : MeasureTheory.MemLp f p μ) :
    ‖(hf.ofReal (K := ℂ)).toLp (fun x => (f x : ℂ))‖ = ‖hf.toLp f‖ := by
  rw [MeasureTheory.Lp.norm_toLp, MeasureTheory.Lp.norm_toLp]
  congr 1
  exact MeasureTheory.eLpNorm_congr_norm_ae <| Filter.Eventually.of_forall fun x => by
    simp

/--
The real-part projection is contractive on complex `Lp`.

The pointwise estimate is `|(z.re)| ≤ ‖z‖`; applying monotonicity of the
`eLpNorm` and then passing to `toReal` gives the norm inequality in `Lp`.
-/
lemma norm_toLp_re_le_complex
    {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {p : ENNReal} [Fact (1 ≤ p)]
    {f : α → ℂ} (hf : MeasureTheory.MemLp f p μ) :
    ‖hf.re.toLp (fun x => (f x).re)‖ ≤ ‖hf.toLp f‖ := by
  rw [MeasureTheory.Lp.norm_toLp, MeasureTheory.Lp.norm_toLp]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (MeasureTheory.eLpNorm_mono fun x => by
      simpa [Complex.normSq_eq_norm_sq] using Complex.abs_re_le_norm (f x))

/--
The imaginary-part projection is contractive on complex `Lp`.

This is the imaginary analogue of `norm_toLp_re_le_complex`, using
`Complex.abs_im_le_norm`.
-/
lemma norm_toLp_im_le_complex
    {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {p : ENNReal} [Fact (1 ≤ p)]
    {f : α → ℂ} (hf : MeasureTheory.MemLp f p μ) :
    ‖hf.im.toLp (fun x => (f x).im)‖ ≤ ‖hf.toLp f‖ := by
  rw [MeasureTheory.Lp.norm_toLp, MeasureTheory.Lp.norm_toLp]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (MeasureTheory.eLpNorm_mono fun x => by
      simpa [Complex.normSq_eq_norm_sq] using Complex.abs_im_le_norm (f x))

/-! ## Finite Burkholder estimates for full Haar sums -/

/--
Core finite-sum Burkholder estimate for the full Haar family.

The theorem is purely a statement about concrete functions:

```text
‖ ∑ i∈t c_i a_i F_i ‖_p
  ≤ (p* - 1) ‖ ∑ i∈t a_i F_i ‖_p,
```

provided `|c_i| ≤ 1` for all indices in the finite set `t`.

The proof separates the special full-Haar index `.alpha` from the wavelet
indices:

* the `.alpha` term is a normalized constant, so it becomes the scalar `a0`;
* the wavelet indices are transported to a finite set `sw : Finset H.Index`;
* the resulting expression is exactly the affine wavelet estimate
  `HaarSystem.eLpNorm_finite_wavelet_sum_le_Burkholder_2`.

This is the first bridge from the martingale-transform file to the full Haar
system, because the martingale theorem is formulated for Haar wavelets while the
unconditional basis theorem uses the full system including the constant.
-/
theorem FullHaarSystem.eLpNorm_finite_sum_le_Burkholder
    {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (p : ENNReal) (hp_one : 1 < p) (hfin : p ≠ ⊤)
    (t : Finset F.Index) (a c : F.Index → ℝ)
    (hc : ∀ i, i ∈ t → |c i| ≤ 1) :
    MeasureTheory.eLpNorm (fun x => ∑ i ∈ t, c i * a i * F.function G i x) p G.μ ≤
      ENNReal.ofReal (Burkholder.pStar p.toReal - 1) *
        MeasureTheory.eLpNorm (fun x => ∑ i ∈ t, a i * F.function G i x) p G.μ := by
  classical
  let H : HaarSystem (G := G) := F.toHaarSystem
  let alphaIndex : F.Index := .alpha
  let alphaValue : ℝ := 1 / (G.μ Set.univ).toReal
  let sw : Finset H.Index :=
    t.filterMap
      (fun i => match i with
        | .alpha => none
        | .wavelet j => some j)
      (by
        intro i1 i2 b h1 h2
        cases i1 <;> cases i2 <;> cases h1 <;> cases h2
        rfl)
  let a0 : ℝ := if h : alphaIndex ∈ t then a alphaIndex * alphaValue else 0
  let c0 : ℝ := if h : alphaIndex ∈ t then c alphaIndex else 0
  let aw : H.Index → ℝ := fun j => a (.wavelet j)
  let cw : H.Index → ℝ := fun j => c (.wavelet j)
  have hcw : ∀ j, j ∈ sw → |cw j| ≤ 1 := by
    intro j hj
    rw [Finset.mem_filterMap] at hj
    rcases hj with ⟨i, hi, hsome⟩
    cases i with
    | alpha => cases hsome
    | wavelet k =>
        cases hsome
        simpa [cw] using hc (.wavelet j) hi
  have hc0 : |c0| ≤ 1 := by
    by_cases hα : alphaIndex ∈ t
    · simpa [c0, hα, alphaIndex] using hc alphaIndex hα
    · simp [c0, hα]
  have hsum_wavelets_signed :
      ∀ x,
        ∑ i ∈ t.erase alphaIndex, c i * a i * F.function G i x =
          ∑ j ∈ sw, cw j * aw j * H.wavelet G j x := by
    intro x
    refine Finset.sum_bij'
      (i := fun i hi => match i with
        | .alpha => by
            exfalso
            exact (Finset.mem_erase.mp hi).1 rfl
        | .wavelet j => j)
      (j := fun j _hj => FullHaarSystem.Index.wavelet j)
      ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filterMap]
      refine ⟨i, (Finset.mem_of_mem_erase hi), ?_⟩
      cases i with
      | alpha =>
          exfalso
          exact (Finset.mem_erase.mp hi).1 rfl
      | wavelet j => rfl
    · intro j hj
      refine Finset.mem_erase.mpr ?_
      constructor
      · simp [alphaIndex]
      · rw [Finset.mem_filterMap] at hj
        rcases hj with ⟨i, hi, hsome⟩
        cases i with
        | alpha => cases hsome
        | wavelet k =>
            cases hsome
            simpa using hi
    · intro i hi
      cases i with
      | alpha =>
          exfalso
          exact (Finset.mem_erase.mp hi).1 rfl
      | wavelet k => rfl
    · intro j hj
      rfl
    · intro i hi
      cases i with
      | alpha =>
          exfalso
          exact (Finset.mem_erase.mp hi).1 rfl
      | wavelet j =>
          simp [cw, aw, H, FullHaarSystem.function, HaarSystem.wavelet,
          mul_assoc, mul_comm]
  have hsum_wavelets_plain :
      ∀ x,
        ∑ i ∈ t.erase alphaIndex, a i * F.function G i x =
          ∑ j ∈ sw, aw j * H.wavelet G j x := by
    intro x
    refine Finset.sum_bij'
      (i := fun i hi => match i with
        | .alpha => by
            exfalso
            exact (Finset.mem_erase.mp hi).1 rfl
        | .wavelet j => j)
      (j := fun j _hj => FullHaarSystem.Index.wavelet j)
      ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filterMap]
      refine ⟨i, (Finset.mem_of_mem_erase hi), ?_⟩
      cases i with
      | alpha =>
          exfalso
          exact (Finset.mem_erase.mp hi).1 rfl
      | wavelet j => rfl
    · intro j hj
      refine Finset.mem_erase.mpr ?_
      constructor
      · simp [alphaIndex]
      · rw [Finset.mem_filterMap] at hj
        rcases hj with ⟨i, hi, hsome⟩
        cases i with
        | alpha => cases hsome
        | wavelet k =>
            cases hsome
            simpa using hi
    · intro i hi
      cases i with
      | alpha =>
          exfalso
          exact (Finset.mem_erase.mp hi).1 rfl
      | wavelet k => rfl
    · intro j hj
      rfl
    · intro i hi
      cases i with
      | alpha =>
          exfalso
          exact (Finset.mem_erase.mp hi).1 rfl
      | wavelet j =>
          simp [aw, H, FullHaarSystem.function, HaarSystem.wavelet]
  have hsigned :
      (fun x => ∑ i ∈ t, c i * a i * F.function G i x)
        =
      (fun x => a0 * c0 + ∑ j ∈ sw, cw j * aw j * H.wavelet G j x) := by
    funext x
    by_cases hα : alphaIndex ∈ t
    · rw [← Finset.insert_erase hα, Finset.sum_insert (Finset.notMem_erase _ _)]
      have halpha : F.function G alphaIndex x = alphaValue := by
        simp [FullHaarSystem.function, F.alphaFunction_def, normalizedAlphaFunction, alphaIndex,
          alphaValue]
      rw [halpha, hsum_wavelets_signed x]
      simp [a0, c0, hα, alphaValue, mul_assoc, mul_left_comm, mul_comm]
    · have ht : t.erase alphaIndex = t := Finset.erase_eq_of_notMem hα
      simpa [a0, c0, hα, ht] using hsum_wavelets_signed x
  have hplain :
      (fun x => ∑ i ∈ t, a i * F.function G i x)
        =
      (fun x => a0 + ∑ j ∈ sw, aw j * H.wavelet G j x) := by
    funext x
    by_cases hα : alphaIndex ∈ t
    · rw [← Finset.insert_erase hα, Finset.sum_insert (Finset.notMem_erase _ _)]
      have halpha : F.function G alphaIndex x = alphaValue := by
        simp [FullHaarSystem.function, F.alphaFunction_def, normalizedAlphaFunction, alphaIndex,
          alphaValue]
      rw [halpha, hsum_wavelets_plain x]
      simp [a0, hα, alphaValue, mul_comm]
    · have ht : t.erase alphaIndex = t := Finset.erase_eq_of_notMem hα
      simpa [a0, hα, ht] using hsum_wavelets_plain x
  calc
    MeasureTheory.eLpNorm (fun x => ∑ i ∈ t, c i * a i * F.function G i x) p G.μ
        = MeasureTheory.eLpNorm (fun x => a0 * c0 + ∑ j ∈ sw, cw j * aw j * H.wavelet G j x) p G.μ := by
            rw [hsigned]
    _ ≤ ENNReal.ofReal (Burkholder.pStar p.toReal - 1) *
          MeasureTheory.eLpNorm (fun x => a0 + ∑ j ∈ sw, aw j * H.wavelet G j x) p G.μ := by
          exact HaarSystem.eLpNorm_finite_wavelet_sum_le_Burkholder_2
            G H p hp_one hfin sw aw cw a0 c0 hcw hc0
    _ = ENNReal.ofReal (Burkholder.pStar p.toReal - 1) *
          MeasureTheory.eLpNorm (fun x => ∑ i ∈ t, a i * F.function G i x) p G.μ := by
          rw [hplain]

/-! ## Finite-sign bounds in `Lp` -/

/--
Moves the finite Burkholder estimate to an arbitrary enumeration of the full
Haar family in real `Lp`.

Here `e : ℕ ≃ F.Index` is an enumeration of the full Haar indices.  The external
unconditional-basis criterion is phrased in terms of finite-sign bounds for
families of Banach-space vectors, so we turn the concrete function estimate
above into the vector inequality

```text
‖ ∑ n∈s (ε_n a_n) • x_n ‖
  ≤ (p* - 1) ‖ ∑ n∈s a_n • x_n ‖,
```

where `x_n` is the `Lp` class of `F.function G (e n)`.

The proof does two bookkeeping jobs:

* transport the finite set `s : Finset ℕ` to `t : Finset F.Index` using `e`;
* rewrite both finite sums as `toLp` of concrete finite sums of functions, so
  the `eLpNorm` estimate can be converted into an `Lp` norm estimate.
-/
theorem FullHaarSystem.hasFiniteSignBound_of_memLp
    {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (p : ENNReal) [Fact (1 ≤ p)]
    (hp_one : 1 < p) (hfin : p ≠ ⊤)
    (hC : 0 ≤ Burkholder.pStar p.toReal - 1)
    (e : ℕ ≃ F.Index)
  (hmem : ∀ i : F.Index, MeasureTheory.MemLp (F.function G i) p G.μ) :
    HasFiniteSignBound (𝕜 := ℝ)
      (fun n => (hmem (e n)).toLp (F.function G (e n)))
      (Burkholder.pStar p.toReal - 1) := by
  classical
  intro s a ε hε
  let t : Finset F.Index := s.image e
  let aF : F.Index → ℝ := fun i => a (e.symm i)
  let εF : F.Index → ℝ := fun i => ε (e.symm i)
  -- These are the concrete finite sums in function form.
  let plainFun : α → ℝ := fun x => ∑ n ∈ s, a n * F.function G (e n) x
  let signFun : α → ℝ := fun x => ∑ n ∈ s, (ε n * a n) * F.function G (e n) x
  let xEnum : ℕ → FullHaarLpSpace G p := fun n => (hmem (e n)).toLp (F.function G (e n))
  have hεF : ∀ i, i ∈ t → |εF i| ≤ 1 := by
    intro i hi
    have hi' : i ∈ s.image e := by simpa [t] using hi
    rw [Finset.mem_image] at hi'
    rcases hi' with ⟨n, hn, rfl⟩
    rcases hε n hn with h | h <;> simp [εF, h]
  have hsum_plain :
      (fun x => ∑ i ∈ t, aF i * F.function G i x) = plainFun := by
    funext x
    refine Finset.sum_bijective e.symm e.symm.bijective ?_ ?_
    · intro n
      constructor
      · intro hn
        rcases Finset.mem_image.mp (by simpa [t] using hn) with ⟨m, hm, hmn⟩
        have hm' : m = e.symm n := by simpa using congrArg e.symm hmn
        simpa [hm'] using hm
      · intro hn
        have hn' : e (e.symm n) ∈ s.image e := Finset.mem_image.mpr ⟨e.symm n, hn, by simp⟩
        simpa [t] using hn'
    · intro n hn
      simp [aF]
  have hsum_signed :
      (fun x => ∑ i ∈ t, εF i * aF i * F.function G i x) = signFun := by
    funext x
    refine Finset.sum_bijective e.symm e.symm.bijective ?_ ?_
    · intro n
      constructor
      · intro hn
        rcases Finset.mem_image.mp (by simpa [t] using hn) with ⟨m, hm, hmn⟩
        have hm' : m = e.symm n := by simpa using congrArg e.symm hmn
        simpa [hm'] using hm
      · intro hn
        have hn' : e (e.symm n) ∈ s.image e := Finset.mem_image.mpr ⟨e.symm n, hn, by simp⟩
        simpa [t] using hn'
    · intro n hn
      simp [aF, εF, mul_comm]
  -- Convert function inequalities to norm inequalities in `Lp`.
  have hplain_mem : MeasureTheory.MemLp plainFun p G.μ := by
    dsimp [plainFun]
    exact MeasureTheory.memLp_finsetSum s (fun n _ => (hmem (e n)).const_smul (a n))
  have hsign_mem : MeasureTheory.MemLp signFun p G.μ := by
    dsimp [signFun]
    exact MeasureTheory.memLp_finsetSum s (fun n _ => (hmem (e n)).const_smul (ε n * a n))
  have hnorm_plain :
      ‖∑ n ∈ s, a n • xEnum n‖ = ENNReal.toReal (MeasureTheory.eLpNorm plainFun p G.μ) := by
    rw [toLp_finsetSum_const_smul p s (fun n => F.function G (e n)) (fun n => hmem (e n)) a]
    exact MeasureTheory.Lp.norm_toLp _ hplain_mem
  have hnorm_signed :
      ‖∑ n ∈ s, (ε n * a n) • xEnum n‖ = ENNReal.toReal (MeasureTheory.eLpNorm signFun p G.μ) := by
    rw [toLp_finsetSum_const_smul p s (fun n => F.function G (e n)) (fun n => hmem (e n))
      (fun n => ε n * a n)]
    exact MeasureTheory.Lp.norm_toLp _ hsign_mem
  have heLp :
      MeasureTheory.eLpNorm signFun p G.μ ≤
        ENNReal.ofReal (Burkholder.pStar p.toReal - 1) * MeasureTheory.eLpNorm plainFun p G.μ := by
    have hcore := FullHaarSystem.eLpNorm_finite_sum_le_Burkholder G F p hp_one hfin t aF εF hεF
    rw [hsum_signed, hsum_plain] at hcore
    exact hcore
  have hreal :
      ENNReal.toReal (MeasureTheory.eLpNorm signFun p G.μ)
        ≤ (Burkholder.pStar p.toReal - 1) * ENNReal.toReal (MeasureTheory.eLpNorm plainFun p G.μ) := by
    have htop :
        ENNReal.ofReal (Burkholder.pStar p.toReal - 1) * MeasureTheory.eLpNorm plainFun p G.μ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hplain_mem.eLpNorm_ne_top
    exact by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono htop heLp
  calc
    ‖∑ n ∈ s, (ε n * a n) • xEnum n‖
        = ENNReal.toReal (MeasureTheory.eLpNorm signFun p G.μ) := hnorm_signed
    _ ≤ (Burkholder.pStar p.toReal - 1) * ENNReal.toReal (MeasureTheory.eLpNorm plainFun p G.μ) :=
      hreal
    _ = (Burkholder.pStar p.toReal - 1) * ‖∑ n ∈ s, a n • xEnum n‖ := by
      rw [hnorm_plain]

/--
Finite-sign control for the full Haar family with its natural abstract index
`F.Index`.

This is the preferred real finite-sign theorem when the family may be finite.
It avoids choosing an enumeration and works directly with finite subsets
`s : Finset F.Index`.  Mathematically, it is the same inequality as
`FullHaarSystem.hasFiniteSignBound_of_memLp`, but stated for the family
`fullHaarLpFamily G F p hmem : F.Index → Lp`.
-/
theorem FullHaarSystem.hasFiniteSignBound_abstractIndex_of_memLp
    {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (p : ENNReal) [Fact (1 ≤ p)]
    (hp_one : 1 < p) (hfin : p ≠ ⊤)
    (hC : 0 ≤ Burkholder.pStar p.toReal - 1)
    (hmem : ∀ i : F.Index, MeasureTheory.MemLp (F.function G i) p G.μ) :
    HasFiniteSignBound (𝕜 := ℝ)
      (fullHaarLpFamily G F p hmem)
      (Burkholder.pStar p.toReal - 1) := by
  classical
  intro s a ε hε
  let plainFun : α → ℝ := fun x => ∑ i ∈ s, a i * F.function G i x
  let signFun : α → ℝ := fun x => ∑ i ∈ s, (ε i * a i) * F.function G i x
  let xFam : F.Index → FullHaarLpSpace G p := fullHaarLpFamily G F p hmem
  have hε_abs : ∀ i, i ∈ s → |ε i| ≤ 1 := by
    intro i hi
    rcases hε i hi with h | h <;> simp [h]
  have hplain_mem : MeasureTheory.MemLp plainFun p G.μ := by
    dsimp [plainFun]
    exact MeasureTheory.memLp_finsetSum s (fun i _ => (hmem i).const_smul (a i))
  have hsign_mem : MeasureTheory.MemLp signFun p G.μ := by
    dsimp [signFun]
    exact MeasureTheory.memLp_finsetSum s (fun i _ => (hmem i).const_smul (ε i * a i))
  have hnorm_plain :
      ‖∑ i ∈ s, a i • xFam i‖ =
        ENNReal.toReal (MeasureTheory.eLpNorm plainFun p G.μ) := by
    rw [toLp_finsetSum_const_smul p s (fun i => F.function G i) hmem a]
    exact MeasureTheory.Lp.norm_toLp _ hplain_mem
  have hnorm_signed :
      ‖∑ i ∈ s, (ε i * a i) • xFam i‖ =
        ENNReal.toReal (MeasureTheory.eLpNorm signFun p G.μ) := by
    rw [toLp_finsetSum_const_smul p s (fun i => F.function G i) hmem
      (fun i => ε i * a i)]
    exact MeasureTheory.Lp.norm_toLp _ hsign_mem
  have heLp :
      MeasureTheory.eLpNorm signFun p G.μ ≤
        ENNReal.ofReal (Burkholder.pStar p.toReal - 1) *
          MeasureTheory.eLpNorm plainFun p G.μ := by
    simpa [plainFun, signFun] using
      FullHaarSystem.eLpNorm_finite_sum_le_Burkholder G F p hp_one hfin s a ε hε_abs
  have hreal :
      ENNReal.toReal (MeasureTheory.eLpNorm signFun p G.μ)
        ≤ (Burkholder.pStar p.toReal - 1) *
          ENNReal.toReal (MeasureTheory.eLpNorm plainFun p G.μ) := by
    have htop :
        ENNReal.ofReal (Burkholder.pStar p.toReal - 1) *
            MeasureTheory.eLpNorm plainFun p G.μ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hplain_mem.eLpNorm_ne_top
    exact by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using
        ENNReal.toReal_mono htop heLp
  calc
    ‖∑ i ∈ s, (ε i * a i) • fullHaarLpFamily G F p hmem i‖
        = ‖∑ i ∈ s, (ε i * a i) • xFam i‖ := by rfl
    _ = ENNReal.toReal (MeasureTheory.eLpNorm signFun p G.μ) := hnorm_signed
    _ ≤ (Burkholder.pStar p.toReal - 1) *
          ENNReal.toReal (MeasureTheory.eLpNorm plainFun p G.μ) := hreal
    _ = (Burkholder.pStar p.toReal - 1) *
          ‖∑ i ∈ s, a i • xFam i‖ := by rw [hnorm_plain]
    _ = (Burkholder.pStar p.toReal - 1) *
          ‖∑ i ∈ s, a i • fullHaarLpFamily G F p hmem i‖ := by rfl

/--
Complex finite-sign control for an enumerated complexified full Haar family.

The complex proof reduces to the real one.  If the sign coefficients
`ε n : ℂ` satisfy `ε n = 1` or `ε n = -1`, then their imaginary parts vanish.
Thus

```text
Re (ε_n a_n) = ε_n.re * Re(a_n),
Im (ε_n a_n) = ε_n.re * Im(a_n).
```

We apply the real finite-sign estimate separately to the real and imaginary
coefficient families.  The two contractive projections
`Lp(ℂ) → Lp(ℝ)`, `f ↦ f.re` and `f ↦ f.im`, give the final bound with constant
`2 * (p* - 1)`.
-/
theorem FullHaarSystem.hasFiniteSignBound_complex_of_memLp
    {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (p : ENNReal) [Fact (1 ≤ p)]
    (hp_one : 1 < p) (hfin : p ≠ ⊤)
    (hC : 0 ≤ Burkholder.pStar p.toReal - 1)
    (e : ℕ ≃ F.Index)
  (hmem : ∀ i : F.Index, MeasureTheory.MemLp (F.function G i) p G.μ) :
    HasFiniteSignBound (𝕜 := ℂ)
      (fun n => ((hmem (e n)).ofReal (K := ℂ)).toLp
        (fun x => (F.function G (e n) x : ℂ)))
      (2 * (Burkholder.pStar p.toReal - 1)) := by
  classical
  intro s a ε hε
  let C0 : ℝ := Burkholder.pStar p.toReal - 1
  let xR : ℕ → FullHaarLpSpace G p :=
    fun n => (hmem (e n)).toLp (F.function G (e n))
  let xC : ℕ → FullHaarLpSpaceComplex G p :=
    fun n => ((hmem (e n)).ofReal (K := ℂ)).toLp
      (fun x => (F.function G (e n) x : ℂ))
  let εR : ℕ → ℝ := fun n => (ε n).re
  have hεR : ∀ n ∈ s, εR n = 1 ∨ εR n = -1 := by
    intro n hn
    rcases hε n hn with h | h
    · left
      simp [εR, h]
    · right
      simp [εR, h]
  have hε_im_zero : ∀ n ∈ s, (ε n).im = 0 := by
    intro n hn
    rcases hε n hn with h | h <;> simp [h]
  let plainCFun : α → ℂ := fun y => ∑ n ∈ s, a n * (F.function G (e n) y : ℂ)
  let signCFun : α → ℂ := fun y => ∑ n ∈ s, (ε n * a n) * (F.function G (e n) y : ℂ)
  let plainReFun : α → ℝ := fun y => ∑ n ∈ s, (a n).re * F.function G (e n) y
  let plainImFun : α → ℝ := fun y => ∑ n ∈ s, (a n).im * F.function G (e n) y
  let signReFun : α → ℝ := fun y => ∑ n ∈ s, (εR n * (a n).re) * F.function G (e n) y
  let signImFun : α → ℝ := fun y => ∑ n ∈ s, (εR n * (a n).im) * F.function G (e n) y
  have hplainC_mem : MeasureTheory.MemLp plainCFun p G.μ := by
    dsimp [plainCFun]
    exact MeasureTheory.memLp_finsetSum s
      (fun n _ => ((hmem (e n)).ofReal (K := ℂ)).const_smul (a n))
  have hsignC_mem : MeasureTheory.MemLp signCFun p G.μ := by
    dsimp [signCFun]
    exact MeasureTheory.memLp_finsetSum s
      (fun n _ => ((hmem (e n)).ofReal (K := ℂ)).const_smul (ε n * a n))
  have hplainRe_mem : MeasureTheory.MemLp plainReFun p G.μ := by
    dsimp [plainReFun]
    exact MeasureTheory.memLp_finsetSum s
      (fun n _ => (hmem (e n)).const_smul ((a n).re))
  have hplainIm_mem : MeasureTheory.MemLp plainImFun p G.μ := by
    dsimp [plainImFun]
    exact MeasureTheory.memLp_finsetSum s
      (fun n _ => (hmem (e n)).const_smul ((a n).im))
  have hsignRe_mem : MeasureTheory.MemLp signReFun p G.μ := by
    dsimp [signReFun]
    exact MeasureTheory.memLp_finsetSum s
      (fun n _ => (hmem (e n)).const_smul (εR n * (a n).re))
  have hsignIm_mem : MeasureTheory.MemLp signImFun p G.μ := by
    dsimp [signImFun]
    exact MeasureTheory.memLp_finsetSum s
      (fun n _ => (hmem (e n)).const_smul (εR n * (a n).im))
  have hsign_real :
      HasFiniteSignBound (𝕜 := ℝ) xR C0 := by
    simpa [xR, C0] using
      FullHaarSystem.hasFiniteSignBound_of_memLp G F p hp_one hfin hC e hmem
  have hre_bound :
      ‖∑ n ∈ s, (εR n * (a n).re) • xR n‖
        ≤ C0 * ‖∑ n ∈ s, (a n).re • xR n‖ :=
    hsign_real s (fun n => (a n).re) εR hεR
  have him_bound :
      ‖∑ n ∈ s, (εR n * (a n).im) • xR n‖
        ≤ C0 * ‖∑ n ∈ s, (a n).im • xR n‖ :=
    hsign_real s (fun n => (a n).im) εR hεR
  have hsignC_sum :
      ∑ n ∈ s, (ε n * a n) • xC n = hsignC_mem.toLp signCFun := by
    rw [toLp_finsetSum_const_smul_complex p s
      (fun n => fun y => (F.function G (e n) y : ℂ))
      (fun n => (hmem (e n)).ofReal (K := ℂ)) (fun n => ε n * a n)]
  have hplainC_sum :
      ∑ n ∈ s, a n • xC n = hplainC_mem.toLp plainCFun := by
    rw [toLp_finsetSum_const_smul_complex p s
      (fun n => fun y => (F.function G (e n) y : ℂ))
      (fun n => (hmem (e n)).ofReal (K := ℂ)) a]
  have hsignRe_sum :
      ∑ n ∈ s, (εR n * (a n).re) • xR n = hsignRe_mem.toLp signReFun := by
    rw [toLp_finsetSum_const_smul p s (fun n => F.function G (e n))
      (fun n => hmem (e n)) (fun n => εR n * (a n).re)]
  have hsignIm_sum :
      ∑ n ∈ s, (εR n * (a n).im) • xR n = hsignIm_mem.toLp signImFun := by
    rw [toLp_finsetSum_const_smul p s (fun n => F.function G (e n))
      (fun n => hmem (e n)) (fun n => εR n * (a n).im)]
  have hplainRe_sum :
      ∑ n ∈ s, (a n).re • xR n = hplainRe_mem.toLp plainReFun := by
    rw [toLp_finsetSum_const_smul p s (fun n => F.function G (e n))
      (fun n => hmem (e n)) (fun n => (a n).re)]
  have hplainIm_sum :
      ∑ n ∈ s, (a n).im • xR n = hplainIm_mem.toLp plainImFun := by
    rw [toLp_finsetSum_const_smul p s (fun n => F.function G (e n))
      (fun n => hmem (e n)) (fun n => (a n).im)]
  have hsign_re_fun : (fun y => (signCFun y).re) = signReFun := by
    funext y
    change Complex.reAddGroupHom (∑ n ∈ s, (ε n * a n) * (F.function G (e n) y : ℂ)) =
      ∑ n ∈ s, (εR n * (a n).re) * F.function G (e n) y
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hεim : (ε n).im = 0 := hε_im_zero n hn
    simp [εR, hεim, Complex.mul_re, mul_assoc, mul_comm]
  have hsign_im_fun : (fun y => (signCFun y).im) = signImFun := by
    funext y
    change Complex.imAddGroupHom (∑ n ∈ s, (ε n * a n) * (F.function G (e n) y : ℂ)) =
      ∑ n ∈ s, (εR n * (a n).im) * F.function G (e n) y
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hεim : (ε n).im = 0 := hε_im_zero n hn
    simp [εR, hεim, Complex.mul_re, Complex.mul_im, mul_assoc, mul_comm]
  have hplain_re_fun : (fun y => (plainCFun y).re) = plainReFun := by
    funext y
    change Complex.reAddGroupHom (∑ n ∈ s, a n * (F.function G (e n) y : ℂ)) =
      ∑ n ∈ s, (a n).re * F.function G (e n) y
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    simp [Complex.mul_re]
  have hplain_im_fun : (fun y => (plainCFun y).im) = plainImFun := by
    funext y
    change Complex.imAddGroupHom (∑ n ∈ s, a n * (F.function G (e n) y : ℂ)) =
      ∑ n ∈ s, (a n).im * F.function G (e n) y
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    simp [Complex.mul_im]
  have hsign_re_norm :
      ‖hsignC_mem.re.toLp (fun y => (signCFun y).re)‖ =
        ‖∑ n ∈ s, (εR n * (a n).re) • xR n‖ := by
    rw [hsignRe_sum]
    apply congrArg norm
    exact MeasureTheory.MemLp.toLp_congr hsignC_mem.re hsignRe_mem
      (Filter.Eventually.of_forall (fun y => congrFun hsign_re_fun y))
  have hsign_im_norm :
      ‖hsignC_mem.im.toLp (fun y => (signCFun y).im)‖ =
        ‖∑ n ∈ s, (εR n * (a n).im) • xR n‖ := by
    rw [hsignIm_sum]
    apply congrArg norm
    exact MeasureTheory.MemLp.toLp_congr hsignC_mem.im hsignIm_mem
      (Filter.Eventually.of_forall (fun y => congrFun hsign_im_fun y))
  have hplain_re_norm :
      ‖∑ n ∈ s, (a n).re • xR n‖ ≤ ‖∑ n ∈ s, a n • xC n‖ := by
    rw [hplainRe_sum, hplainC_sum]
    calc
      ‖hplainRe_mem.toLp plainReFun‖
          = ‖hplainC_mem.re.toLp (fun y => (plainCFun y).re)‖ := by
              apply congrArg norm
              exact (MeasureTheory.MemLp.toLp_congr hplainC_mem.re hplainRe_mem
                (Filter.Eventually.of_forall (fun y => congrFun hplain_re_fun y))).symm
      _ ≤ ‖hplainC_mem.toLp plainCFun‖ := norm_toLp_re_le_complex hplainC_mem
  have hplain_im_norm :
      ‖∑ n ∈ s, (a n).im • xR n‖ ≤ ‖∑ n ∈ s, a n • xC n‖ := by
    rw [hplainIm_sum, hplainC_sum]
    calc
      ‖hplainIm_mem.toLp plainImFun‖
          = ‖hplainC_mem.im.toLp (fun y => (plainCFun y).im)‖ := by
              apply congrArg norm
              exact (MeasureTheory.MemLp.toLp_congr hplainC_mem.im hplainIm_mem
                (Filter.Eventually.of_forall (fun y => congrFun hplain_im_fun y))).symm
      _ ≤ ‖hplainC_mem.toLp plainCFun‖ := norm_toLp_im_le_complex hplainC_mem
  have hdecomp :
      hsignC_mem.toLp signCFun =
        ((hsignC_mem.re).ofReal (K := ℂ)).toLp (fun y => ((signCFun y).re : ℂ))
          + (Complex.I : ℂ) •
            ((hsignC_mem.im).ofReal (K := ℂ)).toLp (fun y => ((signCFun y).im : ℂ)) := by
    let hreC := (hsignC_mem.re).ofReal (K := ℂ)
    let himC := (hsignC_mem.im).ofReal (K := ℂ)
    calc
      hsignC_mem.toLp signCFun
          = (hreC.add (himC.const_smul (Complex.I : ℂ))).toLp
              (fun y => ((signCFun y).re : ℂ) + (Complex.I : ℂ) * ((signCFun y).im : ℂ)) := by
              apply MeasureTheory.MemLp.toLp_congr
              exact Filter.Eventually.of_forall (fun y => by
                rw [Complex.ext_iff]
                simp)
      _ = hreC.toLp (fun y => ((signCFun y).re : ℂ))
            + (himC.const_smul (Complex.I : ℂ)).toLp
                ((Complex.I : ℂ) • fun y => ((signCFun y).im : ℂ)) := by
              exact MeasureTheory.MemLp.toLp_add _ _
      _ = hreC.toLp (fun y => ((signCFun y).re : ℂ))
            + (Complex.I : ℂ) • himC.toLp (fun y => ((signCFun y).im : ℂ)) := by
              rw [MeasureTheory.MemLp.toLp_const_smul]
  have hsign_le_components :
      ‖∑ n ∈ s, (ε n * a n) • xC n‖
        ≤ ‖∑ n ∈ s, (εR n * (a n).re) • xR n‖
          + ‖∑ n ∈ s, (εR n * (a n).im) • xR n‖ := by
    rw [hsignC_sum, hdecomp]
    calc
      ‖((hsignC_mem.re).ofReal (K := ℂ)).toLp (fun y => ((signCFun y).re : ℂ))
          + (Complex.I : ℂ) •
            ((hsignC_mem.im).ofReal (K := ℂ)).toLp (fun y => ((signCFun y).im : ℂ))‖
          ≤ ‖((hsignC_mem.re).ofReal (K := ℂ)).toLp (fun y => ((signCFun y).re : ℂ))‖
              + ‖(Complex.I : ℂ) •
                ((hsignC_mem.im).ofReal (K := ℂ)).toLp (fun y => ((signCFun y).im : ℂ))‖ :=
            norm_add_le _ _
      _ = ‖hsignC_mem.re.toLp (fun y => (signCFun y).re)‖
              + ‖hsignC_mem.im.toLp (fun y => (signCFun y).im)‖ := by
            rw [norm_smul, Complex.norm_I, one_mul]
            exact congrArg₂ (fun x y => x + y)
              (norm_toLp_ofReal_complex_eq (hf := hsignC_mem.re))
              (norm_toLp_ofReal_complex_eq (hf := hsignC_mem.im))
      _ = ‖∑ n ∈ s, (εR n * (a n).re) • xR n‖
              + ‖∑ n ∈ s, (εR n * (a n).im) • xR n‖ := by
            rw [hsign_re_norm, hsign_im_norm]
  calc
    ‖∑ n ∈ s, (ε n * a n) • xC n‖
        ≤ ‖∑ n ∈ s, (εR n * (a n).re) • xR n‖
          + ‖∑ n ∈ s, (εR n * (a n).im) • xR n‖ := hsign_le_components
    _ ≤ C0 * ‖∑ n ∈ s, (a n).re • xR n‖
          + C0 * ‖∑ n ∈ s, (a n).im • xR n‖ :=
        add_le_add hre_bound him_bound
    _ ≤ C0 * ‖∑ n ∈ s, a n • xC n‖
          + C0 * ‖∑ n ∈ s, a n • xC n‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_left hplain_re_norm hC)
          (mul_le_mul_of_nonneg_left hplain_im_norm hC)
    _ = 2 * C0 * ‖∑ n ∈ s, a n • xC n‖ := by ring

/--
Complex finite-sign control for the complexified full Haar family with its
natural abstract index `F.Index`.

This is the complex analogue of
`FullHaarSystem.hasFiniteSignBound_abstractIndex_of_memLp`.  It is the version
used by the abstract-index complex basis theorem, hence it does not assume that
the Haar index type is countably infinite.
-/
theorem FullHaarSystem.hasFiniteSignBound_complex_abstractIndex_of_memLp
    {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (p : ENNReal) [Fact (1 ≤ p)]
    (hp_one : 1 < p) (hfin : p ≠ ⊤)
    (hC : 0 ≤ Burkholder.pStar p.toReal - 1)
    (hmem : ∀ i : F.Index, MeasureTheory.MemLp (F.function G i) p G.μ) :
    HasFiniteSignBound (𝕜 := ℂ)
      (fullHaarLpFamilyComplex G F p hmem)
      (2 * (Burkholder.pStar p.toReal - 1)) := by
  classical
  intro s a ε hε
  let C0 : ℝ := Burkholder.pStar p.toReal - 1
  let xR : F.Index → FullHaarLpSpace G p :=
    fun i => (hmem i).toLp (F.function G i)
  let xC : F.Index → FullHaarLpSpaceComplex G p :=
    fullHaarLpFamilyComplex G F p hmem
  let εR : F.Index → ℝ := fun i => (ε i).re
  have hεR : ∀ i ∈ s, εR i = 1 ∨ εR i = -1 := by
    intro i hi
    rcases hε i hi with h | h
    · left
      simp [εR, h]
    · right
      simp [εR, h]
  have hε_im_zero : ∀ i ∈ s, (ε i).im = 0 := by
    intro i hi
    rcases hε i hi with h | h <;> simp [h]
  let plainCFun : α → ℂ := fun y => ∑ i ∈ s, a i * (F.function G i y : ℂ)
  let signCFun : α → ℂ := fun y => ∑ i ∈ s, (ε i * a i) * (F.function G i y : ℂ)
  let plainReFun : α → ℝ := fun y => ∑ i ∈ s, (a i).re * F.function G i y
  let plainImFun : α → ℝ := fun y => ∑ i ∈ s, (a i).im * F.function G i y
  let signReFun : α → ℝ := fun y => ∑ i ∈ s, (εR i * (a i).re) * F.function G i y
  let signImFun : α → ℝ := fun y => ∑ i ∈ s, (εR i * (a i).im) * F.function G i y
  have hplainC_mem : MeasureTheory.MemLp plainCFun p G.μ := by
    dsimp [plainCFun]
    exact MeasureTheory.memLp_finsetSum s
      (fun i _ => ((hmem i).ofReal (K := ℂ)).const_smul (a i))
  have hsignC_mem : MeasureTheory.MemLp signCFun p G.μ := by
    dsimp [signCFun]
    exact MeasureTheory.memLp_finsetSum s
      (fun i _ => ((hmem i).ofReal (K := ℂ)).const_smul (ε i * a i))
  have hplainRe_mem : MeasureTheory.MemLp plainReFun p G.μ := by
    dsimp [plainReFun]
    exact MeasureTheory.memLp_finsetSum s
      (fun i _ => (hmem i).const_smul ((a i).re))
  have hplainIm_mem : MeasureTheory.MemLp plainImFun p G.μ := by
    dsimp [plainImFun]
    exact MeasureTheory.memLp_finsetSum s
      (fun i _ => (hmem i).const_smul ((a i).im))
  have hsignRe_mem : MeasureTheory.MemLp signReFun p G.μ := by
    dsimp [signReFun]
    exact MeasureTheory.memLp_finsetSum s
      (fun i _ => (hmem i).const_smul (εR i * (a i).re))
  have hsignIm_mem : MeasureTheory.MemLp signImFun p G.μ := by
    dsimp [signImFun]
    exact MeasureTheory.memLp_finsetSum s
      (fun i _ => (hmem i).const_smul (εR i * (a i).im))
  have hsign_real :
      HasFiniteSignBound (𝕜 := ℝ) xR C0 := by
    simpa [xR, C0, fullHaarLpFamily] using
      FullHaarSystem.hasFiniteSignBound_abstractIndex_of_memLp G F p hp_one hfin hC hmem
  have hre_bound :
      ‖∑ i ∈ s, (εR i * (a i).re) • xR i‖
        ≤ C0 * ‖∑ i ∈ s, (a i).re • xR i‖ :=
    hsign_real s (fun i => (a i).re) εR hεR
  have him_bound :
      ‖∑ i ∈ s, (εR i * (a i).im) • xR i‖
        ≤ C0 * ‖∑ i ∈ s, (a i).im • xR i‖ :=
    hsign_real s (fun i => (a i).im) εR hεR
  have hsignC_sum :
      ∑ i ∈ s, (ε i * a i) • xC i = hsignC_mem.toLp signCFun := by
    rw [toLp_finsetSum_const_smul_complex p s
      (fun i => fun y => (F.function G i y : ℂ))
      (fun i => (hmem i).ofReal (K := ℂ)) (fun i => ε i * a i)]
  have hplainC_sum :
      ∑ i ∈ s, a i • xC i = hplainC_mem.toLp plainCFun := by
    rw [toLp_finsetSum_const_smul_complex p s
      (fun i => fun y => (F.function G i y : ℂ))
      (fun i => (hmem i).ofReal (K := ℂ)) a]
  have hsignRe_sum :
      ∑ i ∈ s, (εR i * (a i).re) • xR i = hsignRe_mem.toLp signReFun := by
    rw [toLp_finsetSum_const_smul p s (fun i => F.function G i)
      (fun i => hmem i) (fun i => εR i * (a i).re)]
  have hsignIm_sum :
      ∑ i ∈ s, (εR i * (a i).im) • xR i = hsignIm_mem.toLp signImFun := by
    rw [toLp_finsetSum_const_smul p s (fun i => F.function G i)
      (fun i => hmem i) (fun i => εR i * (a i).im)]
  have hplainRe_sum :
      ∑ i ∈ s, (a i).re • xR i = hplainRe_mem.toLp plainReFun := by
    rw [toLp_finsetSum_const_smul p s (fun i => F.function G i)
      (fun i => hmem i) (fun i => (a i).re)]
  have hplainIm_sum :
      ∑ i ∈ s, (a i).im • xR i = hplainIm_mem.toLp plainImFun := by
    rw [toLp_finsetSum_const_smul p s (fun i => F.function G i)
      (fun i => hmem i) (fun i => (a i).im)]
  have hsign_re_fun : (fun y => (signCFun y).re) = signReFun := by
    funext y
    change Complex.reAddGroupHom (∑ i ∈ s, (ε i * a i) * (F.function G i y : ℂ)) =
      ∑ i ∈ s, (εR i * (a i).re) * F.function G i y
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hεim : (ε i).im = 0 := hε_im_zero i hi
    simp [εR, hεim, Complex.mul_re, mul_assoc, mul_comm]
  have hsign_im_fun : (fun y => (signCFun y).im) = signImFun := by
    funext y
    change Complex.imAddGroupHom (∑ i ∈ s, (ε i * a i) * (F.function G i y : ℂ)) =
      ∑ i ∈ s, (εR i * (a i).im) * F.function G i y
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hεim : (ε i).im = 0 := hε_im_zero i hi
    simp [εR, hεim, Complex.mul_re, Complex.mul_im, mul_assoc, mul_comm]
  have hplain_re_fun : (fun y => (plainCFun y).re) = plainReFun := by
    funext y
    change Complex.reAddGroupHom (∑ i ∈ s, a i * (F.function G i y : ℂ)) =
      ∑ i ∈ s, (a i).re * F.function G i y
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [Complex.mul_re]
  have hplain_im_fun : (fun y => (plainCFun y).im) = plainImFun := by
    funext y
    change Complex.imAddGroupHom (∑ i ∈ s, a i * (F.function G i y : ℂ)) =
      ∑ i ∈ s, (a i).im * F.function G i y
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [Complex.mul_im]
  have hsign_re_norm :
      ‖hsignC_mem.re.toLp (fun y => (signCFun y).re)‖ =
        ‖∑ i ∈ s, (εR i * (a i).re) • xR i‖ := by
    rw [hsignRe_sum]
    apply congrArg norm
    exact MeasureTheory.MemLp.toLp_congr hsignC_mem.re hsignRe_mem
      (Filter.Eventually.of_forall (fun y => congrFun hsign_re_fun y))
  have hsign_im_norm :
      ‖hsignC_mem.im.toLp (fun y => (signCFun y).im)‖ =
        ‖∑ i ∈ s, (εR i * (a i).im) • xR i‖ := by
    rw [hsignIm_sum]
    apply congrArg norm
    exact MeasureTheory.MemLp.toLp_congr hsignC_mem.im hsignIm_mem
      (Filter.Eventually.of_forall (fun y => congrFun hsign_im_fun y))
  have hplain_re_norm :
      ‖∑ i ∈ s, (a i).re • xR i‖ ≤ ‖∑ i ∈ s, a i • xC i‖ := by
    rw [hplainRe_sum, hplainC_sum]
    calc
      ‖hplainRe_mem.toLp plainReFun‖
          = ‖hplainC_mem.re.toLp (fun y => (plainCFun y).re)‖ := by
              apply congrArg norm
              exact (MeasureTheory.MemLp.toLp_congr hplainC_mem.re hplainRe_mem
                (Filter.Eventually.of_forall (fun y => congrFun hplain_re_fun y))).symm
      _ ≤ ‖hplainC_mem.toLp plainCFun‖ := norm_toLp_re_le_complex hplainC_mem
  have hplain_im_norm :
      ‖∑ i ∈ s, (a i).im • xR i‖ ≤ ‖∑ i ∈ s, a i • xC i‖ := by
    rw [hplainIm_sum, hplainC_sum]
    calc
      ‖hplainIm_mem.toLp plainImFun‖
          = ‖hplainC_mem.im.toLp (fun y => (plainCFun y).im)‖ := by
              apply congrArg norm
              exact (MeasureTheory.MemLp.toLp_congr hplainC_mem.im hplainIm_mem
                (Filter.Eventually.of_forall (fun y => congrFun hplain_im_fun y))).symm
      _ ≤ ‖hplainC_mem.toLp plainCFun‖ := norm_toLp_im_le_complex hplainC_mem
  have hdecomp :
      hsignC_mem.toLp signCFun =
        ((hsignC_mem.re).ofReal (K := ℂ)).toLp (fun y => ((signCFun y).re : ℂ))
          + (Complex.I : ℂ) •
            ((hsignC_mem.im).ofReal (K := ℂ)).toLp (fun y => ((signCFun y).im : ℂ)) := by
    let hreC := (hsignC_mem.re).ofReal (K := ℂ)
    let himC := (hsignC_mem.im).ofReal (K := ℂ)
    calc
      hsignC_mem.toLp signCFun
          = (hreC.add (himC.const_smul (Complex.I : ℂ))).toLp
              (fun y => ((signCFun y).re : ℂ) + (Complex.I : ℂ) * ((signCFun y).im : ℂ)) := by
              apply MeasureTheory.MemLp.toLp_congr
              exact Filter.Eventually.of_forall (fun y => by
                rw [Complex.ext_iff]
                simp)
      _ = hreC.toLp (fun y => ((signCFun y).re : ℂ))
            + (himC.const_smul (Complex.I : ℂ)).toLp
                ((Complex.I : ℂ) • fun y => ((signCFun y).im : ℂ)) := by
              exact MeasureTheory.MemLp.toLp_add _ _
      _ = hreC.toLp (fun y => ((signCFun y).re : ℂ))
            + (Complex.I : ℂ) • himC.toLp (fun y => ((signCFun y).im : ℂ)) := by
              rw [MeasureTheory.MemLp.toLp_const_smul]
  have hsign_le_components :
      ‖∑ i ∈ s, (ε i * a i) • xC i‖
        ≤ ‖∑ i ∈ s, (εR i * (a i).re) • xR i‖
          + ‖∑ i ∈ s, (εR i * (a i).im) • xR i‖ := by
    rw [hsignC_sum, hdecomp]
    calc
      ‖((hsignC_mem.re).ofReal (K := ℂ)).toLp (fun y => ((signCFun y).re : ℂ))
          + (Complex.I : ℂ) •
            ((hsignC_mem.im).ofReal (K := ℂ)).toLp (fun y => ((signCFun y).im : ℂ))‖
          ≤ ‖((hsignC_mem.re).ofReal (K := ℂ)).toLp (fun y => ((signCFun y).re : ℂ))‖
              + ‖(Complex.I : ℂ) •
                ((hsignC_mem.im).ofReal (K := ℂ)).toLp (fun y => ((signCFun y).im : ℂ))‖ :=
            norm_add_le _ _
      _ = ‖hsignC_mem.re.toLp (fun y => (signCFun y).re)‖
              + ‖hsignC_mem.im.toLp (fun y => (signCFun y).im)‖ := by
            rw [norm_smul, Complex.norm_I, one_mul]
            exact congrArg₂ (fun x y => x + y)
              (norm_toLp_ofReal_complex_eq (hf := hsignC_mem.re))
              (norm_toLp_ofReal_complex_eq (hf := hsignC_mem.im))
      _ = ‖∑ i ∈ s, (εR i * (a i).re) • xR i‖
              + ‖∑ i ∈ s, (εR i * (a i).im) • xR i‖ := by
            rw [hsign_re_norm, hsign_im_norm]
  calc
    ‖∑ i ∈ s, (ε i * a i) • fullHaarLpFamilyComplex G F p hmem i‖
        = ‖∑ i ∈ s, (ε i * a i) • xC i‖ := by rfl
    _ ≤ ‖∑ i ∈ s, (εR i * (a i).re) • xR i‖
          + ‖∑ i ∈ s, (εR i * (a i).im) • xR i‖ := hsign_le_components
    _ ≤ C0 * ‖∑ i ∈ s, (a i).re • xR i‖
          + C0 * ‖∑ i ∈ s, (a i).im • xR i‖ :=
        add_le_add hre_bound him_bound
    _ ≤ C0 * ‖∑ i ∈ s, a i • xC i‖
          + C0 * ‖∑ i ∈ s, a i • xC i‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_left hplain_re_norm hC)
          (mul_le_mul_of_nonneg_left hplain_im_norm hC)
    _ = 2 * C0 * ‖∑ i ∈ s, a i • fullHaarLpFamilyComplex G F p hmem i‖ := by
      simp [xC]
      ring

/-! ## `Lp` membership and nontriviality of Haar vectors -/

/--
Every full Haar function belongs to `L^p`.

There are two cases.

* For `.alpha`, `F.function G .alpha` is the normalized constant function on
  `Set.univ`.  Since `G.μ` is finite, any constant function belongs to `L^p`.
* For `.wavelet j`, the wavelet is a finite linear combination of two indicator
  functions:

  ```text
  1 / μ(A) * 1_A - 1 / μ(B) * 1_B,
  ```

  where `A` and `B` are branch supports.  The branch supports are measurable
  finite-measure sets, so both indicator pieces are in `L^p`, and the
  difference is again in `L^p`.

This lemma supplies the canonical `hmem` argument used throughout the file to
view Haar functions as vectors in `MeasureTheory.Lp`.
-/
theorem FullHaarSystem.memLp_function
    {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (p : ENNReal) [Fact (1 ≤ p)]
    (i : F.Index) :
    MeasureTheory.MemLp (F.function G i) p G.μ := by
  letI : MeasureTheory.IsFiniteMeasure G.μ := G.isFinite
  cases i with
  | alpha =>
      rw [FullHaarSystem.function, F.alphaFunction_def]
      change MeasureTheory.MemLp
        (Set.indicator (Set.univ : Set α) (fun _ => 1 / (G.μ Set.univ).toReal)) p G.μ
      exact MeasureTheory.memLp_indicator_const p MeasurableSet.univ
        (1 / (G.μ Set.univ).toReal)
        (Or.inr (MeasureTheory.measure_lt_top G.μ Set.univ).ne)
  | wavelet j =>
      let T := F.binaryRefinement.tree j.level j.cell j.hcell j.hsplit
      have hp_childs : j.branch.1.1 ⊆ T.Childs ∧ j.branch.1.2 ⊆ T.Childs :=
        T.TreeStructureChilds j.branch.1 j.branch.2
      have hp1_part : ∀ s, s ∈ j.branch.1.1 → s ∈ G.grid.partitions (j.level + 1) := by
        intro s hs
        exact (F.binaryRefinement.childs_are_children j.level j.cell j.hcell j.hsplit s).1
          (hp_childs.1 hs) |>.1
      have hp2_part : ∀ s, s ∈ j.branch.1.2 → s ∈ G.grid.partitions (j.level + 1) := by
        intro s hs
        exact (F.binaryRefinement.childs_are_children j.level j.cell j.hcell j.hsplit s).1
          (hp_childs.2 hs) |>.1
      have hA_meas : MeasurableSet (branchSupport j.branch.1.1) :=
        measurableSet_branchSupport_of_partition G j.level j.branch.1.1 hp1_part
      have hB_meas : MeasurableSet (branchSupport j.branch.1.2) :=
        measurableSet_branchSupport_of_partition G j.level j.branch.1.2 hp2_part
      have hA_mem :
          MeasureTheory.MemLp
            (Set.indicator (branchSupport j.branch.1.1)
              (fun _ => 1 / (G.μ (branchSupport j.branch.1.1)).toReal)) p G.μ := by
        simpa using MeasureTheory.memLp_indicator_const p hA_meas
          (1 / (G.μ (branchSupport j.branch.1.1)).toReal)
          (Or.inr (MeasureTheory.measure_lt_top (μ := G.μ) (branchSupport j.branch.1.1)).ne)
      have hB_mem :
          MeasureTheory.MemLp
            (Set.indicator (branchSupport j.branch.1.2)
              (fun _ => 1 / (G.μ (branchSupport j.branch.1.2)).toReal)) p G.μ := by
        simpa using MeasureTheory.memLp_indicator_const p hB_meas
          (1 / (G.μ (branchSupport j.branch.1.2)).toReal)
          (Or.inr (MeasureTheory.measure_lt_top (μ := G.μ) (branchSupport j.branch.1.2)).ne)
      rw [FullHaarSystem.function, HaarSystem.wavelet, F.haarWavelets_def]
      change MeasureTheory.MemLp
        ((Set.indicator (branchSupport j.branch.1.1)
            (fun _ => 1 / (G.μ (branchSupport j.branch.1.1)).toReal))
          - (Set.indicator (branchSupport j.branch.1.2)
            (fun _ => 1 / (G.μ (branchSupport j.branch.1.2)).toReal))) p G.μ
      exact hA_mem.sub hB_mem

/--
The `Lp` class of a full Haar function is never zero.

If the `Lp` class were zero, then the representative would be zero almost
everywhere.  Multiplying by itself would give

```text
∫ F_i * F_i dμ = 0.
```

For the `.alpha` vector this contradicts positivity of `μ univ` and the
normalization constant.  For a wavelet, it contradicts
`HaarSystem.integral_wavelet_mul_self_ne_zero`, the already-proved positive
energy of Haar wavelets.

This is one of the two structural hypotheses needed by the abstract
unconditional-basis criterion.
-/
theorem FullHaarSystem.toLp_function_ne_zero
    {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (p : ENNReal) [Fact (1 ≤ p)]
    (hmem : ∀ i : F.Index, MeasureTheory.MemLp (F.function G i) p G.μ)
    (i : F.Index) :
    (hmem i).toLp (F.function G i) ≠ 0 := by
  intro hzero
  have h_ae_zero : F.function G i =ᵐ[G.μ] 0 := by
    refine (MeasureTheory.MemLp.coeFn_toLp (hmem i)).symm.trans ?_
    simpa [hzero] using (MeasureTheory.Lp.coeFn_zero (E := ℝ) (p := p) (μ := G.μ))
  have hsq_ae_zero :
      (fun x => F.function G i x * F.function G i x) =ᵐ[G.μ] 0 := by
    filter_upwards [h_ae_zero] with x hx
    simp [hx]
  have hintegral_zero :
      ∫ x, F.function G i x * F.function G i x ∂G.μ = 0 := by
    simpa using MeasureTheory.integral_congr_ae hsq_ae_zero
  cases i with
  | alpha =>
      letI : MeasureTheory.IsFiniteMeasure G.μ := G.isFinite
      let c : ℝ := 1 / (G.μ Set.univ).toReal
      have hμuniv_pos : 0 < G.μ Set.univ := by
        simpa [G.grid.first_partition_eq_univ] using
          G.positive_measure 0 Set.univ (by simp [G.grid.first_partition_eq_univ])
      have hc_ne : c ≠ 0 := by
        apply one_div_ne_zero
        exact ENNReal.toReal_ne_zero.mpr
          ⟨ne_of_gt hμuniv_pos, (MeasureTheory.measure_lt_top G.μ Set.univ).ne⟩
      have hμreal_ne : G.μ.real Set.univ ≠ 0 := by
        exact (ENNReal.toReal_pos hμuniv_pos.ne' (MeasureTheory.measure_lt_top G.μ Set.univ).ne).ne'
      have hself_ne :
          ∫ x, F.function G FullHaarSystem.Index.alpha x *
              F.function G FullHaarSystem.Index.alpha x ∂G.μ ≠ 0 := by
        rw [FullHaarSystem.function, F.alphaFunction_def]
        have hconst :
            (fun x => normalizedAlphaFunction G x * normalizedAlphaFunction G x)
              = fun _ => c * c := by
          funext x
          simp [normalizedAlphaFunction, c]
        rw [hconst, MeasureTheory.integral_const]
        simp [smul_eq_mul, hμreal_ne, hc_ne]
      exact hself_ne hintegral_zero
  | wavelet j =>
      have hself_ne :
          ∫ x, F.function G (.wavelet j) x * F.function G (.wavelet j) x ∂G.μ ≠ 0 := by
        simpa [FullHaarSystem.function] using
          HaarSystem.integral_wavelet_mul_self_ne_zero G F.toHaarSystem j
      exact hself_ne hintegral_zero

/--
The complex `Lp` class of a full Haar function, obtained by coercing the
real-valued function to `ℂ`, is never zero.

The proof reduces the complex statement to the real one: if the complex-valued
class is zero, then the complex representative is zero almost everywhere, hence
its real part, the original real-valued Haar function, is also zero almost
everywhere.  That contradicts `FullHaarSystem.toLp_function_ne_zero`.
-/
theorem FullHaarSystem.toLp_function_complex_ne_zero
    {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (p : ENNReal) [Fact (1 ≤ p)]
    (hmem : ∀ i : F.Index, MeasureTheory.MemLp (F.function G i) p G.μ)
    (i : F.Index) :
    ((hmem i).ofReal (K := ℂ)).toLp (fun x => (F.function G i x : ℂ)) ≠ 0 := by
  intro hzero
  have h_ae_zero_complex :
      (fun x => (F.function G i x : ℂ)) =ᵐ[G.μ] 0 := by
    refine (MeasureTheory.MemLp.coeFn_toLp ((hmem i).ofReal (K := ℂ))).symm.trans ?_
    simpa [hzero] using (MeasureTheory.Lp.coeFn_zero (E := ℂ) (p := p) (μ := G.μ))
  have h_ae_zero_real : F.function G i =ᵐ[G.μ] 0 := by
    filter_upwards [h_ae_zero_complex] with x hx
    exact Complex.ofReal_eq_zero.mp hx
  have hzero_real : (hmem i).toLp (F.function G i) = 0 := by
    have hzero_mem : MeasureTheory.MemLp (0 : α → ℝ) p G.μ := MeasureTheory.MemLp.zero
    have htoLp_eq : (hmem i).toLp (F.function G i) = hzero_mem.toLp 0 := by
      exact MeasureTheory.MemLp.toLp_congr (hmem i) hzero_mem h_ae_zero_real
    simpa using htoLp_eq
  exact FullHaarSystem.toLp_function_ne_zero G F p hmem i hzero_real

/-! ## Index bookkeeping and optional enumeration -/

/--
Splits full Haar indices into either the special `alpha` index or a wavelet
index.

This equivalence is purely structural:

```text
F.Index ≃ Option F.toHaarSystem.Index
```

The value `none` represents the constant `alpha` function, while `some j`
represents the Haar wavelet indexed by `j`.  It is useful when reasoning about
the size of the full index type: the full family is finite/countable/infinite
exactly as dictated by the wavelet index type, with one extra point.
-/
noncomputable def FullHaarSystem.Index.equivOption
    {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G)) :
    F.Index ≃ Option F.toHaarSystem.Index where
  toFun i :=
    match i with
    | .alpha => none
    | .wavelet j => some j
  invFun i :=
    match i with
    | none => .alpha
    | some j => .wavelet j
  left_inv i := by
    cases i <;> rfl
  right_inv i := by
    cases i <;> rfl

/--
Builds an enumeration of full Haar indices from explicit countability and
infinitude assumptions.

This is deliberately conditional: for grids with only finitely many nontrivial
Haar wavelets, the abstract-index basis theorem below is the right final
statement, and no equivalence `ℕ ≃ F.Index` should be asserted.

Thus this theorem is not a theorem that the Haar family is always infinite.  It
only packages the standard type-theoretic fact that a countably infinite type is
equivalent to `ℕ`.
-/
theorem FullHaarSystem.index_nonempty_equiv_nat_of_countable_infinite
    {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    [Countable F.Index] [Infinite F.Index] :
    Nonempty (ℕ ≃ F.Index) := by
  classical
  simpa using (nonempty_equiv_of_countable (α := ℕ) (β := F.Index))

/--
Concrete chosen enumeration of full Haar indices, available only when the full
index type is countably infinite.

The choice is intentionally noncanonical.  All final `ℕ`-indexed statements are
therefore formulated existentially in terms of an enumeration `e : ℕ ≃ F.Index`.
The abstract-index theorems avoid this choice entirely.
-/
noncomputable def FullHaarSystem.indexEquivNat_of_countable_infinite
    {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    [Countable F.Index] [Infinite F.Index] :
    ℕ ≃ F.Index :=
  Classical.choice (FullHaarSystem.index_nonempty_equiv_nat_of_countable_infinite G F)

/-! ## Applying the unconditional Schauder basis criterion -/

/--
Generic real final step for an enumerated family of `Lp` vectors.

This theorem does not use any special property of Haar functions except for the
ambient types in its statement.  It is a local wrapper around
`UnconditionalCriterion.exists_unconditionalSchauderBasis_of_finiteSignBound`.
Given:

* dense closed span of the family `x`,
* nonzero vectors `x n`,
* and a finite-sign bound,

the external criterion constructs an unconditional Schauder basis whose basis
sequence is exactly `x`.

The parameter `e` is kept here so this statement matches the later Haar setup.
-/
theorem exists_fullHaarSystem_unconditionalSchauderBasis_of_finiteSignBound
  {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (p : ENNReal)
  [Fact (1 ≤ p)]
    (e : ℕ ≃ F.Index)
    (x : ℕ → FullHaarLpSpace G p)
    (hx_dense : HasDenseSpan (𝕜 := ℝ) x)
    (hx_ne : ∀ n, x n ≠ 0)
    (C : ℝ)
    (hC : 0 ≤ C)
    (h_sign : HasFiniteSignBound (𝕜 := ℝ) x C) :
    ∃ b : UnconditionalSchauderBasis ℝ (FullHaarLpSpace G p), b.basis = x := by
  let _ := e
  exact
    UnconditionalCriterion.exists_unconditionalSchauderBasis_of_finiteSignBound
      x hx_dense hx_ne C hC h_sign

/--
Complex-valued finite-sign final step for the enumerated full Haar family.

The density and nonzero-vector hypotheses are derived from the Haar theory
itself; the remaining analytic input is the finite-sign bound.

This is more Haar-specific than the real wrapper above.  The theorem receives an
enumeration `e : ℕ ≃ F.Index` and a finite-sign bound for the complexified Haar
family, then proves the other hypotheses internally:

* nonzero vectors from `FullHaarSystem.toLp_function_complex_ne_zero`;
* dense span from `fullHaarFamilyComplex_dense`, transported along `e`.

It then applies the same abstract criterion for `ℂ`.
-/
theorem exists_fullHaarSystem_unconditionalSchauderBasis_of_finiteSignBound_Complex
  {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (p : ENNReal)
  [Fact (1 ≤ p)]
    (hfin : p ≠ ⊤)
    (e : ℕ ≃ F.Index)
    (C : ℝ)
    (hC : 0 ≤ C)
    (h_sign : HasFiniteSignBound (𝕜 := ℂ)
      (fun n =>
        ((FullHaarSystem.memLp_function G F p (e n)).ofReal (K := ℂ)).toLp
          (fun x => (F.function G (e n) x : ℂ)))
      C) :
    ∃ b : UnconditionalSchauderBasis ℂ (FullHaarLpSpaceComplex G p),
      b.basis = (fun n =>
        ((FullHaarSystem.memLp_function G F p (e n)).ofReal (K := ℂ)).toLp
          (fun x => (F.function G (e n) x : ℂ))) := by
  classical
  let hmem : ∀ i : F.Index, MeasureTheory.MemLp (F.function G i) p G.μ :=
    FullHaarSystem.memLp_function G F p
  let x : ℕ → FullHaarLpSpaceComplex G p :=
    fun n => ((hmem (e n)).ofReal (K := ℂ)).toLp
      (fun y => (F.function G (e n) y : ℂ))
  have hx_ne : ∀ n, x n ≠ 0 := by
    intro n
    simpa [x] using FullHaarSystem.toLp_function_complex_ne_zero G F p hmem (e n)
  have hrange : Set.range x = Set.range (fullHaarLpFamilyComplex G F p hmem) := by
    ext y
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨e n, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, by simp [x, fullHaarLpFamilyComplex]⟩
  have hx_dense : HasDenseSpan (𝕜 := ℂ) x := by
    rw [HasDenseSpan]
    simpa [x, hrange] using
      (dense_iff_closure_eq.mp (fullHaarFamilyComplex_dense G F p hfin hmem))
  have h_sign_x : HasFiniteSignBound (𝕜 := ℂ) x C := by
    simpa [x, hmem] using h_sign
  rcases
    UnconditionalCriterion.exists_unconditionalSchauderBasis_of_finiteSignBound
      x hx_dense hx_ne C hC h_sign_x with ⟨b, hb⟩
  exact ⟨b, by simpa [x, hmem] using hb⟩

/--
The full real Haar family, with its natural abstract index `F.Index`, is an
unconditional Schauder basis of `L^p`, for `1 < p < ∞`.

This is the preferred real-valued final theorem.  It does not require an
enumeration of the Haar family and therefore applies equally well when the grid
produces finitely many Haar wavelets.

The proof checks the three hypotheses of the abstract criterion:

1. `fullHaarFamily_dense` gives dense span in real `L^p`;
2. `FullHaarSystem.toLp_function_ne_zero` gives nonzero basis vectors;
3. `FullHaarSystem.hasFiniteSignBound_abstractIndex_of_memLp` gives the
   Burkholder finite-sign estimate with constant `p* - 1`.
-/
theorem exists_fullHaarSystem_unconditionalSchauderBasisAbstractIndex_Real
  {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (p : ENNReal)
  [Fact (1 ≤ p)]
    (hp_one : 1 < p)
    (hp_top : p < ⊤) :
    ∃ b : UnconditionalSchauderBasisAbstractIndex ℝ F.Index (FullHaarLpSpace G p),
      b.basis =
        fullHaarLpFamily G F p (fun i => FullHaarSystem.memLp_function G F p i) := by
  let hmem : ∀ i : F.Index, MeasureTheory.MemLp (F.function G i) p G.μ :=
    FullHaarSystem.memLp_function G F p
  have hfin : p ≠ ⊤ := ne_of_lt hp_top
  have hp_one_real : 1 < p.toReal := by
    exact (ENNReal.toReal_lt_toReal (by simp) hfin).2 hp_one
  have hC : 0 ≤ Burkholder.pStar p.toReal - 1 := by
    have hpstar_ge_one : 1 ≤ Burkholder.pStar p.toReal := by
      calc
        1 ≤ p.toReal := le_of_lt hp_one_real
        _ ≤ Burkholder.pStar p.toReal := by
          simp [Burkholder.pStar, Majorants.pStar]
    linarith
  let x : F.Index → FullHaarLpSpace G p := fullHaarLpFamily G F p hmem
  have hx_ne : ∀ i, x i ≠ 0 := by
    intro i
    simpa [x] using FullHaarSystem.toLp_function_ne_zero G F p hmem i
  have hx_dense : HasDenseSpan (𝕜 := ℝ) x := by
    rw [HasDenseSpan]
    simpa [x] using
      (dense_iff_closure_eq.mp (fullHaarFamily_dense G F p hfin hmem))
  have h_sign : HasFiniteSignBound (𝕜 := ℝ) x (Burkholder.pStar p.toReal - 1) := by
    simpa [x] using
      FullHaarSystem.hasFiniteSignBound_abstractIndex_of_memLp G F p hp_one hfin hC hmem
  rcases
    (UnconditionalCriterion.exists_unconditionalSchauderBasisAbstractIndex_of_finiteSignBound
      x hx_dense hx_ne (Burkholder.pStar p.toReal - 1) hC h_sign) with ⟨b, hb⟩
  exact ⟨b, by simpa [x, hmem] using hb⟩

/--
The full complexified Haar family, with its natural abstract index `F.Index`,
is an unconditional Schauder basis of complex-valued `L^p`, for `1 < p < ∞`.

This is the complex analogue of
`exists_fullHaarSystem_unconditionalSchauderBasisAbstractIndex_Real`.  Again it
uses the natural index type `F.Index`, so no infinitude assumption is needed.

The finite-sign constant is twice the real one:

```text
2 * (Burkholder.pStar p.toReal - 1).
```

This factor comes from decomposing complex coefficients into real and imaginary
parts and using the triangle inequality after the contractive real/imaginary
projections.
-/
theorem exists_fullHaarSystem_unconditionalSchauderBasisAbstractIndex_Complex
  {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (p : ENNReal)
  [Fact (1 ≤ p)]
    (hp_one : 1 < p)
    (hp_top : p < ⊤) :
    ∃ b : UnconditionalSchauderBasisAbstractIndex ℂ F.Index (FullHaarLpSpaceComplex G p),
      b.basis =
        fullHaarLpFamilyComplex G F p (fun i => FullHaarSystem.memLp_function G F p i) := by
  let hmem : ∀ i : F.Index, MeasureTheory.MemLp (F.function G i) p G.μ :=
    FullHaarSystem.memLp_function G F p
  have hfin : p ≠ ⊤ := ne_of_lt hp_top
  have hp_one_real : 1 < p.toReal := by
    exact (ENNReal.toReal_lt_toReal (by simp) hfin).2 hp_one
  have hC0 : 0 ≤ Burkholder.pStar p.toReal - 1 := by
    have hpstar_ge_one : 1 ≤ Burkholder.pStar p.toReal := by
      calc
        1 ≤ p.toReal := le_of_lt hp_one_real
        _ ≤ Burkholder.pStar p.toReal := by
          simp [Burkholder.pStar, Majorants.pStar]
    linarith
  let C : ℝ := 2 * (Burkholder.pStar p.toReal - 1)
  have hC : 0 ≤ C := by
    dsimp [C]
    nlinarith
  let x : F.Index → FullHaarLpSpaceComplex G p := fullHaarLpFamilyComplex G F p hmem
  have hx_ne : ∀ i, x i ≠ 0 := by
    intro i
    simpa [x] using FullHaarSystem.toLp_function_complex_ne_zero G F p hmem i
  have hx_dense : HasDenseSpan (𝕜 := ℂ) x := by
    rw [HasDenseSpan]
    simpa [x] using
      (dense_iff_closure_eq.mp (fullHaarFamilyComplex_dense G F p hfin hmem))
  have h_sign : HasFiniteSignBound (𝕜 := ℂ) x C := by
    simpa [x, C] using
      FullHaarSystem.hasFiniteSignBound_complex_abstractIndex_of_memLp G F p hp_one hfin hC0 hmem
  rcases
    (UnconditionalCriterion.exists_unconditionalSchauderBasisAbstractIndex_of_finiteSignBound
      x hx_dense hx_ne C hC h_sign) with ⟨b, hb⟩
  exact ⟨b, by simpa [x, hmem] using hb⟩

/--
Final real `ℕ`-indexed result.

Assuming the full Haar index type is countably infinite, we choose an
enumeration `e : ℕ ≃ F.Index` and obtain an unconditional Schauder basis whose
`n`th vector is the `Lp` class of `F.function G (e n)`.

This theorem is convenient for APIs that expect a sequence.  The mathematical
content is the same as the abstract-index real theorem above, plus the extra
choice of an enumeration.
-/
theorem exists_fullHaarSystem_unconditionalSchauderBasis_of_Real
  {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (p : ENNReal)
  [Fact (1 ≤ p)]
    [Countable F.Index] [Infinite F.Index]
    (hp_one : 1 < p)
    (hp_top : p < ⊤) :
    ∃ (e : ℕ ≃ F.Index) (b : UnconditionalSchauderBasis ℝ (FullHaarLpSpace G p)),
      b.basis = (fun n =>
        (FullHaarSystem.memLp_function G F p (e n)).toLp (F.function G (e n))) := by
  let e : ℕ ≃ F.Index := FullHaarSystem.indexEquivNat_of_countable_infinite G F
  let hmem : ∀ i : F.Index, MeasureTheory.MemLp (F.function G i) p G.μ :=
    FullHaarSystem.memLp_function G F p
  have hfin : p ≠ ⊤ := ne_of_lt hp_top
  have hp_one_real : 1 < p.toReal := by
    exact (ENNReal.toReal_lt_toReal (by simp) hfin).2 hp_one
  have hC : 0 ≤ Burkholder.pStar p.toReal - 1 := by
    have hpstar_ge_one : 1 ≤ Burkholder.pStar p.toReal := by
      calc
        1 ≤ p.toReal := le_of_lt hp_one_real
        _ ≤ Burkholder.pStar p.toReal := by
          simp [Burkholder.pStar, Majorants.pStar]
    linarith
  let x : ℕ → FullHaarLpSpace G p := fun n => (hmem (e n)).toLp (F.function G (e n))
  have hx_ne : ∀ n, x n ≠ 0 := by
    intro n
    simpa [x] using FullHaarSystem.toLp_function_ne_zero G F p hmem (e n)
  -- Finite-sign control comes from the Burkholder estimate proved earlier.
  have h_sign : HasFiniteSignBound (𝕜 := ℝ) x (Burkholder.pStar p.toReal - 1) := by
    simpa [x] using FullHaarSystem.hasFiniteSignBound_of_memLp G F p hp_one hfin hC e hmem
  have hrange : Set.range x = Set.range (fullHaarLpFamily G F p hmem) := by
    ext y
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨e n, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, by simp [x, fullHaarLpFamily]⟩
  -- Transfer density from the known dense Haar family to the enumerated family `x`.
  have hx_dense : HasDenseSpan (𝕜 := ℝ) x := by
    rw [HasDenseSpan]
    simpa [x, hrange] using
      (dense_iff_closure_eq.mp (fullHaarFamily_dense G F p hfin hmem))
  rcases
    (exists_fullHaarSystem_unconditionalSchauderBasis_of_finiteSignBound
      G F p e x hx_dense hx_ne (Burkholder.pStar p.toReal - 1) hC h_sign) with ⟨b, hb⟩
  exact ⟨e, b, hb⟩

/--
Final complex `ℕ`-indexed result.

As in the real sequence version, this theorem requires
`[Countable F.Index] [Infinite F.Index]` so that the full Haar family can be
enumerated by natural numbers.  The basis vectors are the complexified `Lp`
classes of the full Haar functions.
-/
theorem exists_fullHaarSystem_unconditionalSchauderBasis_Complex
  {α : Type*} [MeasurableSpace α]
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (p : ENNReal)
  [Fact (1 ≤ p)]
    [Countable F.Index] [Infinite F.Index]
    (hp_one : 1 < p)
    (hp_top : p < ⊤) :
    ∃ (e : ℕ ≃ F.Index) (b : UnconditionalSchauderBasis ℂ (FullHaarLpSpaceComplex G p)),
      b.basis = (fun n =>
        ((FullHaarSystem.memLp_function G F p (e n)).ofReal (K := ℂ)).toLp
          (fun x => (F.function G (e n) x : ℂ))) := by
  let e : ℕ ≃ F.Index := FullHaarSystem.indexEquivNat_of_countable_infinite G F
  let hmem : ∀ i : F.Index, MeasureTheory.MemLp (F.function G i) p G.μ :=
    FullHaarSystem.memLp_function G F p
  have hfin : p ≠ ⊤ := ne_of_lt hp_top
  have hp_one_real : 1 < p.toReal := by
    exact (ENNReal.toReal_lt_toReal (by simp) hfin).2 hp_one
  have hC0 : 0 ≤ Burkholder.pStar p.toReal - 1 := by
    have hpstar_ge_one : 1 ≤ Burkholder.pStar p.toReal := by
      calc
        1 ≤ p.toReal := le_of_lt hp_one_real
        _ ≤ Burkholder.pStar p.toReal := by
          simp [Burkholder.pStar, Majorants.pStar]
    linarith
  let C : ℝ := 2 * (Burkholder.pStar p.toReal - 1)
  have hC : 0 ≤ C := by
    dsimp [C]
    nlinarith
  have h_sign : HasFiniteSignBound (𝕜 := ℂ)
      (fun n =>
        ((FullHaarSystem.memLp_function G F p (e n)).ofReal (K := ℂ)).toLp
          (fun y => (F.function G (e n) y : ℂ)))
      C := by
    simpa [C] using
      FullHaarSystem.hasFiniteSignBound_complex_of_memLp G F p hp_one hfin hC0 e hmem
  rcases
    (exists_fullHaarSystem_unconditionalSchauderBasis_of_finiteSignBound_Complex
      G F p hfin e C hC h_sign) with ⟨b, hb⟩
  exact ⟨e, b, hb⟩

end UnbalancedHaarWavelet
