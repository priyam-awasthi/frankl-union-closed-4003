module
-- Adapted from lukeivers/frankl-union-closed-4002-lean4 @ 5a66e6cc (Apache-2.0): imports renamed to Submission.Frankl4003.*.

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Yang–Zhang Lemma 3: Supporting-Plane Convexity Theorem (`hexagon:2612.01413v1`)

Pure Mathlib 4.36.0, zero `sorry`, zero `native_decide`, standard axioms only.
Proves Yang–Zhang Lemma 3 verbatim:

For any `r : Fin 4 → ℝ` with `r i > 0`, setting
- `T = (∏ i, (1 + r i) - 1)⁻¹`,
- `ξ i = T * r i` (`i : Fin 4`), `ξ₅ = 1 - ∑ i, ξ i`,
- `C = (1 + T) / ∏ i, (1 - ξ i)`,
- `C_i = C * ξ_i^3 * (1 - ξ_i) / (T + ξ_i)` (`i : Fin 4`), `C₅ = C * ξ₅^3`,

if `Real.exp d * ρ_i^3 ≤ C_i` for all 5 classes (`i : Fin 5`), then for EVERY `t ≥ 0`
and EVERY probability vector `q : Fin 5 → ℝ` (`q i ≥ 0`, `∑ i, q i = 1`):
`d ≤ yzW t q + 3 * yzKL5 q ρ`.

Plugs directly into `RationalLogCert.checkYZPairCert_sound` with zero glue code.
-/

namespace YangZhangLemma3

open scoped BigOperators

/-! ### Section 1: Lean Elementary ε-δ Real Calculus (`IsDeriv`, Zero MVT/Log.Deriv Olean Bloat) -/

/-- Elementary ε-δ derivative of `f : ℝ → ℝ` at `x : ℝ` with value `f' : ℝ`. -/
def IsDeriv (f : ℝ → ℝ) (f' x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y : ℝ, 0 < |y - x| → |y - x| < δ → |(f y - f x) / (y - x) - f'| < ε

lemma isDeriv_const (c x : ℝ) : IsDeriv (fun _ => c) 0 x := by
  intro ε hε
  refine ⟨1, one_pos, fun y _ _ => ?_⟩
  simp [hε]

lemma isDeriv_id (x : ℝ) : IsDeriv (fun t => t) 1 x := by
  intro ε hε
  refine ⟨1, one_pos, fun y hy _ => ?_⟩
  have hne : y - x ≠ 0 := abs_pos.mp hy
  rw [div_self hne, sub_self, abs_zero]
  exact hε

lemma isDeriv_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : IsDeriv f f' x) (hg : IsDeriv g g' x) :
    IsDeriv (fun t => f t + g t) (f' + g') x := by
  intro ε hε
  obtain ⟨δ1, hδ1, hf1⟩ := hf (ε / 2) (by linarith)
  obtain ⟨δ2, hδ2, hg1⟩ := hg (ε / 2) (by linarith)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun y hy0 hyd => ?_⟩
  have h1 := hf1 y hy0 (lt_of_lt_of_le hyd (min_le_left _ _))
  have h2 := hg1 y hy0 (lt_of_lt_of_le hyd (min_le_right _ _))
  have hrew : (f y + g y - (f x + g x)) / (y - x) - (f' + g') =
      ((f y - f x) / (y - x) - f') + ((g y - g x) / (y - x) - g') := by
    have hne : y - x ≠ 0 := abs_pos.mp hy0
    field_simp; ring
  rw [hrew]
  calc
    |((f y - f x) / (y - x) - f') + ((g y - g x) / (y - x) - g')|
        ≤ |(f y - f x) / (y - x) - f'| + |(g y - g x) / (y - x) - g'| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

lemma isDeriv_const_mul {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (hf : IsDeriv f f' x) :
    IsDeriv (fun t => c * f t) (c * f') x := by
  by_cases hc : c = 0
  · subst hc
    simpa using isDeriv_const 0 x
  · intro ε hε
    have hcpos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨δ, hδ, hf1⟩ := hf (ε / |c|) (div_pos hε hcpos)
    refine ⟨δ, hδ, fun y hy0 hyd => ?_⟩
    have h1 := hf1 y hy0 hyd
    have hrew : (c * f y - c * f x) / (y - x) - c * f' = c * ((f y - f x) / (y - x) - f') := by
      have hne : y - x ≠ 0 := abs_pos.mp hy0
      field_simp
    rw [hrew, abs_mul]
    calc
      |c| * |(f y - f x) / (y - x) - f'| < |c| * (ε / |c|) := mul_lt_mul_of_pos_left h1 hcpos
      _ = ε := mul_div_cancel₀ ε hcpos.ne'

lemma isDeriv_neg {f : ℝ → ℝ} {f' x : ℝ} (hf : IsDeriv f f' x) :
    IsDeriv (fun t => -f t) (-f') x := by
  simpa using isDeriv_const_mul (-1) hf

lemma isDeriv_sub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : IsDeriv f f' x) (hg : IsDeriv g g' x) :
    IsDeriv (fun t => f t - g t) (f' - g') x := by
  simpa [sub_eq_add_neg] using isDeriv_add hf (isDeriv_neg hg)

lemma isDeriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, IsDeriv (f i) (f' i) x) :
    IsDeriv (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDeriv_const 0 x
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using isDeriv_add h1 h2

lemma isDeriv_continuousAt {f : ℝ → ℝ} {f' x : ℝ} (hf : IsDeriv f f' x) :
    ContinuousAt f x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ1, hδ1, hf1⟩ := hf 1 one_pos
  set M := |f'| + 1
  have hM : 0 < M := by positivity
  refine ⟨min δ1 (ε / M), lt_min hδ1 (div_pos hε hM), fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  by_cases hxy : y = x
  · subst hxy; simp [hε]
  · have hy0 : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have h1 := hf1 y hy0 (lt_of_lt_of_le hy (min_le_left _ _))
    have hq : |(f y - f x) / (y - x)| ≤ M := by
      have htri := abs_sub_abs_le_abs_sub ((f y - f x) / (y - x)) f'
      linarith
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy
    have hprod : |f y - f x| = |(f y - f x) / (y - x)| * |y - x| := by
      rw [← abs_mul, div_mul_cancel₀ _ hne]
    rw [hprod]
    calc
      |(f y - f x) / (y - x)| * |y - x| ≤ M * |y - x| := mul_le_mul_of_nonneg_right hq (abs_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hy (min_le_right _ _)) hM
      _ = ε := mul_div_cancel₀ ε hM.ne'

lemma isDeriv_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : IsDeriv f f' x) (hg : IsDeriv g g' x) :
    IsDeriv (fun t => f t * g t) (f' * g x + f x * g') x := by
  intro ε hε
  have hfc := Metric.continuousAt_iff.mp (isDeriv_continuousAt hf)
  obtain ⟨δf1, hδf1, hf_bdd⟩ := hfc 1 one_pos
  have hM : 0 < |f x| + |g x| + |g'| + 1 := by positivity
  obtain ⟨δf2, hδf2, hf_near⟩ := hfc (ε / (3 * (|g'| + 1))) (div_pos hε (by positivity))
  obtain ⟨δ1, hδ1, hf1⟩ := hf (ε / (3 * (|g x| + 1))) (div_pos hε (by positivity))
  obtain ⟨δ2, hδ2, hg1⟩ := hg (ε / (3 * (|f x| + 1))) (div_pos hε (by positivity))
  refine ⟨min (min δf1 δf2) (min δ1 δ2), lt_min (lt_min hδf1 hδf2) (lt_min hδ1 hδ2), fun y hy0 hyd => ?_⟩
  have hne : y - x ≠ 0 := abs_pos.mp hy0
  have hd_f1 : |y - x| < δf1 := lt_of_lt_of_le hyd (le_trans (min_le_left _ _) (min_le_left _ _))
  have hd_f2 : |y - x| < δf2 := lt_of_lt_of_le hyd (le_trans (min_le_left _ _) (min_le_right _ _))
  have hd_1 : |y - x| < δ1 := lt_of_lt_of_le hyd (le_trans (min_le_right _ _) (min_le_left _ _))
  have hd_2 : |y - x| < δ2 := lt_of_lt_of_le hyd (le_trans (min_le_right _ _) (min_le_right _ _))
  have hfy1 : |f y - f x| < 1 := by simpa [Real.dist_eq] using hf_bdd (by simpa [Real.dist_eq] using hd_f1)
  have hfy2 : |f y - f x| < ε / (3 * (|g'| + 1)) := by
    simpa [Real.dist_eq] using hf_near (by simpa [Real.dist_eq] using hd_f2)
  have h1 := hf1 y hy0 hd_1
  have h2 := hg1 y hy0 hd_2
  have hfy_le : |f y| ≤ |f x| + 1 := by
    have := abs_sub_abs_le_abs_sub (f y) (f x)
    linarith
  have hrew : (f y * g y - f x * g x) / (y - x) - (f' * g x + f x * g') =
      ((f y - f x) / (y - x) - f') * g x +
      f y * ((g y - g x) / (y - x) - g') +
      (f y - f x) * g' := by
    field_simp; ring
  rw [hrew]
  have ht1 : |((f y - f x) / (y - x) - f') * g x| < ε / 3 := by
    rw [abs_mul]
    calc
      |(f y - f x) / (y - x) - f'| * |g x|
          ≤ |(f y - f x) / (y - x) - f'| * (|g x| + 1) := by
            exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (ε / (3 * (|g x| + 1))) * (|g x| + 1) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = ε / 3 := by field_simp [show |g x| + 1 ≠ 0 by positivity]
  have ht2 : |f y * ((g y - g x) / (y - x) - g')| < ε / 3 := by
    rw [abs_mul]
    calc
      |f y| * |(g y - g x) / (y - x) - g'|
          ≤ (|f x| + 1) * |(g y - g x) / (y - x) - g'| :=
            mul_le_mul_of_nonneg_right hfy_le (abs_nonneg _)
      _ < (|f x| + 1) * (ε / (3 * (|f x| + 1))) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε / 3 := by field_simp [show |f x| + 1 ≠ 0 by positivity]
  have ht3 : |(f y - f x) * g'| < ε / 3 := by
    rw [abs_mul]
    calc
      |f y - f x| * |g'| ≤ |f y - f x| * (|g'| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (ε / (3 * (|g'| + 1))) * (|g'| + 1) := mul_lt_mul_of_pos_right hfy2 (by positivity)
      _ = ε / 3 := by field_simp [show |g'| + 1 ≠ 0 by positivity]
  have htri := abs_add_le
    (((f y - f x) / (y - x) - f') * g x + f y * ((g y - g x) / (y - x) - g'))
    ((f y - f x) * g')
  have htri2 := abs_add_le
    (((f y - f x) / (y - x) - f') * g x)
    (f y * ((g y - g x) / (y - x) - g'))
  linarith

lemma isDeriv_comp {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : IsDeriv f f' (g x)) (hg : IsDeriv g g' x) :
    IsDeriv (fun t => f (g t)) (f' * g') x := by
  intro ε hε
  have hgc := Metric.continuousAt_iff.mp (isDeriv_continuousAt hg)
  have hM : 0 < |g'| + 1 := by positivity
  obtain ⟨δf, hδf, hf1⟩ := hf (ε / (2 * (|g'| + 1))) (div_pos hε (by positivity))
  obtain ⟨δg_cont, hδg_cont, hg_cont⟩ := hgc δf hδf
  obtain ⟨δg1, hδg1, hg1⟩ := hg 1 one_pos
  obtain ⟨δg2, hδg2, hg2⟩ := hg (ε / (2 * (|f'| + 1))) (div_pos hε (by positivity))
  refine ⟨min δg_cont (min δg1 δg2), lt_min hδg_cont (lt_min hδg1 hδg2), fun y hy0 hyd => ?_⟩
  have hne : y - x ≠ 0 := abs_pos.mp hy0
  have hd_c : |y - x| < δg_cont := lt_of_lt_of_le hyd (min_le_left _ _)
  have hd_1 : |y - x| < δg1 := lt_of_lt_of_le hyd (le_trans (min_le_right _ _) (min_le_left _ _))
  have hd_2 : |y - x| < δg2 := lt_of_lt_of_le hyd (le_trans (min_le_right _ _) (min_le_right _ _))
  have hgy_near : |g y - g x| < δf := by
    simpa [Real.dist_eq] using hg_cont (by simpa [Real.dist_eq] using hd_c)
  have h1 := hg1 y hy0 hd_1
  have h2 := hg2 y hy0 hd_2
  have hgq_le : |(g y - g x) / (y - x)| ≤ |g'| + 1 := by
    have := abs_sub_abs_le_abs_sub ((g y - g x) / (y - x)) g'
    linarith
  by_cases hgy : g y = g x
  · dsimp only
    rw [hgy, sub_self, zero_div, zero_sub, abs_neg]
    have h0 : |0 - g'| < ε / (2 * (|f'| + 1)) := by
      have := h2; rw [hgy, sub_self, zero_div] at this; exact this
    rw [zero_sub, abs_neg] at h0
    rw [abs_mul]
    calc
      |f'| * |g'| ≤ (|f'| + 1) * |g'| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (|f'| + 1) * (ε / (2 * (|f'| + 1))) := mul_lt_mul_of_pos_left h0 (by positivity)
      _ = ε / 2 := by field_simp [show |f'| + 1 ≠ 0 by positivity]
      _ < ε := by linarith
  · have hgy_pos : 0 < |g y - g x| := abs_pos.mpr (sub_ne_zero.mpr hgy)
    have hf_est := hf1 (g y) hgy_pos hgy_near
    have hrew : (f (g y) - f (g x)) / (y - x) - f' * g' =
        ((f (g y) - f (g x)) / (g y - g x) - f') * ((g y - g x) / (y - x)) +
        f' * ((g y - g x) / (y - x) - g') := by
      have hgyne : g y - g x ≠ 0 := sub_ne_zero.mpr hgy
      field_simp; ring
    rw [hrew]
    have ht1 : |((f (g y) - f (g x)) / (g y - g x) - f') * ((g y - g x) / (y - x))| < ε / 2 := by
      rw [abs_mul]
      calc
        |(f (g y) - f (g x)) / (g y - g x) - f'| * |(g y - g x) / (y - x)|
            ≤ |(f (g y) - f (g x)) / (g y - g x) - f'| * (|g'| + 1) :=
              mul_le_mul_of_nonneg_left hgq_le (abs_nonneg _)
        _ < (ε / (2 * (|g'| + 1))) * (|g'| + 1) := mul_lt_mul_of_pos_right hf_est (by positivity)
        _ = ε / 2 := by field_simp [show |g'| + 1 ≠ 0 by positivity]
    have ht2 : |f' * ((g y - g x) / (y - x) - g')| < ε / 2 := by
      rw [abs_mul]
      calc
        |f'| * |(g y - g x) / (y - x) - g'|
            ≤ (|f'| + 1) * |(g y - g x) / (y - x) - g'| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (|f'| + 1) * (ε / (2 * (|f'| + 1))) := mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ε / 2 := by field_simp [show |f'| + 1 ≠ 0 by positivity]
    have htri := abs_add_le
      (((f (g y) - f (g x)) / (g y - g x) - f') * ((g y - g x) / (y - x)))
      (f' * ((g y - g x) / (y - x) - g'))
    linarith

lemma isDeriv_log {x : ℝ} (hx : 0 < x) : IsDeriv Real.log x⁻¹ x := by
  intro ε hε
  refine ⟨min (x / 2) (ε * x ^ 2 / 2), lt_min (by positivity) (by positivity), fun y hy0 hyd => ?_⟩
  have hd1 : |y - x| < x / 2 := lt_of_lt_of_le hyd (min_le_left _ _)
  have hd2 : |y - x| < ε * x ^ 2 / 2 := lt_of_lt_of_le hyd (min_le_right _ _)
  have hy_pos : x / 2 < y := by
    have := (abs_lt.mp hd1).1; linarith
  have hy0' : 0 < y := by linarith
  have hlog_div : Real.log y - Real.log x = Real.log (y / x) := (Real.log_div hy0'.ne' hx.ne').symm
  have hhi : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy0' hx)
  have hlo : 1 - (y / x)⁻¹ ≤ Real.log (y / x) := Real.one_sub_inv_le_log_of_pos (div_pos hy0' hx)
  have hlo' : (y - x) / y ≤ Real.log y - Real.log x := by
    have : 1 - (y / x)⁻¹ = (y - x) / y := by rw [inv_div]; field_simp [hy0'.ne']
    linarith
  have hhi' : Real.log y - Real.log x ≤ (y - x) / x := by
    have : y / x - 1 = (y - x) / x := by field_simp [hx.ne']
    linarith
  have hbound : |(Real.log y - Real.log x) / (y - x) - x⁻¹| ≤ |y - x| / (x * y) := by
    have hxy : 0 < x * y := mul_pos hx hy0'
    rcases lt_or_gt_of_ne (abs_pos.mp hy0) with hneg | hpos
    · -- `y - x < 0`
      have h1 : x⁻¹ ≤ (Real.log y - Real.log x) / (y - x) := by
        rw [le_div_iff_of_neg hneg]
        have : x⁻¹ * (y - x) = (y - x) / x := by field_simp [hx.ne']
        linarith
      have h2 : (Real.log y - Real.log x) / (y - x) ≤ y⁻¹ := by
        rw [div_le_iff_of_neg hneg]
        have : y⁻¹ * (y - x) = (y - x) / y := by field_simp [hy0'.ne']
        linarith
      rw [abs_of_nonneg (by linarith), abs_of_neg hneg]
      have : y⁻¹ - x⁻¹ = -(y - x) / (x * y) := by field_simp [hx.ne', hy0'.ne']; ring
      linarith
    · -- `0 < y - x`
      have h1 : y⁻¹ ≤ (Real.log y - Real.log x) / (y - x) := by
        rw [le_div_iff₀ hpos]
        have : y⁻¹ * (y - x) = (y - x) / y := by field_simp [hy0'.ne']
        linarith
      have h2 : (Real.log y - Real.log x) / (y - x) ≤ x⁻¹ := by
        rw [div_le_iff₀ hpos]
        have : x⁻¹ * (y - x) = (y - x) / x := by field_simp [hx.ne']
        linarith
      rw [abs_of_nonpos (by linarith), abs_of_pos hpos]
      have : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by field_simp [hx.ne', hy0'.ne']
      linarith
  calc
    |(Real.log y - Real.log x) / (y - x) - x⁻¹| ≤ |y - x| / (x * y) := hbound
    _ < (ε * x ^ 2 / 2) / (x * (x / 2)) := by
      have h1 : |y - x| / (x * y) < (ε * x ^ 2 / 2) / (x * y) :=
        div_lt_div_of_pos_right hd2 (mul_pos hx hy0')
      have h2 : (ε * x ^ 2 / 2) / (x * y) ≤ (ε * x ^ 2 / 2) / (x * (x / 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      linarith
    _ = ε := by field_simp [hx.ne']

lemma isDeriv_xlogx {x : ℝ} (hx : 0 < x) :
    IsDeriv (fun t => t * Real.log t) (Real.log x + 1) x := by
  have h := isDeriv_mul (isDeriv_id x) (isDeriv_log hx)
  have hsimp : 1 * Real.log x + x * x⁻¹ = Real.log x + 1 := by
    rw [one_mul, mul_inv_cancel₀ hx.ne']
  rwa [hsimp] at h

lemma isDeriv_congr_nhds {f g : ℝ → ℝ} {f' x : ℝ} (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (heq : ∀ y, |y - x| < δ₀ → f y = g y) (hf : IsDeriv f f' x) :
    IsDeriv g f' x := by
  intro ε hε
  obtain ⟨δ, hδ, hf1⟩ := hf ε hε
  refine ⟨min δ δ₀, lt_min hδ hδ₀, fun y hy0 hyd => ?_⟩
  have hx0 : f x = g x := heq x (by simpa using hδ₀)
  have hy_eq : f y = g y := heq y (lt_of_lt_of_le hyd (min_le_right _ _))
  rw [← hx0, ← hy_eq]
  exact hf1 y hy0 (lt_of_lt_of_le hyd (min_le_left _ _))

/-- **Zero-MVT Monotonicity Theorem from `IsDeriv`**:
If `f` is continuous on `[a, b]` and has nonnegative `IsDeriv` on `(a, b]`, then `f a ≤ f b`. -/
theorem monotone_of_isDeriv_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x, a < x → x ≤ b → ∃ f' : ℝ, 0 ≤ f' ∧ IsDeriv f f' x) :
    f a ≤ f b := by
  apply le_of_forall_pos_le_add
  intro ε hε
  rcases eq_or_lt_of_le hab with rfl | hlt
  · linarith
  set ε' := ε / (b - a)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  set g : ℝ → ℝ := fun x => f x + ε' * x
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    hcont.add (continuousOn_const.mul continuousOn_id)
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hg_cont
  have hca : c = a := by
    by_contra hne
    have hca_lt : a < c := lt_of_le_of_ne hc_mem.1 (Ne.symm hne)
    obtain ⟨f', hf'0, hfd⟩ := hderiv c hca_lt hc_mem.2
    have hgd : IsDeriv g (f' + ε') c := by
      have hlin := isDeriv_const_mul ε' (isDeriv_id c)
      simpa [g, mul_one] using isDeriv_add hfd hlin
    have hpos : 0 < f' + ε' := by linarith
    obtain ⟨δ, hδ, hg1⟩ := hgd ((f' + ε') / 2) (by linarith)
    set step := min (δ / 2) ((c - a) / 2)
    have hstep_pos : 0 < step := lt_min (by linarith) (by linarith)
    set y := c - step
    have hy_mem : y ∈ Set.Icc a b := ⟨by
      have : step ≤ (c - a) / 2 := min_le_right _ _
      linarith, by linarith [hc_mem.2]⟩
    have hyc : y - c = -step := by simp [y]
    have hy0 : 0 < |y - c| := by rw [hyc, abs_neg, abs_of_pos hstep_pos]; exact hstep_pos
    have hyd : |y - c| < δ := by
      rw [hyc, abs_neg, abs_of_pos hstep_pos]
      have : step ≤ δ / 2 := min_le_left _ _
      linarith
    have hq := (abs_lt.mp (hg1 y hy0 hyd)).1
    have hq_pos : 0 < (g y - g c) / (y - c) := by linarith
    have hneg_den : y - c < 0 := by linarith
    have hgy_lt : g y < g c := by
      have := (lt_div_iff_of_neg hneg_den).mp hq_pos
      linarith
    have hgc_le : g c ≤ g y := hc_min hy_mem
    linarith
  have hgab : g a ≤ g b := by rw [← hca]; exact hc_min ⟨hab, le_rfl⟩
  have hdiff : ε' * (b - a) = ε := div_mul_cancel₀ ε (by linarith)
  simp only [g] at hgab
  linarith

/-! ### Section 2: Core Definitions (`entG`, `yzBinEnt`, `yzW`, `yzKL5`, `yzT`, `yzXi`, `yzC`) -/

/-- `g(x) = x log x` with `g(0) = 0`. -/
noncomputable def entG (x : ℝ) : ℝ :=
  if x = 0 then 0 else x * Real.log x

lemma entG_zero : entG 0 = 0 := by simp [entG]

lemma entG_one : entG 1 = 0 := by simp [entG]

lemma entG_of_pos {x : ℝ} (hx : 0 < x) : entG x = x * Real.log x := by
  simp [entG, hx.ne']

lemma entG_continuousOn_Ici : ContinuousOn entG (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · -- Continuity at `x = 0` via `|y log y| ≤ 2 √y` for `0 < y < 1`!
    refine ⟨min (1 / 2) ((ε / 3) ^ 2), lt_min (by norm_num) (by positivity), fun y hy hyd => ?_⟩
    rw [Real.dist_eq, sub_zero] at hyd
    rw [Real.dist_eq, entG_zero, sub_zero]
    have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
    rcases eq_or_lt_of_le hy0 with rfl | hy_pos
    · simpa [entG_zero] using hε
    · rw [abs_of_pos hy_pos] at hyd
      have hy_lt1 : y < 1 := lt_of_lt_of_le (lt_of_lt_of_le hyd (min_le_left _ _)) (by norm_num)
      have hy_sq : y < (ε / 3) ^ 2 := lt_of_lt_of_le hyd (min_le_right _ _)
      rw [entG_of_pos hy_pos]
      have hlog_neg : Real.log y ≤ 0 := Real.log_nonpos hy_pos.le hy_lt1.le
      have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
      have hlog_sq : Real.log y = 2 * Real.log (Real.sqrt y) := by
        have : y = Real.sqrt y ^ 2 := (Real.sq_sqrt hy0).symm
        conv_lhs => rw [this]
        rw [Real.log_pow]; push_cast; ring
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)
      rw [Real.log_inv] at hinv
      have hneg_le : -Real.log y ≤ 2 * (Real.sqrt y)⁻¹ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hneg_le hy_pos.le
      have hprod : y * (2 * (Real.sqrt y)⁻¹) = 2 * Real.sqrt y := by
        have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0
        field_simp [hsq_pos.ne']; linarith
      have hsqrt_lt : Real.sqrt y < ε / 3 := by
        have h1 : Real.sqrt y < Real.sqrt ((ε / 3) ^ 2) := Real.sqrt_lt_sqrt hy0 hy_sq
        rwa [Real.sqrt_sq (by linarith)] at h1
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hy_pos.le hlog_neg)]
      linarith
  · -- Continuity at `x > 0` via `isDeriv_xlogx`!
    have hd : IsDeriv entG (Real.log x + 1) x :=
      isDeriv_congr_nhds (x / 2) (by linarith)
        (fun y hy => by
          have hy_pos : 0 < y := by have := (abs_lt.mp hy).1; linarith
          exact (entG_of_pos hy_pos).symm)
        (isDeriv_xlogx hx_pos)
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (isDeriv_continuousAt hd) ε hε
    exact ⟨δ, hδ, fun y _ hyd => hcont hyd⟩

/-- Binary entropy `h(p) = -(g(p) + g(1 - p))`. -/
noncomputable def yzBinEnt (p : ℝ) : ℝ := -(entG p + entG (1 - p))

/-- `Λ(a, b) = g(a + b) - g(a) - g(b)`. -/
noncomputable def Lambda (a b : ℝ) : ℝ := entG (a + b) - entG a - entG b

/-- Yang–Zhang function `W(t, q) = Λ(t, 1) + ∑_{i=0}^3 (h(q_i) - Λ(t, q_i))`. -/
noncomputable def yzW (t : ℝ) (q : Fin 5 → ℝ) : ℝ :=
  Lambda t 1 + ∑ i : Fin 4, (yzBinEnt (q i.castSucc) - Lambda t (q i.castSucc))

/-- 5-class KL divergence `D(q ‖ ρ) = ∑_{i=0}^4 q_i log(q_i / ρ_i)`. -/
noncomputable def yzKL5 (q ρ : Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin 5, if q i = 0 then 0 else q i * Real.log (q i / ρ i)

/-- `W(t, q)` rewritten cleanly in terms of `entG` (Yang–Zhang Section 3, p. 6). -/
lemma yzW_eq_entG (t : ℝ) (q : Fin 5 → ℝ) :
    yzW t q = entG (1 + t) + 3 * entG t -
      ∑ i : Fin 4, (entG (t + q i.castSucc) + entG (1 - q i.castSucc)) := by
  unfold yzW Lambda yzBinEnt
  rw [entG_one, Fin.sum_univ_four, Fin.sum_univ_four, show t + 1 = 1 + t by ring]
  ring

/-- `D(q ‖ ρ) = ∑ g(q_i) - ∑ q_i log(ρ_i)` when `ρ_i > 0`. -/
lemma yzKL5_eq_entG {q ρ : Fin 5 → ℝ} (hρ : ∀ i, 0 < ρ i) :
    yzKL5 q ρ = (∑ i : Fin 5, entG (q i)) - ∑ i : Fin 5, q i * Real.log (ρ i) := by
  unfold yzKL5 entG
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hq : q i = 0
  · simp [hq]
  · simp only [hq, ↓reduceIte]
    rw [Real.log_div hq (hρ i).ne']
    ring

/-- Yang–Zhang Lemma 3 trial parameters `(T, ξ, ξ₅, C)`. -/
noncomputable def yzT (r : Fin 4 → ℝ) : ℝ :=
  ((1 + r 0) * (1 + r 1) * (1 + r 2) * (1 + r 3) - 1)⁻¹

noncomputable def yzXi (r : Fin 4 → ℝ) (i : Fin 4) : ℝ := yzT r * r i

noncomputable def yzXi5 (r : Fin 4 → ℝ) : ℝ :=
  1 - (yzXi r 0 + yzXi r 1 + yzXi r 2 + yzXi r 3)

noncomputable def yzXiVec (r : Fin 4 → ℝ) : Fin 5 → ℝ :=
  Fin.snoc (yzXi r) (yzXi5 r)

noncomputable def yzC (r : Fin 4 → ℝ) : ℝ :=
  (1 + yzT r) / ((1 - yzXi r 0) * (1 - yzXi r 1) * (1 - yzXi r 2) * (1 - yzXi r 3))

noncomputable def yzCi (r : Fin 4 → ℝ) : Fin 5 → ℝ :=
  Fin.snoc
    (fun i : Fin 4 => yzC r * (yzXi r i) ^ 3 * ((1 - yzXi r i) / (yzT r + yzXi r i)))
    (yzC r * (yzXi5 r) ^ 3)

lemma yzT_pos {r : Fin 4 → ℝ} (hr : ∀ i, 0 < r i) : 0 < yzT r := by
  unfold yzT
  have h0 := hr 0; have h1 := hr 1; have h2 := hr 2; have h3 := hr 3
  have hprod : 1 < (1 + r 0) * (1 + r 1) * (1 + r 2) * (1 + r 3) := by
    have ha : 1 < (1 + r 0) * (1 + r 1) := by nlinarith
    have hb : 1 < (1 + r 2) * (1 + r 3) := by nlinarith
    nlinarith
  exact inv_pos.mpr (by linarith)

lemma yzXiVec_props {r : Fin 4 → ℝ} (hr : ∀ i, 0 < r i) :
    (∀ i : Fin 5, 0 < yzXiVec r i) ∧ (∑ i : Fin 5, yzXiVec r i = 1) ∧
    (∀ i : Fin 4, yzXiVec r i.castSucc = yzXi r i) ∧ yzXiVec r 4 = yzXi5 r := by
  have hT := yzT_pos hr
  have h0 := hr 0; have h1 := hr 1; have h2 := hr 2; have h3 := hr 3
  have hsum_lt : r 0 + r 1 + r 2 + r 3 < (1 + r 0) * (1 + r 1) * (1 + r 2) * (1 + r 3) - 1 := by
    have hdiff : (1 + r 0) * (1 + r 1) * (1 + r 2) * (1 + r 3) - 1 - (r 0 + r 1 + r 2 + r 3) =
        r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 1 * r 2 + r 1 * r 3 + r 2 * r 3 +
        r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 2 * r 3 + r 1 * r 2 * r 3 +
        r 0 * r 1 * r 2 * r 3 := by ring
    have hpos : 0 < r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 1 * r 2 + r 1 * r 3 + r 2 * r 3 +
        r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 2 * r 3 + r 1 * r 2 * r 3 +
        r 0 * r 1 * r 2 * r 3 := by positivity
    linarith
  have hT_inv : (yzT r)⁻¹ = (1 + r 0) * (1 + r 1) * (1 + r 2) * (1 + r 3) - 1 := inv_inv _
  have hξ5_pos : 0 < yzXi5 r := by
    unfold yzXi5 yzXi
    have h1 : yzT r * (r 0 + r 1 + r 2 + r 3) < yzT r * (yzT r)⁻¹ :=
      mul_lt_mul_of_pos_left (by linarith) hT
    rw [mul_inv_cancel₀ hT.ne'] at h1
    linarith
  refine ⟨?_, ?_, fun i => Fin.snoc_castSucc _ _ i, Fin.snoc_last _ _⟩
  · intro i
    fin_cases i
    · change 0 < yzXiVec r (0 : Fin 4).castSucc; rw [yzXiVec, Fin.snoc_castSucc]; exact mul_pos hT h0
    · change 0 < yzXiVec r (1 : Fin 4).castSucc; rw [yzXiVec, Fin.snoc_castSucc]; exact mul_pos hT h1
    · change 0 < yzXiVec r (2 : Fin 4).castSucc; rw [yzXiVec, Fin.snoc_castSucc]; exact mul_pos hT h2
    · change 0 < yzXiVec r (3 : Fin 4).castSucc; rw [yzXiVec, Fin.snoc_castSucc]; exact mul_pos hT h3
    · change 0 < yzXiVec r (Fin.last 4); rw [yzXiVec, Fin.snoc_last]; exact hξ5_pos
  · rw [Fin.sum_univ_five]
    change yzXiVec r (0 : Fin 4).castSucc + yzXiVec r (1 : Fin 4).castSucc +
      yzXiVec r (2 : Fin 4).castSucc + yzXiVec r (3 : Fin 4).castSucc +
      yzXiVec r (Fin.last 4) = 1
    simp only [yzXiVec, Fin.snoc_castSucc, Fin.snoc_last, yzXi5]
    ring

lemma yzXi_root_eq {r : Fin 4 → ℝ} (hr : ∀ i, 0 < r i) :
    (yzT r + yzXi r 0) * (yzT r + yzXi r 1) * (yzT r + yzXi r 2) * (yzT r + yzXi r 3) =
      (yzT r) ^ 3 * (yzT r + 1) := by
  have hT := yzT_pos hr
  have hprod : (1 + r 0) * (1 + r 1) * (1 + r 2) * (1 + r 3) = 1 + (yzT r)⁻¹ := by
    unfold yzT
    have hden : (1 + r 0) * (1 + r 1) * (1 + r 2) * (1 + r 3) - 1 ≠ 0 := by
      have h0 := hr 0; have h1 := hr 1; have h2 := hr 2; have h3 := hr 3
      have ha : 1 < (1 + r 0) * (1 + r 1) := by nlinarith
      have hb : 1 < (1 + r 2) * (1 + r 3) := by nlinarith
      nlinarith
    rw [inv_inv]; ring
  simp only [yzXi]
  have hfac : (yzT r + yzT r * r 0) * (yzT r + yzT r * r 1) *
      (yzT r + yzT r * r 2) * (yzT r + yzT r * r 3) =
      (yzT r) ^ 4 * ((1 + r 0) * (1 + r 1) * (1 + r 2) * (1 + r 3)) := by ring
  rw [hfac, hprod]
  field_simp [hT.ne']

/-! ### Section 3: Unique Minimizer `t*(q) > 0` of `t ↦ W(t, q)` for Interior `q` -/

def elem2 (q : Fin 5 → ℝ) : ℝ :=
  q 0 * q 1 + q 0 * q 2 + q 0 * q 3 + q 1 * q 2 + q 1 * q 3 + q 2 * q 3

def elem3 (q : Fin 5 → ℝ) : ℝ :=
  q 0 * q 1 * q 2 + q 0 * q 1 * q 3 + q 0 * q 2 * q 3 + q 1 * q 2 * q 3

def elem4 (q : Fin 5 → ℝ) : ℝ :=
  q 0 * q 1 * q 2 * q 3

lemma prod_sub_cubic {q : Fin 5 → ℝ} (hq_sum : ∑ i : Fin 5, q i = 1) (t : ℝ) :
    (t + q 0) * (t + q 1) * (t + q 2) * (t + q 3) - t ^ 3 * (t + 1) =
      -q 4 * t ^ 3 + elem2 q * t ^ 2 + elem3 q * t + elem4 q := by
  rw [Fin.sum_univ_five] at hq_sum
  unfold elem2 elem3 elem4
  linear_combination (t ^ 3) * hq_sum

noncomputable def cubicRHS (q : Fin 5 → ℝ) (t : ℝ) : ℝ :=
  elem2 q / t + elem3 q / t ^ 2 + elem4 q / t ^ 3

lemma cubicRHS_strictAnti {q : Fin 5 → ℝ} (hq : ∀ i, 0 < q i) {t1 t2 : ℝ}
    (ht1 : 0 < t1) (hlt : t1 < t2) : cubicRHS q t2 < cubicRHS q t1 := by
  have he2 : 0 < elem2 q := by unfold elem2; have := hq 0; have := hq 1; have := hq 2; have := hq 3; positivity
  have he3 : 0 < elem3 q := by unfold elem3; have := hq 0; have := hq 1; have := hq 2; have := hq 3; positivity
  have he4 : 0 < elem4 q := by unfold elem4; have := hq 0; have := hq 1; have := hq 2; have := hq 3; positivity
  have ht2 : 0 < t2 := lt_trans ht1 hlt
  unfold cubicRHS
  have h1 : elem2 q / t2 < elem2 q / t1 := div_lt_div_of_pos_left he2 ht1 hlt
  have h2 : elem3 q / t2 ^ 2 < elem3 q / t1 ^ 2 :=
    div_lt_div_of_pos_left he3 (pow_pos ht1 2) (by nlinarith)
  have h3 : elem4 q / t2 ^ 3 < elem4 q / t1 ^ 3 :=
    div_lt_div_of_pos_left he4 (pow_pos ht1 3) (pow_lt_pow_left₀ hlt ht1.le (by decide))
  linarith

lemma exists_unique_minT {q : Fin 5 → ℝ} (hq : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin 5, q i = 1) :
    ∃! t : ℝ, 0 < t ∧
      (t + q 0) * (t + q 1) * (t + q 2) * (t + q 3) = t ^ 3 * (t + 1) := by
  have he2 : 0 < elem2 q := by unfold elem2; have := hq 0; have := hq 1; have := hq 2; have := hq 3; positivity
  have he3 : 0 < elem3 q := by unfold elem3; have := hq 0; have := hq 1; have := hq 2; have := hq 3; positivity
  have he4 : 0 < elem4 q := by unfold elem4; have := hq 0; have := hq 1; have := hq 2; have := hq 3; positivity
  have hq4 : 0 < q 4 := hq 4
  have hequiv : ∀ t : ℝ, 0 < t →
      ((t + q 0) * (t + q 1) * (t + q 2) * (t + q 3) = t ^ 3 * (t + 1) ↔ cubicRHS q t = q 4) := by
    intro t ht
    have hsub := prod_sub_cubic hq_sum t
    unfold cubicRHS
    constructor
    · intro h
      have h0 : -q 4 * t ^ 3 + elem2 q * t ^ 2 + elem3 q * t + elem4 q = 0 := by linarith
      field_simp [ht.ne']; linarith
    · intro h
      have h0 : elem2 q * t ^ 2 + elem3 q * t + elem4 q = q 4 * t ^ 3 := by
        have := congrArg (· * t ^ 3) h
        field_simp [ht.ne'] at this
        linarith
      linarith
  -- Bracket the root between `a = min 1 (elem2 q / (2 * q 4))` and `b = (elem2 q + elem3 q + elem4 q) / q 4 + 1`!
  set a := min (1 / 2) (elem2 q / (2 * q 4))
  set b := (elem2 q + elem3 q + elem4 q) / q 4 + 1
  have ha_pos : 0 < a := lt_min (by norm_num) (by positivity)
  have hab : a ≤ b := by
    have h1 : a ≤ 1 / 2 := min_le_left _ _
    have h2 : 1 ≤ b := by simp only [b]; linarith [div_pos (show 0 < elem2 q + elem3 q + elem4 q by linarith) hq4]
    linarith
  have hfa : q 4 ≤ cubicRHS q a := by
    unfold cubicRHS
    have ha_le : a ≤ elem2 q / (2 * q 4) := min_le_right _ _
    have h1 : 2 * q 4 ≤ elem2 q / a := by
      rw [le_div_iff₀ ha_pos]
      have := (le_div_iff₀ (show 0 < 2 * q 4 by linarith)).mp ha_le
      linarith
    have h2 : 0 ≤ elem3 q / a ^ 2 := by positivity
    have h3 : 0 ≤ elem4 q / a ^ 3 := by positivity
    linarith
  have hfb : cubicRHS q b ≤ q 4 := by
    unfold cubicRHS
    have hb1 : 1 ≤ b := by simp only [b]; linarith [div_pos (show 0 < elem2 q + elem3 q + elem4 q by linarith) hq4]
    have hb_pos : 0 < b := by linarith
    have h1 : elem3 q / b ^ 2 ≤ elem3 q / b := div_le_div_of_nonneg_left he3.le hb_pos (by nlinarith)
    have h2 : elem4 q / b ^ 3 ≤ elem4 q / b := div_le_div_of_nonneg_left he4.le hb_pos (by nlinarith)
    have h3 : (elem2 q + elem3 q + elem4 q) / b ≤ q 4 := by
      rw [div_le_iff₀ hb_pos]
      have : q 4 * ((elem2 q + elem3 q + elem4 q) / q 4) = elem2 q + elem3 q + elem4 q :=
        mul_div_cancel₀ _ hq4.ne'
      simp only [b]; nlinarith
    have hsum : elem2 q / b + elem3 q / b + elem4 q / b = (elem2 q + elem3 q + elem4 q) / b := by ring
    linarith
  have hcont : ContinuousOn (cubicRHS q) (Set.Icc a b) := by
    unfold cubicRHS
    have hne : ∀ t ∈ Set.Icc a b, t ≠ 0 := fun t ht => (lt_of_lt_of_le ha_pos ht.1).ne'
    exact ((continuousOn_const.div continuousOn_id hne).add
      (continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (hne t ht)))).add
      (continuousOn_const.div (continuousOn_id.pow 3) (fun t ht => pow_ne_zero 3 (hne t ht)))
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' hab hcont ⟨hfb, hfa⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht_mem.1
  refine ⟨t, ⟨ht_pos, (hequiv t ht_pos).mpr ht_eq⟩, ?_⟩
  intro t' ⟨ht'_pos, ht'_eq⟩
  have hEq := (hequiv t' ht'_pos).mp ht'_eq
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have := cubicRHS_strictAnti hq ht'_pos hlt; linarith
  · have := cubicRHS_strictAnti hq ht_pos hgt; linarith

/-- The unique minimizer `t*(q) > 0` for interior `q` (0 outside). -/
noncomputable def yzMinT (q : Fin 5 → ℝ) : ℝ :=
  if h : (∀ i, 0 < q i) ∧ ∑ i : Fin 5, q i = 1 then
    Classical.choose (exists_unique_minT h.1 h.2)
  else 0

lemma yzMinT_spec {q : Fin 5 → ℝ} (hq : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin 5, q i = 1) :
    0 < yzMinT q ∧
    (yzMinT q + q 0) * (yzMinT q + q 1) * (yzMinT q + q 2) * (yzMinT q + q 3) =
      (yzMinT q) ^ 3 * (yzMinT q + 1) := by
  simp only [yzMinT, hq, hq_sum]
  exact (Classical.choose_spec (exists_unique_minT hq hq_sum)).1

lemma yzMinT_unique {q : Fin 5 → ℝ} (hq : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin 5, q i = 1)
    {t : ℝ} (ht : 0 < t)
    (heq : (t + q 0) * (t + q 1) * (t + q 2) * (t + q 3) = t ^ 3 * (t + 1)) :
    t = yzMinT q := by
  simp only [yzMinT, hq, hq_sum]
  exact (Classical.choose_spec (exists_unique_minT hq hq_sum)).2 t ⟨ht, heq⟩

lemma yzMinT_xi {r : Fin 4 → ℝ} (hr : ∀ i, 0 < r i) :
    yzMinT (yzXiVec r) = yzT r := by
  have hp := yzXiVec_props hr
  have hroot : (yzT r + yzXiVec r 0) * (yzT r + yzXiVec r 1) *
      (yzT r + yzXiVec r 2) * (yzT r + yzXiVec r 3) = (yzT r) ^ 3 * (yzT r + 1) := by
    have h0 : yzXiVec r 0 = yzXi r 0 := hp.2.2.1 0
    have h1 : yzXiVec r 1 = yzXi r 1 := hp.2.2.1 1
    have h2 : yzXiVec r 2 = yzXi r 2 := hp.2.2.1 2
    have h3 : yzXiVec r 3 = yzXi r 3 := hp.2.2.1 3
    rw [h0, h1, h2, h3]
    exact yzXi_root_eq hr
  exact (yzMinT_unique hp.1 hp.2.1 (yzT_pos hr) hroot).symm

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ContinuousOn.congr (h1.add h2) (fun x _ => by simp [Finset.sum_insert ha])

/-- For interior `q`, `t*(q)` globally minimizes `t ↦ yzW t q` over all `t ≥ 0`! -/
theorem yzW_ge_minT {q : Fin 5 → ℝ} (hq : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin 5, q i = 1)
    {t : ℝ} (ht : 0 ≤ t) : yzW (yzMinT q) q ≤ yzW t q := by
  set t0 := yzMinT q
  have ht0_spec := yzMinT_spec hq hq_sum
  have ht0_pos : 0 < t0 := ht0_spec.1
  have hderivW : ∀ s : ℝ, 0 < s →
      IsDeriv (fun u => yzW u q)
        (Real.log ((1 + s) * s ^ 3 / ((s + q 0) * (s + q 1) * (s + q 2) * (s + q 3)))) s := by
    intro s hs
    have hq0 := hq 0; have hq1 := hq 1; have hq2 := hq 2; have hq3 := hq 3
    have h1 : IsDeriv (fun u => entG (1 + u)) (Real.log (1 + s) + 1) s := by
      have hlin : IsDeriv (fun u => 1 + u) 1 s := by
        simpa using isDeriv_add (isDeriv_const 1 s) (isDeriv_id s)
      have hc := isDeriv_comp (isDeriv_xlogx (show 0 < 1 + s by linarith)) hlin
      rw [mul_one] at hc
      exact isDeriv_congr_nhds (s / 2) (by linarith)
        (fun u hu => (entG_of_pos (by have := (abs_lt.mp hu).1; linarith)).symm) hc
    have h2 : IsDeriv (fun u => 3 * entG u) (3 * (Real.log s + 1)) s :=
      isDeriv_const_mul 3 (isDeriv_congr_nhds (s / 2) (by linarith)
        (fun u hu => (entG_of_pos (by have := (abs_lt.mp hu).1; linarith)).symm) (isDeriv_xlogx hs))
    have h3 : ∀ i : Fin 4, IsDeriv (fun u => entG (u + q i.castSucc) + entG (1 - q i.castSucc))
        (Real.log (s + q i.castSucc) + 1) s := by
      intro i
      have hqi : 0 < q i.castSucc := hq i.castSucc
      have hlin : IsDeriv (fun u => u + q i.castSucc) 1 s := by
        simpa using isDeriv_add (isDeriv_id s) (isDeriv_const (q i.castSucc) s)
      have hc := isDeriv_comp (f := fun v => v * Real.log v) (g := fun u => u + q i.castSucc)
        (isDeriv_xlogx (show 0 < s + q i.castSucc by linarith)) hlin
      rw [mul_one] at hc
      have hterm := isDeriv_congr_nhds (s / 2) (by linarith)
        (fun u hu => (entG_of_pos (by have := (abs_lt.mp hu).1; linarith)).symm) hc
      simpa using isDeriv_add hterm (isDeriv_const (entG (1 - q i.castSucc)) s)
    have hsum := isDeriv_finset_sum (Finset.univ : Finset (Fin 4))
      (fun i u => entG (u + q i.castSucc) + entG (1 - q i.castSucc))
      (fun i => Real.log (s + q i.castSucc) + 1) s (fun i _ => h3 i)
    have hall := isDeriv_sub (isDeriv_add h1 h2) hsum
    have hval : (Real.log (1 + s) + 1 + 3 * (Real.log s + 1)) -
        ∑ i : Fin 4, (Real.log (s + q i.castSucc) + 1) =
        Real.log ((1 + s) * s ^ 3 / ((s + q 0) * (s + q 1) * (s + q 2) * (s + q 3))) := by
      rw [Fin.sum_univ_four]
      have hlog_num : Real.log ((1 + s) * s ^ 3) = Real.log (1 + s) + 3 * Real.log s := by
        rw [Real.log_mul (by linarith) (pow_pos hs 3).ne', Real.log_pow]; push_cast; ring
      have hlog_den : Real.log ((s + q 0) * (s + q 1) * (s + q 2) * (s + q 3)) =
          Real.log (s + q 0) + Real.log (s + q 1) + Real.log (s + q 2) + Real.log (s + q 3) := by
        rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by positivity) (by linarith),
          Real.log_mul (by linarith) (by linarith)]
      rw [Real.log_div (by positivity) (by positivity), hlog_num, hlog_den]
      change Real.log (1 + s) + 1 + 3 * (Real.log s + 1) -
        (Real.log (s + q 0) + 1 + (Real.log (s + q 1) + 1) +
         (Real.log (s + q 2) + 1) + (Real.log (s + q 3) + 1)) = _
      ring
    rw [← hval]
    have hfun : (fun u => yzW u q) =
        fun u => entG (1 + u) + 3 * entG u -
          ∑ i : Fin 4, (entG (u + q i.castSucc) + entG (1 - q i.castSucc)) := by
      funext u; exact yzW_eq_entG u q
    rwa [hfun]
  have hcontW : ContinuousOn (fun u => yzW u q) (Set.Ici 0) := by
    have hfun : (fun u => yzW u q) =
        fun u => entG (1 + u) + 3 * entG u -
          ∑ i : Fin 4, (entG (u + q i.castSucc) + entG (1 - q i.castSucc)) := by
      funext u; exact yzW_eq_entG u q
    rw [hfun]
    have hc1 : ContinuousOn (fun u => entG (1 + u)) (Set.Ici 0) :=
      entG_continuousOn_Ici.comp (continuousOn_const.add continuousOn_id)
        (fun u hu => Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hu]))
    have hc2 : ContinuousOn (fun u => 3 * entG u) (Set.Ici 0) :=
      continuousOn_const.mul entG_continuousOn_Ici
    have hc3 : ContinuousOn (fun u => ∑ i : Fin 4, (entG (u + q i.castSucc) + entG (1 - q i.castSucc))) (Set.Ici 0) := by
      apply continuousOn_sum
      intro i _
      have hqi := (hq i.castSucc).le
      exact (entG_continuousOn_Ici.comp (continuousOn_id.add continuousOn_const)
        (fun u hu => Set.mem_Ici.mpr (by dsimp only [Pi.add_apply, id_eq]; linarith [Set.mem_Ici.mp hu]))).add continuousOn_const
    exact (hc1.add hc2).sub hc3
  have hroot0 : cubicRHS q t0 = q 4 := by
    have hsub := prod_sub_cubic hq_sum t0
    have h0 : -q 4 * t0 ^ 3 + elem2 q * t0 ^ 2 + elem3 q * t0 + elem4 q = 0 := by
      linarith [ht0_spec.2]
    unfold cubicRHS; field_simp [ht0_pos.ne']; linarith
  rcases le_or_gt t0 t with hge | hlt
  · -- `t0 ≤ t`: derivative `≥ 0` on `(t0, t]`!
    refine monotone_of_isDeriv_nonneg hge
      (hcontW.mono (fun u hu => Set.mem_Ici.mpr (le_trans ht0_pos.le hu.1))) ?_
    intro s hs_gt _
    have hs_pos : 0 < s := lt_trans ht0_pos hs_gt
    refine ⟨_, ?_, hderivW s hs_pos⟩
    apply Real.log_nonneg
    rw [one_le_div (by have := hq 0; have := hq 1; have := hq 2; have := hq 3; positivity)]
    have hcr := cubicRHS_strictAnti hq ht0_pos hs_gt
    rw [hroot0] at hcr
    unfold cubicRHS at hcr
    have hpoly : elem2 q * s ^ 2 + elem3 q * s + elem4 q < q 4 * s ^ 3 := by
      have hm := mul_lt_mul_of_pos_right hcr (pow_pos hs_pos 3)
      have hL : (elem2 q / s + elem3 q / s ^ 2 + elem4 q / s ^ 3) * s ^ 3 =
          elem2 q * s ^ 2 + elem3 q * s + elem4 q := by field_simp [hs_pos.ne']
      linarith
    have hsub := prod_sub_cubic hq_sum s
    linarith
  · -- `0 ≤ t < t0`: derivative `≤ 0` on `(t, t0]`, so `-yzW · q` has derivative `≥ 0`!
    have hmono := monotone_of_isDeriv_nonneg (f := fun u => -yzW u q) hlt.le
      (hcontW.neg.mono (fun u hu => Set.mem_Ici.mpr (le_trans ht hu.1))) ?_
    · linarith
    · intro s hs_gt hs_le
      have hs_pos : 0 < s := lt_of_le_of_lt ht hs_gt
      refine ⟨_, ?_, isDeriv_neg (hderivW s hs_pos)⟩
      have hlog_le : Real.log ((1 + s) * s ^ 3 / ((s + q 0) * (s + q 1) * (s + q 2) * (s + q 3))) ≤ 0 := by
        apply Real.log_nonpos (by have := hq 0; have := hq 1; have := hq 2; have := hq 3; positivity)
        rw [div_le_one (by have := hq 0; have := hq 1; have := hq 2; have := hq 3; positivity)]
        rcases eq_or_lt_of_le hs_le with rfl | hs_lt
        · linarith [ht0_spec.2]
        · have hcr := cubicRHS_strictAnti hq hs_pos hs_lt
          rw [hroot0] at hcr
          unfold cubicRHS at hcr
          have hpoly : q 4 * s ^ 3 < elem2 q * s ^ 2 + elem3 q * s + elem4 q := by
            have hm := mul_lt_mul_of_pos_right hcr (pow_pos hs_pos 3)
            have hL : (elem2 q / s + elem3 q / s ^ 2 + elem4 q / s ^ 3) * s ^ 3 =
                elem2 q * s ^ 2 + elem3 q * s + elem4 q := by field_simp [hs_pos.ne']
            linarith
          have hsub := prod_sub_cubic hq_sum s
          linarith
      linarith

/-! ### Section 4: The Three Pure-Algebra Hessian Bounds (Yang–Zhang Eq. 3.3) -/

/-- **Hessian Bound 1 (Yang–Zhang p. 6)**:
For `q_i > 0`, `∑_{i=0}^4 q_i = 1`, `∑_{i=0}^4 d_i = 0`:
`∑_{i=0}^3 d_i^2 / (1 - q_i) ≤ ∑_{i=0}^4 d_i^2 / q_i`. -/
lemma hess_bound_1 {q d : Fin 5 → ℝ} (hq : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin 5, q i = 1)
    (hd_sum : ∑ i : Fin 5, d i = 0) :
    ∑ i : Fin 4, d i.castSucc ^ 2 / (1 - q i.castSucc) ≤ ∑ i : Fin 5, d i ^ 2 / q i := by
  have hq_lt1 : ∀ i : Fin 5, q i < 1 := by
    intro i
    have hrest : 0 < ∑ j ∈ Finset.univ.erase i, q j := by
      have hne : (Finset.univ.erase i : Finset (Fin 5)).Nonempty := by
        by_cases hi : i = 0
        · exact ⟨1, Finset.mem_erase.mpr ⟨by rw [hi]; decide, Finset.mem_univ _⟩⟩
        · exact ⟨0, Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩⟩
      exact Finset.sum_pos (fun j _ => hq j) hne
    have hsplit := Finset.add_sum_erase Finset.univ q (Finset.mem_univ i)
    linarith
  have hsub4 : ∑ i : Fin 4, d i.castSucc ^ 2 / (1 - q i.castSucc) ≤
      ∑ i : Fin 5, d i ^ 2 / (1 - q i) := by
    rw [Fin.sum_univ_castSucc (f := fun i : Fin 5 => d i ^ 2 / (1 - q i))]
    have h4nn : 0 ≤ d (Fin.last 4) ^ 2 / (1 - q (Fin.last 4)) :=
      div_nonneg (sq_nonneg _) (by linarith [hq_lt1 (Fin.last 4)])
    linarith
  suffices h5 : ∑ i : Fin 5, d i ^ 2 / (1 - q i) ≤ ∑ i : Fin 5, d i ^ 2 / q i by linarith
  by_cases hall : ∀ i : Fin 5, q i ≤ 1 / 2
  · apply Finset.sum_le_sum; intro i _
    exact div_le_div_of_nonneg_left (sq_nonneg _) (hq i) (by linarith [hall i])
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    have hj_pos : 0 < q j := hq j
    have hj_1m : 0 < 1 - q j := by linarith [hq_lt1 j]
    -- Cauchy–Schwarz on `d j = - ∑_{i ≠ j} d i`: `d_j^2 / (1 - q_j) ≤ ∑_{i ≠ j} d_i^2 / q_i`!
    have hcs : d j ^ 2 / (1 - q j) ≤ ∑ i ∈ Finset.univ.erase j, d i ^ 2 / q i := by
      have hsum_q : ∑ i ∈ Finset.univ.erase j, q i = 1 - q j := by
        have := Finset.add_sum_erase Finset.univ q (Finset.mem_univ j)
        linarith
      have hsum_d : ∑ i ∈ Finset.univ.erase j, d i = -d j := by
        have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ j)
        linarith
      -- `0 ≤ ∑_{i ≠ j} (d_i / √q_i - (-d_j / (1 - q_j)) * √q_i)^2` expanded directly (zero √ needed!):
      set c := -d j / (1 - q j)
      have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase j, (d i - c * q i) ^ 2 / q i :=
        Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hq i).le)
      have hexp : ∑ i ∈ Finset.univ.erase j, (d i - c * q i) ^ 2 / q i =
          (∑ i ∈ Finset.univ.erase j, d i ^ 2 / q i) - 2 * c * (∑ i ∈ Finset.univ.erase j, d i) +
          c ^ 2 * (∑ i ∈ Finset.univ.erase j, q i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        have hqi : q i ≠ 0 := (hq i).ne'
        field_simp; ring
      rw [hexp, hsum_d, hsum_q] at hnn
      have hsimp : -2 * c * -d j + c ^ 2 * (1 - q j) = -(d j ^ 2 / (1 - q j)) := by
        simp only [c]; field_simp [hj_1m.ne']; ring
      linarith
    -- For every `i ≠ j`, `q_i + q_j ≤ 1` implies `1 / (1 - q_i) ≤ (1 - q_j) / (q_j * q_i)`!
    have hpt : ∀ i ∈ Finset.univ.erase j,
        d i ^ 2 / (1 - q i) ≤ ((1 - q j) / q j) * (d i ^ 2 / q i) := by
      intro i hi
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      have hqij : q i + q j ≤ 1 := by
        have hsub : ({i, j} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => (hq k).le)
        rw [Finset.sum_pair hij] at hle
        linarith
      have hqi := hq i
      have h1mi : 0 < 1 - q i := by linarith [hq_lt1 i]
      have hfrac : 1 / (1 - q i) ≤ (1 - q j) / (q j * q i) := by
        rw [div_le_div_iff₀ h1mi (mul_pos hj_pos hqi)]
        -- `q_j * q_i ≤ (1 - q_j) * (1 - q_i) = 1 - q_i - q_j + q_i * q_j` ⟺ `q_i + q_j ≤ 1`!
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hfrac (sq_nonneg (d i))
      have hL : d i ^ 2 * (1 / (1 - q i)) = d i ^ 2 / (1 - q i) := by ring
      have hR : d i ^ 2 * ((1 - q j) / (q j * q i)) = ((1 - q j) / q j) * (d i ^ 2 / q i) := by
        field_simp [hj_pos.ne', hqi.ne']
      linarith
    have hsum_er : ∑ i ∈ Finset.univ.erase j, d i ^ 2 / (1 - q i) ≤
        ((1 - q j) / q j) * ∑ i ∈ Finset.univ.erase j, d i ^ 2 / q i := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
    -- Combine: `d_j^2 / (1 - q_j) = d_j^2 / q_j + ((2 q_j - 1) / q_j) * (d_j^2 / (1 - q_j))`!
    have hsplit_j : d j ^ 2 / (1 - q j) =
        d j ^ 2 / q j + ((2 * q j - 1) / q j) * (d j ^ 2 / (1 - q j)) := by
      field_simp [hj_pos.ne', hj_1m.ne']; ring
    have hcoeff_nn : 0 ≤ (2 * q j - 1) / q j := div_nonneg (by linarith) hj_pos.le
    have hcs_mul := mul_le_mul_of_nonneg_left hcs hcoeff_nn
    have hcoeff_sum : (2 * q j - 1) / q j + (1 - q j) / q j = 1 := by
      field_simp [hj_pos.ne']; ring
    rw [← Finset.add_sum_erase Finset.univ (fun i => d i ^ 2 / (1 - q i)) (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun i => d i ^ 2 / q i) (Finset.mem_univ j)]
    set S := ∑ i ∈ Finset.univ.erase j, d i ^ 2 / q i
    have hcomb : ((2 * q j - 1) / q j) * S + ((1 - q j) / q j) * S = S := by
      rw [← add_mul, hcoeff_sum, one_mul]
    linarith

/-- **Hessian Bound 2 (Yang–Zhang p. 6)**:
For `t > 0`, `q_i > 0`: `∑_{i=0}^3 d_i^2 / (t + q_i) ≤ ∑_{i=0}^4 d_i^2 / q_i`. -/
lemma hess_bound_2 {q d : Fin 5 → ℝ} {t : ℝ} (ht : 0 < t) (hq : ∀ i, 0 < q i) :
    ∑ i : Fin 4, d i.castSucc ^ 2 / (t + q i.castSucc) ≤ ∑ i : Fin 5, d i ^ 2 / q i := by
  rw [Fin.sum_univ_castSucc (f := fun i : Fin 5 => d i ^ 2 / q i)]
  have h4 : 0 ≤ d (Fin.last 4) ^ 2 / q (Fin.last 4) := div_nonneg (sq_nonneg _) (hq (Fin.last 4)).le
  have hsum : ∑ i : Fin 4, d i.castSucc ^ 2 / (t + q i.castSucc) ≤
      ∑ i : Fin 4, d i.castSucc ^ 2 / q i.castSucc := by
    apply Finset.sum_le_sum; intro i _
    exact div_le_div_of_nonneg_left (sq_nonneg _) (hq i.castSucc) (by linarith)
  linarith

/-- **Core Polynomial Positivity for Hessian Bound 3 (Yang–Zhang p. 6)**:
For `x0, x1, x2, x3 > 0`, with `b1, b2, b3, b4` their elementary symmetric polynomials and
`S = b1 + b2 + b3 + b4`: `(b2 + 2 b3 + 3 b4)^2 ≥ (2 b3 + 6 b4) * S`. -/
lemma elem_symm_var_bound {x0 x1 x2 x3 : ℝ} (h0 : 0 < x0) (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) :
    let b1 := x0 + x1 + x2 + x3
    let b2 := x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3
    let b3 := x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3
    let b4 := x0 * x1 * x2 * x3
    (2 * b3 + 6 * b4) * (b1 + b2 + b3 + b4) ≤ (b2 + 2 * b3 + 3 * b4) ^ 2 := by
  intro b1 b2 b3 b4
  have hdecomp : (b2 + 2 * b3 + 3 * b4) ^ 2 - (2 * b3 + 6 * b4) * (b1 + b2 + b3 + b4) =
      (b2 ^ 2 - 2 * b1 * b3) + 2 * (b2 * b3 - 3 * b1 * b4) +
      2 * b3 ^ 2 + 4 * b3 * b4 + 3 * b4 ^ 2 := by ring
  have hp1 : b2 ^ 2 - 2 * b1 * b3 =
      (x0 * x1 - x2 * x3) ^ 2 + (x0 * x2) ^ 2 + (x0 * x3) ^ 2 + (x1 * x2) ^ 2 + (x1 * x3) ^ 2 := by
    simp only [b1, b2, b3]; ring
  have hp2 : b2 * b3 - 3 * b1 * b4 =
      x0 ^ 2 * x1 ^ 2 * x2 + x0 ^ 2 * x1 ^ 2 * x3 + x0 ^ 2 * x1 * x2 ^ 2 + x0 ^ 2 * x2 ^ 2 * x3 +
      x0 ^ 2 * x1 * x3 ^ 2 + x0 ^ 2 * x2 * x3 ^ 2 + x0 * x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x2 ^ 2 * x3 +
      x0 * x1 ^ 2 * x3 ^ 2 + x1 ^ 2 * x2 * x3 ^ 2 + x0 * x2 ^ 2 * x3 ^ 2 + x1 * x2 ^ 2 * x3 ^ 2 := by
    simp only [b1, b2, b3, b4]; ring
  have hnn1 : 0 ≤ b2 ^ 2 - 2 * b1 * b3 := by rw [hp1]; positivity
  have hnn2 : 0 ≤ b2 * b3 - 3 * b1 * b4 := by rw [hp2]; positivity
  have hnn3 : 0 ≤ 2 * b3 ^ 2 + 4 * b3 * b4 + 3 * b4 ^ 2 := by
    have hb3 : 0 ≤ b3 := by simp only [b3]; positivity
    have hb4 : 0 ≤ b4 := by simp only [b4]; positivity
    positivity
  linarith

/-- **Hessian Bound 3 (Yang–Zhang p. 6, zero matrix inversion)**:
At the minimizer `t = yzMinT q`, with `b = (1 / t) * (∑_{i=0}^3 q_i / (t + q_i) - 1 / (1 + t))`,
we have `0 < b` AND `(∑_{i=0}^3 d_i / (t + q_i))^2 / b ≤ ∑_{i=0}^4 d_i^2 / q_i`! -/
lemma hess_bound_3 {q d : Fin 5 → ℝ} {t : ℝ} (ht : 0 < t)
    (hq : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin 5, q i = 1) (hd_sum : ∑ i : Fin 5, d i = 0)
    (hroot : (t + q 0) * (t + q 1) * (t + q 2) * (t + q 3) = t ^ 3 * (t + 1)) :
    let b := (1 / t) * ((∑ i : Fin 4, q i.castSucc / (t + q i.castSucc)) - 1 / (1 + t))
    0 < b ∧ (∑ i : Fin 4, d i.castSucc / (t + q i.castSucc)) ^ 2 / b ≤ ∑ i : Fin 5, d i ^ 2 / q i := by
  intro b
  set x0 := q 0 / t
  set x1 := q 1 / t
  set x2 := q 2 / t
  set x3 := q 3 / t
  have hx0 : 0 < x0 := div_pos (hq 0) ht
  have hx1 : 0 < x1 := div_pos (hq 1) ht
  have hx2 : 0 < x2 := div_pos (hq 2) ht
  have hx3 : 0 < x3 := div_pos (hq 3) ht
  set b1 := x0 + x1 + x2 + x3
  set b2 := x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3
  set b3 := x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3
  set b4 := x0 * x1 * x2 * x3
  set S := b1 + b2 + b3 + b4
  have hS_pos : 0 < S := by simp only [S, b1, b2, b3, b4]; positivity
  -- Root identity in `x_i`: `1 + S = (1 + x0)(1 + x1)(1 + x2)(1 + x3) = 1 + 1/t`, so `S = 1/t`!
  have hprod_x : (1 + x0) * (1 + x1) * (1 + x2) * (1 + x3) = 1 + S := by
    simp only [S, b1, b2, b3, b4]; ring
  have hS_eq : S = 1 / t := by
    have hdiv : (1 + x0) * (1 + x1) * (1 + x2) * (1 + x3) = 1 + 1 / t := by
      have hL : (1 + x0) * (1 + x1) * (1 + x2) * (1 + x3) =
          (t + q 0) * (t + q 1) * (t + q 2) * (t + q 3) / t ^ 4 := by
        simp only [x0, x1, x2, x3]; field_simp [ht.ne']
      rw [hL, hroot]; field_simp [ht.ne']
    linarith
  have ht_eq : t = 1 / S := by rw [hS_eq, one_div_one_div]
  set p : Fin 4 → ℝ := fun i => q i.castSucc / (t + q i.castSucc)
  have hp_eq : p 0 = x0 / (1 + x0) ∧ p 1 = x1 / (1 + x1) ∧
      p 2 = x2 / (1 + x2) ∧ p 3 = x3 / (1 + x3) := by
    have ht0 : t + q 0 ≠ 0 := by linarith [hq 0]
    have ht1 : t + q 1 ≠ 0 := by linarith [hq 1]
    have ht2 : t + q 2 ≠ 0 := by linarith [hq 2]
    have ht3 : t + q 3 ≠ 0 := by linarith [hq 3]
    have h10 : 1 + x0 ≠ 0 := by linarith
    have h11 : 1 + x1 ≠ 0 := by linarith
    have h12 : 1 + x2 ≠ 0 := by linarith
    have h13 : 1 + x3 ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · change q 0 / (t + q 0) = x0 / (1 + x0); simp only [x0]; field_simp [ht.ne', ht0]
    · change q 1 / (t + q 1) = x1 / (1 + x1); simp only [x1]; field_simp [ht.ne', ht1]
    · change q 2 / (t + q 2) = x2 / (1 + x2); simp only [x2]; field_simp [ht.ne', ht2]
    · change q 3 / (t + q 3) = x3 / (1 + x3); simp only [x3]; field_simp [ht.ne', ht3]
  have hsum_p : (∑ i : Fin 4, p i) = (b1 + 2 * b2 + 3 * b3 + 4 * b4) / (1 + S) := by
    rw [Fin.sum_univ_four, hp_eq.1, hp_eq.2.1, hp_eq.2.2.1, hp_eq.2.2.2]
    rw [← hprod_x]
    have h10 : 1 + x0 ≠ 0 := by linarith
    have h11 : 1 + x1 ≠ 0 := by linarith
    have h12 : 1 + x2 ≠ 0 := by linarith
    have h13 : 1 + x3 ≠ 0 := by linarith
    field_simp
    simp only [b1, b2, b3, b4]; ring
  -- Positivity of `b`: `∑ p_i - 1/(1 + t) = (b2 + 2 b3 + 3 b4) / (1 + S) > 0`!
  have h1pt : 1 / (1 + t) = S / (1 + S) := by
    have h1S : 1 + S ≠ 0 := by linarith
    have h1t : 1 + 1 / S ≠ 0 := by positivity
    rw [ht_eq]; field_simp [hS_pos.ne', h1S, h1t]; ring
  have hb_val : b = S * ((b2 + 2 * b3 + 3 * b4) / (1 + S)) := by
    have hsum_eq : ∑ i : Fin 4, q i.castSucc / (t + q i.castSucc) = ∑ i : Fin 4, p i := rfl
    have hsub : (b1 + 2 * b2 + 3 * b3 + 4 * b4) / (1 + S) - S / (1 + S) =
        (b2 + 2 * b3 + 3 * b4) / (1 + S) := by
      rw [← sub_div]; simp only [S]; ring
    simp only [b]
    rw [← hS_eq, hsum_eq, hsum_p, h1pt, hsub]
  have hb_pos : 0 < b := by
    rw [hb_val]
    have hb234 : 0 < b2 + 2 * b3 + 3 * b4 := by simp only [b2, b3, b4]; positivity
    positivity
  refine ⟨hb_pos, ?_⟩
  -- Shifted Cauchy–Schwarz (`a_i = 1 / (t + q_i)` for `i < 4`, `a_4 = 0`, shift `c = ∑ p_i`):
  set a5 : Fin 5 → ℝ := Fin.snoc (fun i : Fin 4 => (t + q i.castSucc)⁻¹) 0
  set c : ℝ := ∑ i : Fin 4, p i
  have hshift_eq : ∑ i : Fin 4, d i.castSucc / (t + q i.castSucc) =
      ∑ i : Fin 5, (a5 i - c) * d i := by
    have h1 : ∑ i : Fin 5, (a5 i - c) * d i = (∑ i : Fin 5, a5 i * d i) - c * (∑ i : Fin 5, d i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, hd_sum, mul_zero, sub_zero, Fin.sum_univ_castSucc (f := fun i : Fin 5 => a5 i * d i)]
    simp only [a5, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
    apply Finset.sum_congr rfl; intro i _; ring
  have hcs : (∑ i : Fin 5, (a5 i - c) * d i) ^ 2 ≤
      (∑ i : Fin 5, q i * (a5 i - c) ^ 2) * (∑ i : Fin 5, d i ^ 2 / q i) := by
    set V := ∑ i : Fin 5, q i * (a5 i - c) ^ 2
    by_cases hV : V = 0
    · have hall0 : ∀ i : Fin 5, a5 i - c = 0 := by
        intro i
        have hterm_le : q i * (a5 i - c) ^ 2 ≤ V :=
          Finset.single_le_sum (f := fun j => q j * (a5 j - c) ^ 2)
            (fun j _ => mul_nonneg (hq j).le (sq_nonneg (a5 j - c))) (Finset.mem_univ i)
        have hsq0 : (a5 i - c) ^ 2 = 0 := by nlinarith only [hq i, sq_nonneg (a5 i - c), hterm_le, hV]
        exact sq_eq_zero_iff.mp hsq0
      have hL0 : ∑ i : Fin 5, (a5 i - c) * d i = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [hall0 i, zero_mul])
      rw [hL0, zero_pow (by decide), hV, zero_mul]
    · have hV_pos : 0 < V := lt_of_le_of_ne
        (Finset.sum_nonneg (fun i _ => mul_nonneg (hq i).le (sq_nonneg _))) (Ne.symm hV)
      set α := (∑ i : Fin 5, (a5 i - c) * d i) / V
      have hnn : 0 ≤ ∑ i : Fin 5, (d i - α * q i * (a5 i - c)) ^ 2 / q i :=
        Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hq i).le)
      have hexp : ∑ i : Fin 5, (d i - α * q i * (a5 i - c)) ^ 2 / q i =
          (∑ i : Fin 5, d i ^ 2 / q i) - 2 * α * (∑ i : Fin 5, (a5 i - c) * d i) + α ^ 2 * V := by
        simp only [V]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        have hqi : q i ≠ 0 := (hq i).ne'
        field_simp; ring
      rw [hexp] at hnn
      have hsimp : -2 * α * (∑ i : Fin 5, (a5 i - c) * d i) + α ^ 2 * V =
          -((∑ i : Fin 5, (a5 i - c) * d i) ^ 2 / V) := by
        simp only [α]; field_simp [hV_pos.ne']; ring
      have hdiv : (∑ i : Fin 5, (a5 i - c) * d i) ^ 2 / V ≤ ∑ i : Fin 5, d i ^ 2 / q i := by linarith
      exact mul_comm (∑ i : Fin 5, d i ^ 2 / q i) V ▸ (div_le_iff₀ hV_pos).mp hdiv
  -- Show `∑ q_i (a5_i - c)^2 ≤ b`!
  have hvar_eq : ∑ i : Fin 5, q i * (a5 i - c) ^ 2 =
      (1 / t) * (∑ i : Fin 4, p i * (1 - p i)) - c ^ 2 := by
    have h1 : ∑ i : Fin 5, q i * (a5 i - c) ^ 2 =
        (∑ i : Fin 5, q i * a5 i ^ 2) - 2 * c * (∑ i : Fin 5, q i * a5 i) + c ^ 2 * (∑ i : Fin 5, q i) := by
      rw [show 2 * c * (∑ i : Fin 5, q i * a5 i) = ∑ i : Fin 5, 2 * c * (q i * a5 i) from Finset.mul_sum _ _ _,
        show c ^ 2 * (∑ i : Fin 5, q i) = ∑ i : Fin 5, c ^ 2 * q i from Finset.mul_sum _ _ _,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, hq_sum, mul_one]
    have hqa : ∑ i : Fin 5, q i * a5 i = c := by
      rw [Fin.sum_univ_castSucc]
      simp only [a5, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero, c, p]
      apply Finset.sum_congr rfl; intro i _; ring
    have hqa2 : ∑ i : Fin 5, q i * a5 i ^ 2 = (1 / t) * ∑ i : Fin 4, p i * (1 - p i) := by
      rw [Fin.sum_univ_castSucc, Finset.mul_sum]
      simp only [a5, Fin.snoc_castSucc, Fin.snoc_last, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      apply Finset.sum_congr rfl; intro i _
      have hqi := hq i.castSucc
      simp only [p]
      field_simp [ht.ne', show t + q i.castSucc ≠ 0 by linarith]
      ring
    rw [hqa, hqa2]; ring
  have hvar_le_b : ∑ i : Fin 5, q i * (a5 i - c) ^ 2 ≤ b := by
    rw [hvar_eq]
    -- Equivalent to `∑ p_i^2 + t * c^2 ≥ 1 / (1 + t)`!
    suffices hkey : 1 / (1 + t) ≤ (∑ i : Fin 4, p i ^ 2) + t * c ^ 2 by
      have hb_exp : b = (1 / t) * (∑ i : Fin 4, p i) - (1 / t) * (1 / (1 + t)) := by
        simp only [b, p]; ring
      have hpp : ∑ i : Fin 4, p i * (1 - p i) = (∑ i : Fin 4, p i) - ∑ i : Fin 4, p i ^ 2 := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hpp, hb_exp]
      have hmul := mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ 1 / t)
      have htc : (1 / t) * (t * c ^ 2) = c ^ 2 := by field_simp [ht.ne']
      linarith
    -- Compute `∑ p_i^2 = c^2 - 2 (b2 + 3 b3 + 6 b4) / (1 + S)`!
    have hpair_p :
        p 0 * p 1 + p 0 * p 2 + p 0 * p 3 + p 1 * p 2 + p 1 * p 3 + p 2 * p 3 =
        (b2 + 3 * b3 + 6 * b4) / (1 + S) := by
      rw [hp_eq.1, hp_eq.2.1, hp_eq.2.2.1, hp_eq.2.2.2, ← hprod_x]
      have h10 : 1 + x0 ≠ 0 := by linarith
      have h11 : 1 + x1 ≠ 0 := by linarith
      have h12 : 1 + x2 ≠ 0 := by linarith
      have h13 : 1 + x3 ≠ 0 := by linarith
      field_simp
      simp only [b2, b3, b4]; ring
    have hsum_p2 : ∑ i : Fin 4, p i ^ 2 = c ^ 2 - 2 * ((b2 + 3 * b3 + 6 * b4) / (1 + S)) := by
      have hc4 : c = p 0 + p 1 + p 2 + p 3 := Fin.sum_univ_four p
      rw [Fin.sum_univ_four (fun i => p i ^ 2), hc4, ← hpair_p]; ring
    have hpoly := elem_symm_var_bound hx0 hx1 hx2 hx3
    have hident : S ^ 2 * (1 + t) * ((∑ i : Fin 4, p i ^ 2) + t * c ^ 2 - 1 / (1 + t)) =
        (b2 + 2 * b3 + 3 * b4) ^ 2 - (2 * b3 + 6 * b4) * S := by
      rw [hsum_p2, h1pt]
      have hc_eq : c = (b1 + 2 * b2 + 3 * b3 + 4 * b4) / (1 + S) := hsum_p
      rw [hc_eq, ht_eq]
      have h1S : 1 + S ≠ 0 := by linarith
      field_simp [hS_pos.ne', h1S]
      simp only [S]; ring
    have hpos_fac : 0 < S ^ 2 * (1 + t) := by positivity
    have hnn_diff : 0 ≤ (∑ i : Fin 4, p i ^ 2) + t * c ^ 2 - 1 / (1 + t) := by
      have : 0 ≤ S ^ 2 * (1 + t) * ((∑ i : Fin 4, p i ^ 2) + t * c ^ 2 - 1 / (1 + t)) := by
        rw [hident]; linarith
      exact nonneg_of_mul_nonneg_right this hpos_fac
    linarith
  rw [hshift_eq, div_le_iff₀ hb_pos]
  calc
    (∑ i : Fin 5, (a5 i - c) * d i) ^ 2
        ≤ (∑ i : Fin 5, q i * (a5 i - c) ^ 2) * (∑ i : Fin 5, d i ^ 2 / q i) := hcs
    _ ≤ b * (∑ i : Fin 5, d i ^ 2 / q i) :=
      mul_le_mul_of_nonneg_right hvar_le_b
        (Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hq i).le))
    _ = (∑ i : Fin 5, d i ^ 2 / q i) * b := mul_comm _ _

/-! ### Section 5: Smoothness of `t(s) = yzMinT (q(s))` along a Ray & Convexity Proof of Lemma 3 -/

/-- Continuity of `u ↦ yzMinT (ξ + u • d)` at an interior point `s`. -/
private lemma yzMinT_ray_cont {ξ d : Fin 5 → ℝ} (hd_sum : ∑ i : Fin 5, d i = 0)
    (hξ_sum : ∑ i : Fin 5, ξ i = 1) {s : ℝ} (hs_pos : ∀ i : Fin 5, 0 < ξ i + s * d i)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hpos_dom : ∀ u : ℝ, |u - s| < δ₀ → ∀ i : Fin 5, 0 < ξ i + u * d i) :
    ∀ ε > 0, ∃ δ > 0, ∀ u, |u - s| < δ → |yzMinT (fun i => ξ i + u * d i) - yzMinT (fun i => ξ i + s * d i)| < ε := by
  set q : ℝ → Fin 5 → ℝ := fun u i => ξ i + u * d i
  set t : ℝ → ℝ := fun u => yzMinT (q u)
  set ts := t s
  set qs := q s
  have hq_sum : ∀ u : ℝ, ∑ i : Fin 5, q u i = 1 := by
    intro u; simp only [q]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hξ_sum, hd_sum, mul_zero, add_zero]
  have hts_spec := yzMinT_spec hs_pos (hq_sum s)
  have hts_pos : 0 < ts := hts_spec.1
  set P : ℝ → ℝ → ℝ := fun τ u =>
    q u 4 * τ ^ 3 - elem2 (q u) * τ ^ 2 - elem3 (q u) * τ - elem4 (q u)
  have hP_eq : ∀ τ u, P τ u =
      τ ^ 3 * (τ + 1) - (τ + q u 0) * (τ + q u 1) * (τ + q u 2) * (τ + q u 3) := by
    intro τ u; simp only [P]; linarith [prod_sub_cubic (hq_sum u) τ]
  have hP_zero : ∀ u, |u - s| < δ₀ → P (t u) u = 0 := by
    intro u hu; rw [hP_eq, (yzMinT_spec (hpos_dom u hu) (hq_sum u)).2, sub_self]
  intro ε hε
  set η := min ε (ts / 2)
  have hη_pos : 0 < η := lt_min hε (by linarith)
  set t_lo := ts - η
  set t_hi := ts + η
  have htlo_pos : 0 < t_lo := by have : η ≤ ts / 2 := min_le_right _ _; linarith
  have hthi_pos : 0 < t_hi := by linarith
  have hP_lo : P t_lo s < 0 := by
    have hcr := cubicRHS_strictAnti hs_pos htlo_pos (show t_lo < ts by linarith)
    have hroot_cr : cubicRHS qs ts = qs 4 := by
      have h0 : P ts s = 0 := hP_zero s (by simpa using hδ₀)
      simp only [P] at h0; unfold cubicRHS; field_simp [hts_pos.ne']; linarith
    rw [hroot_cr] at hcr; unfold cubicRHS at hcr
    have hm := mul_lt_mul_of_pos_right hcr (pow_pos htlo_pos 3)
    have hL : (elem2 qs / t_lo + elem3 qs / t_lo ^ 2 + elem4 qs / t_lo ^ 3) * t_lo ^ 3 =
        elem2 qs * t_lo ^ 2 + elem3 qs * t_lo + elem4 qs := by field_simp [htlo_pos.ne']
    simp only [P, qs] at *; linarith
  have hP_hi : 0 < P t_hi s := by
    have hcr := cubicRHS_strictAnti hs_pos hts_pos (show ts < t_hi by linarith)
    have hroot_cr : cubicRHS qs ts = qs 4 := by
      have h0 : P ts s = 0 := hP_zero s (by simpa using hδ₀)
      simp only [P] at h0; unfold cubicRHS; field_simp [hts_pos.ne']; linarith
    rw [hroot_cr] at hcr; unfold cubicRHS at hcr
    have hm := mul_lt_mul_of_pos_right hcr (pow_pos hthi_pos 3)
    have hL : (elem2 qs / t_hi + elem3 qs / t_hi ^ 2 + elem4 qs / t_hi ^ 3) * t_hi ^ 3 =
        elem2 qs * t_hi ^ 2 + elem3 qs * t_hi + elem4 qs := by field_simp [hthi_pos.ne']
    simp only [P, qs] at *; linarith
  have hP_cont : ∀ τ : ℝ, ContinuousAt (fun u => P τ u) s := by
    intro τ
    have hfun : (fun u => P τ u) = fun u =>
        τ ^ 3 * (τ + 1) - (τ + (ξ 0 + u * d 0)) * (τ + (ξ 1 + u * d 1)) *
          (τ + (ξ 2 + u * d 2)) * (τ + (ξ 3 + u * d 3)) := by
      funext u; exact hP_eq τ u
    rw [hfun]
    have hlin : ∀ i : Fin 5, ContinuousAt (fun u => τ + (ξ i + u * d i)) s := fun i =>
      continuousAt_const.add (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
    exact continuousAt_const.sub (((hlin 0).mul (hlin 1)).mul (hlin 2) |>.mul (hlin 3))
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp (hP_cont t_lo) (-P t_lo s) (by linarith)
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp (hP_cont t_hi) (P t_hi s) hP_hi
  refine ⟨min δ₀ (min δ1 δ2), lt_min hδ₀ (lt_min hδ1 hδ2), fun u hu => ?_⟩
  have hu0 : |u - s| < δ₀ := lt_of_lt_of_le hu (min_le_left _ _)
  have hu1 : |u - s| < δ1 := lt_of_lt_of_le hu (le_trans (min_le_right _ _) (min_le_left _ _))
  have hu2 : |u - s| < δ2 := lt_of_lt_of_le hu (le_trans (min_le_right _ _) (min_le_right _ _))
  have hPlo_u : P t_lo u < 0 := by
    have := h1 (by simpa [Real.dist_eq] using hu1)
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
  have hPhi_u : 0 < P t_hi u := by
    have := h2 (by simpa [Real.dist_eq] using hu2)
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
  have htu_pos : 0 < t u := (yzMinT_spec (hpos_dom u hu0) (hq_sum u)).1
  have htu_cr : cubicRHS (q u) (t u) = q u 4 := by
    have h0 := hP_zero u hu0
    simp only [P] at h0; unfold cubicRHS; field_simp [htu_pos.ne']; linarith
  have hcr_lo : q u 4 < cubicRHS (q u) t_lo := by
    simp only [P] at hPlo_u; unfold cubicRHS
    have hdiv := div_lt_div_of_pos_right (show q u 4 * t_lo ^ 3 < elem2 (q u) * t_lo ^ 2 + elem3 (q u) * t_lo + elem4 (q u) by linarith) (pow_pos htlo_pos 3)
    have hL : q u 4 * t_lo ^ 3 / t_lo ^ 3 = q u 4 := mul_div_cancel_right₀ _ (pow_pos htlo_pos 3).ne'
    have hR : (elem2 (q u) * t_lo ^ 2 + elem3 (q u) * t_lo + elem4 (q u)) / t_lo ^ 3 =
        elem2 (q u) / t_lo + elem3 (q u) / t_lo ^ 2 + elem4 (q u) / t_lo ^ 3 := by field_simp [htlo_pos.ne']
    linarith
  have hcr_hi : cubicRHS (q u) t_hi < q u 4 := by
    simp only [P] at hPhi_u; unfold cubicRHS
    have hdiv := div_lt_div_of_pos_right (show elem2 (q u) * t_hi ^ 2 + elem3 (q u) * t_hi + elem4 (q u) < q u 4 * t_hi ^ 3 by linarith) (pow_pos hthi_pos 3)
    have hR : q u 4 * t_hi ^ 3 / t_hi ^ 3 = q u 4 := mul_div_cancel_right₀ _ (pow_pos hthi_pos 3).ne'
    have hL : (elem2 (q u) * t_hi ^ 2 + elem3 (q u) * t_hi + elem4 (q u)) / t_hi ^ 3 =
        elem2 (q u) / t_hi + elem3 (q u) / t_hi ^ 2 + elem4 (q u) / t_hi ^ 3 := by field_simp [hthi_pos.ne']
    linarith
  have hgt_lo : t_lo < t u := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hcr_lo; linarith
    · have := cubicRHS_strictAnti (hpos_dom u hu0) htu_pos hlt; linarith
  have hlt_hi : t u < t_hi := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq] at hcr_hi; linarith
    · have := cubicRHS_strictAnti (hpos_dom u hu0) hthi_pos hlt; linarith
  have hη_le : η ≤ ε := min_le_left _ _
  rw [abs_lt]; constructor <;> linarith

/-- Along an interior ray `q(s) = ξ + s • d`, `t(s) = yzMinT (q(s))` satisfies the exact envelope derivative
`t'(s) = (∑_{i=0}^3 d_i / (t(s) + q_i(s))) / b(s)`. -/
lemma isDeriv_ray_minT {ξ d : Fin 5 → ℝ} (hd_sum : ∑ i : Fin 5, d i = 0)
    (hξ_sum : ∑ i : Fin 5, ξ i = 1) {s : ℝ}
    (hs_pos : ∀ i : Fin 5, 0 < ξ i + s * d i) :
    let q : ℝ → Fin 5 → ℝ := fun u i => ξ i + u * d i
    let t : ℝ → ℝ := fun u => yzMinT (q u)
    let ts := t s
    let qs := q s
    let b := (1 / ts) * ((∑ i : Fin 4, qs i.castSucc / (ts + qs i.castSucc)) - 1 / (1 + ts))
    IsDeriv t ((∑ i : Fin 4, d i.castSucc / (ts + qs i.castSucc)) / b) s := by
  intro q t ts qs b
  have hq_sum : ∀ u : ℝ, ∑ i : Fin 5, q u i = 1 := by
    intro u
    simp only [q]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hξ_sum, hd_sum, mul_zero, add_zero]
  have hts_spec := yzMinT_spec hs_pos (hq_sum s)
  have hts_pos : 0 < ts := hts_spec.1
  have hroot_s : (ts + qs 0) * (ts + qs 1) * (ts + qs 2) * (ts + qs 3) = ts ^ 3 * (ts + 1) :=
    hts_spec.2
  -- Find an open neighborhood `|u - s| < δ_dom` where every `q u i > 0`!
  have hdom : ∃ δ₀ > 0, ∀ u : ℝ, |u - s| < δ₀ → ∀ i : Fin 5, 0 < q u i := by
    set m := min (min (qs 0) (qs 1)) (min (qs 2) (min (qs 3) (qs 4)))
    have hm_pos : 0 < m := by
      have := hs_pos 0; have := hs_pos 1; have := hs_pos 2; have := hs_pos 3; have := hs_pos 4
      simp only [m, qs]; positivity
    set D := |d 0| + |d 1| + |d 2| + |d 3| + |d 4| + 1
    have hD_pos : 0 < D := by positivity
    refine ⟨m / (2 * D), by positivity, fun u hu i => ?_⟩
    have hmi : m ≤ qs i := by
      fin_cases i
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hdi : |d i| ≤ D := by
      have h0 := abs_nonneg (d 0); have h1 := abs_nonneg (d 1); have h2 := abs_nonneg (d 2)
      have h3 := abs_nonneg (d 3); have h4 := abs_nonneg (d 4)
      fin_cases i
      · change |d 0| ≤ D; simp only [D]; linarith
      · change |d 1| ≤ D; simp only [D]; linarith
      · change |d 2| ≤ D; simp only [D]; linarith
      · change |d 3| ≤ D; simp only [D]; linarith
      · change |d 4| ≤ D; simp only [D]; linarith
    have hdiff : q u i - qs i = (u - s) * d i := by simp only [q, qs]; ring
    have hbd : |(u - s) * d i| < m / 2 := by
      rw [abs_mul]
      calc
        |u - s| * |d i| ≤ |u - s| * D := mul_le_mul_of_nonneg_left hdi (abs_nonneg _)
        _ < (m / (2 * D)) * D := mul_lt_mul_of_pos_right hu hD_pos
        _ = m / 2 := by field_simp [hD_pos.ne']
    have := (abs_lt.mp hbd).1
    linarith
  obtain ⟨δ₀, hδ₀, hpos_dom⟩ := hdom
  -- Polynomial `P(τ, u) = τ^3 (τ + 1) - ∏_{i=0}^3 (τ + q u i)` vanishes identically at `τ = t u`!
  set P : ℝ → ℝ → ℝ := fun τ u =>
    q u 4 * τ ^ 3 - elem2 (q u) * τ ^ 2 - elem3 (q u) * τ - elem4 (q u)
  have hP_eq : ∀ τ u, P τ u =
      τ ^ 3 * (τ + 1) - (τ + q u 0) * (τ + q u 1) * (τ + q u 2) * (τ + q u 3) := by
    intro τ u; simp only [P]; linarith [prod_sub_cubic (hq_sum u) τ]
  have hP_zero : ∀ u, |u - s| < δ₀ → P (t u) u = 0 := by
    intro u hu
    rw [hP_eq, (yzMinT_spec (hpos_dom u hu) (hq_sum u)).2, sub_self]
  -- Continuity of `t` at `s` via `yzMinT_ray_cont`:
  have ht_cont : ∀ ε > 0, ∃ δ > 0, ∀ u, |u - s| < δ → |t u - ts| < ε :=
    yzMinT_ray_cont hd_sum hξ_sum hs_pos hδ₀ hpos_dom
  -- Exact polynomial factorization `P(t u, u) - P(ts, u) = (t u - ts) * A(t u, ts, u)`!
  set A : ℝ → ℝ → ℝ := fun τ u =>
    q u 4 * (τ ^ 2 + τ * ts + ts ^ 2) - elem2 (q u) * (τ + ts) - elem3 (q u)
  have hfac : ∀ τ u, P τ u - P ts u = (τ - ts) * A τ u := by
    intro τ u; simp only [P, A]; ring
  -- Limit values `A(ts, s) = ts^3 * (ts + 1) * b > 0` and `(P(ts, u) - P(ts, s)) / (u - s) → -ts^3 * (ts + 1) * ⟨a, d⟩`!
  have hA_val : A ts s = ts ^ 3 * (ts + 1) * b := by
    have hP0 : P ts s = 0 := hP_zero s (by simpa using hδ₀)
    have hprod_d : 3 * qs 4 * ts ^ 2 - 2 * elem2 qs * ts - elem3 qs =
        ts ^ 3 * (ts + 1) * ((1 / ts) * ((∑ i : Fin 4, qs i.castSucc / (ts + qs i.castSucc)) - 1 / (1 + ts))) := by
      have h1 : 3 * qs 4 * ts ^ 2 - 2 * elem2 qs * ts - elem3 qs =
          4 * ts ^ 3 + 3 * ts ^ 2 -
          ((ts + qs 1) * (ts + qs 2) * (ts + qs 3) +
           (ts + qs 0) * (ts + qs 2) * (ts + qs 3) +
           (ts + qs 0) * (ts + qs 1) * (ts + qs 3) +
           (ts + qs 0) * (ts + qs 1) * (ts + qs 2)) := by
        have hqs_sum := hq_sum s
        rw [Fin.sum_univ_five] at hqs_sum
        unfold elem2 elem3
        linear_combination (3 * ts ^ 2) * hqs_sum
      rw [h1, Fin.sum_univ_four]
      change 4 * ts ^ 3 + 3 * ts ^ 2 -
          ((ts + qs 1) * (ts + qs 2) * (ts + qs 3) +
           (ts + qs 0) * (ts + qs 2) * (ts + qs 3) +
           (ts + qs 0) * (ts + qs 1) * (ts + qs 3) +
           (ts + qs 0) * (ts + qs 1) * (ts + qs 2)) =
        ts ^ 3 * (ts + 1) * ((1 / ts) *
          (qs 0 / (ts + qs 0) + qs 1 / (ts + qs 1) + qs 2 / (ts + qs 2) + qs 3 / (ts + qs 3) - 1 / (1 + ts)))
      have hd0 : ts + qs 0 ≠ 0 := by linarith [hs_pos 0]
      have hd1 : ts + qs 1 ≠ 0 := by linarith [hs_pos 1]
      have hd2 : ts + qs 2 ≠ 0 := by linarith [hs_pos 2]
      have hd3 : ts + qs 3 ≠ 0 := by linarith [hs_pos 3]
      have h1t : 1 + ts ≠ 0 := by linarith
      have hsplit : ts ^ 3 * (ts + 1) * ((1 / ts) *
          (qs 0 / (ts + qs 0) + qs 1 / (ts + qs 1) + qs 2 / (ts + qs 2) + qs 3 / (ts + qs 3) - 1 / (1 + ts))) =
          (ts ^ 3 * (ts + 1)) * (1 / ts) * (qs 0 / (ts + qs 0) + qs 1 / (ts + qs 1) + qs 2 / (ts + qs 2) + qs 3 / (ts + qs 3)) -
          ts ^ 2 := by field_simp [hts_pos.ne', h1t]; ring
      rw [hsplit, ← hroot_s]
      have hcancel : (ts + qs 0) * (ts + qs 1) * (ts + qs 2) * (ts + qs 3) * (1 / ts) *
          (qs 0 / (ts + qs 0) + qs 1 / (ts + qs 1) + qs 2 / (ts + qs 2) + qs 3 / (ts + qs 3)) =
          (qs 0 * ((ts + qs 1) * (ts + qs 2) * (ts + qs 3)) +
           qs 1 * ((ts + qs 0) * (ts + qs 2) * (ts + qs 3)) +
           qs 2 * ((ts + qs 0) * (ts + qs 1) * (ts + qs 3)) +
           qs 3 * ((ts + qs 0) * (ts + qs 1) * (ts + qs 2))) / ts := by
        field_simp [hts_pos.ne', hd0, hd1, hd2, hd3]
      rw [hcancel]
      field_simp [hts_pos.ne']
      linear_combination -4 * hroot_s
    simp only [A, b, qs] at *
    linarith
  have hb_pos : 0 < b := (hess_bound_3 hts_pos hs_pos (hq_sum s) hd_sum hroot_s).1
  have hA_pos : 0 < A ts s := by rw [hA_val]; positivity
  -- Derivative of `u ↦ P(ts, u)` at `s` is `-ts^3 * (ts + 1) * ∑ d_i / (ts + qs_i)`!
  set N' := -(ts ^ 3 * (ts + 1) * ∑ i : Fin 4, d i.castSucc / (ts + qs i.castSucc))
  have hP_deriv : IsDeriv (fun u => P ts u) N' s := by
    have hfun : (fun u => P ts u) = fun u =>
        ts ^ 3 * (ts + 1) - (ts + (ξ 0 + u * d 0)) * (ts + (ξ 1 + u * d 1)) *
          (ts + (ξ 2 + u * d 2)) * (ts + (ξ 3 + u * d 3)) := by
      funext u; exact hP_eq ts u
    rw [hfun]
    have hd_lin : ∀ i : Fin 5, IsDeriv (fun u => ts + (ξ i + u * d i)) (d i) s := by
      intro i
      have := isDeriv_add (isDeriv_const ts s)
        (isDeriv_add (isDeriv_const (ξ i) s)
          (by simpa [mul_comm] using isDeriv_const_mul (d i) (isDeriv_id s)))
      simpa using this
    have h01 := isDeriv_mul (hd_lin 0) (hd_lin 1)
    have h012 := isDeriv_mul h01 (hd_lin 2)
    have h0123 := isDeriv_mul h012 (hd_lin 3)
    have hsub := isDeriv_sub (isDeriv_const (ts ^ 3 * (ts + 1)) s) h0123
    have hval : 0 -
        (((d 0 * (ts + qs 1) + (ts + qs 0) * d 1) * (ts + qs 2) +
          (ts + qs 0) * (ts + qs 1) * d 2) * (ts + qs 3) +
        (ts + qs 0) * (ts + qs 1) * (ts + qs 2) * d 3) = N' := by
      simp only [N']
      rw [Fin.sum_univ_four]
      change 0 - (((d 0 * (ts + qs 1) + (ts + qs 0) * d 1) * (ts + qs 2) +
          (ts + qs 0) * (ts + qs 1) * d 2) * (ts + qs 3) +
        (ts + qs 0) * (ts + qs 1) * (ts + qs 2) * d 3) =
        -(ts ^ 3 * (ts + 1) * (d 0 / (ts + qs 0) + d 1 / (ts + qs 1) + d 2 / (ts + qs 2) + d 3 / (ts + qs 3)))
      rw [← hroot_s]
      have hd0 : ts + qs 0 ≠ 0 := by linarith [hs_pos 0]
      have hd1 : ts + qs 1 ≠ 0 := by linarith [hs_pos 1]
      have hd2 : ts + qs 2 ≠ 0 := by linarith [hs_pos 2]
      have hd3 : ts + qs 3 ≠ 0 := by linarith [hs_pos 3]
      field_simp; ring
    have hval' : 0 -
        (((d 0 * (ts + (ξ 1 + s * d 1)) + (ts + (ξ 0 + s * d 0)) * d 1) *
            (ts + (ξ 2 + s * d 2)) +
          (ts + (ξ 0 + s * d 0)) * (ts + (ξ 1 + s * d 1)) * d 2) *
          (ts + (ξ 3 + s * d 3)) +
        (ts + (ξ 0 + s * d 0)) * (ts + (ξ 1 + s * d 1)) * (ts + (ξ 2 + s * d 2)) * d 3) = N' := hval
    rwa [hval'] at hsub
  -- Combine: for `|u - s| < δ₀`, `(t u - ts) / (u - s) = -((P ts u - P ts s) / (u - s)) / A (t u) u`!
  have hA_cont : ∀ ε > 0, ∃ δ > 0, ∀ u, |u - s| < δ → |A (t u) u - A ts s| < ε := by
    intro ε hε
    have hcont_pair : ContinuousAt (fun p : ℝ × ℝ => A p.1 p.2) (ts, s) := by
      have hq_c : ∀ i : Fin 5, ContinuousAt (fun p : ℝ × ℝ => q p.2 i) (ts, s) := fun i =>
        continuousAt_const.add (continuousAt_snd.mul continuousAt_const)
      have he2_c : ContinuousAt (fun p : ℝ × ℝ => elem2 (q p.2)) (ts, s) := by
        unfold elem2
        exact ((((((hq_c 0).mul (hq_c 1)).add ((hq_c 0).mul (hq_c 2))).add ((hq_c 0).mul (hq_c 3))).add
          ((hq_c 1).mul (hq_c 2))).add ((hq_c 1).mul (hq_c 3))).add ((hq_c 2).mul (hq_c 3))
      have he3_c : ContinuousAt (fun p : ℝ × ℝ => elem3 (q p.2)) (ts, s) := by
        unfold elem3
        exact (((((hq_c 0).mul (hq_c 1)).mul (hq_c 2)).add (((hq_c 0).mul (hq_c 1)).mul (hq_c 3))).add
          (((hq_c 0).mul (hq_c 2)).mul (hq_c 3))).add (((hq_c 1).mul (hq_c 2)).mul (hq_c 3))
      have ht2_c : ContinuousAt (fun p : ℝ × ℝ => p.1 ^ 2 + p.1 * ts + ts ^ 2) (ts, s) :=
        ((continuousAt_fst.pow 2).add (continuousAt_fst.mul continuousAt_const)).add continuousAt_const
      exact (((hq_c 4).mul ht2_c).sub (he2_c.mul (continuousAt_fst.add continuousAt_const))).sub he3_c
    obtain ⟨δp, hδp, hp⟩ := Metric.continuousAt_iff.mp hcont_pair ε hε
    obtain ⟨δt, hδt, ht_near⟩ := ht_cont δp hδp
    refine ⟨min δp δt, lt_min hδp hδt, fun u hu => ?_⟩
    have h1 : |t u - ts| < δp := ht_near u (lt_of_lt_of_le hu (min_le_right _ _))
    have h2 : |u - s| < δp := lt_of_lt_of_le hu (min_le_left _ _)
    have hdist : dist (t u, u) (ts, s) < δp := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt h1 h2
    simpa [Real.dist_eq] using hp hdist
  intro ε hε
  set L := (∑ i : Fin 4, d i.castSucc / (ts + qs i.castSucc)) / b
  have hL_eq : L = -N' / A ts s := by
    simp only [L, N', hA_val]
    have hfac_ne : ts ^ 3 * (ts + 1) ≠ 0 := by positivity
    field_simp [hb_pos.ne', hfac_ne]
  have hA2 : 0 < A ts s / 2 := by linarith
  obtain ⟨δA1, hδA1, hA1⟩ := hA_cont (A ts s / 2) hA2
  obtain ⟨δA2, hδA2, hA2'⟩ := hA_cont (ε * (A ts s) ^ 2 / (4 * (|N'| + 1))) (by positivity)
  obtain ⟨δN, hδN, hN⟩ := hP_deriv (ε * A ts s / 4) (by positivity)
  refine ⟨min (min δ₀ δN) (min δA1 δA2), lt_min (lt_min hδ₀ hδN) (lt_min hδA1 hδA2), fun u hu0 hud => ?_⟩
  have hu_0 : |u - s| < δ₀ := lt_of_lt_of_le hud (le_trans (min_le_left _ _) (min_le_left _ _))
  have hu_N : |u - s| < δN := lt_of_lt_of_le hud (le_trans (min_le_left _ _) (min_le_right _ _))
  have hu_A1 : |u - s| < δA1 := lt_of_lt_of_le hud (le_trans (min_le_right _ _) (min_le_left _ _))
  have hu_A2 : |u - s| < δA2 := lt_of_lt_of_le hud (le_trans (min_le_right _ _) (min_le_right _ _))
  have hAu_pos : A ts s / 2 < A (t u) u := by
    have := (abs_lt.mp (hA1 u hu_A1)).1; linarith
  have hAu_ne : A (t u) u ≠ 0 := by linarith
  have hratio : (t u - ts) / (u - s) = -((P ts u - P ts s) / (u - s)) / A (t u) u := by
    have h1 := hfac (t u) u
    rw [hP_zero u hu_0] at h1
    have hP0 : P ts s = 0 := hP_zero s (by simpa using hδ₀)
    have hne : u - s ≠ 0 := abs_pos.mp hu0
    field_simp [hAu_ne, hne]
    linarith
  rw [hratio, hL_eq]
  set Q := (P ts u - P ts s) / (u - s)
  have hQ_near : |Q - N'| < ε * A ts s / 4 := hN u hu0 hu_N
  have hA_near : |A (t u) u - A ts s| < ε * (A ts s) ^ 2 / (4 * (|N'| + 1)) := hA2' u hu_A2
  have hrew : -Q / A (t u) u - -N' / A ts s =
      (-(Q - N') * A ts s + N' * (A (t u) u - A ts s)) / (A (t u) u * A ts s) := by
    field_simp [hAu_ne, hA_pos.ne']; ring
  rw [hrew, abs_div, abs_of_pos (mul_pos (by linarith) hA_pos)]
  have hnum : |-(Q - N') * A ts s + N' * (A (t u) u - A ts s)| < ε * (A ts s) ^ 2 / 2 := by
    have ht1 : |-(Q - N') * A ts s| < ε * (A ts s) ^ 2 / 4 := by
      rw [abs_mul, abs_neg, abs_of_pos hA_pos]
      calc |Q - N'| * A ts s < (ε * A ts s / 4) * A ts s := mul_lt_mul_of_pos_right hQ_near hA_pos
        _ = ε * (A ts s) ^ 2 / 4 := by ring
    have ht2 : |N' * (A (t u) u - A ts s)| < ε * (A ts s) ^ 2 / 4 := by
      rw [abs_mul]
      calc |N'| * |A (t u) u - A ts s|
          ≤ (|N'| + 1) * |A (t u) u - A ts s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (|N'| + 1) * (ε * (A ts s) ^ 2 / (4 * (|N'| + 1))) := mul_lt_mul_of_pos_left hA_near (by positivity)
        _ = ε * (A ts s) ^ 2 / 4 := by field_simp [show |N'| + 1 ≠ 0 by positivity]
    have htri := abs_add_le (-(Q - N') * A ts s) (N' * (A (t u) u - A ts s))
    linarith
  calc
    |-(Q - N') * A ts s + N' * (A (t u) u - A ts s)| / (A (t u) u * A ts s)
        < (ε * (A ts s) ^ 2 / 2) / (A (t u) u * A ts s) :=
          div_lt_div_of_pos_right hnum (mul_pos (by linarith) hA_pos)
    _ ≤ (ε * (A ts s) ^ 2 / 2) / ((A ts s / 2) * A ts s) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hAu_pos.le hA_pos.le)
    _ = ε := by field_simp [hA_pos.ne']

private lemma yz_ray_deriv_psi' {r : Fin 4 → ℝ} (hr : ∀ i, 0 < r i)
    {q : Fin 5 → ℝ} (hq : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin 5, q i = 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let ξ := yzXiVec r
    let d : Fin 5 → ℝ := fun i => q i - ξ i
    let ray : ℝ → Fin 5 → ℝ := fun u i => ξ i + u * d i
    let t : ℝ → ℝ := fun u => yzMinT (ray u)
    let ψ' : ℝ → ℝ := fun u =>
      (∑ i : Fin 4, d i.castSucc * Real.log ((1 - ray u i.castSucc) / (t u + ray u i.castSucc))) +
      3 * (∑ i : Fin 5, d i * Real.log (ray u i)) -
      ∑ i : Fin 5, d i * Real.log (yzCi r i)
    ∃ v : ℝ, 0 ≤ v ∧ IsDeriv ψ' v s := by
  intro ξ d ray t ψ'
  have hξ := yzXiVec_props hr
  have hd_sum : ∑ i : Fin 5, d i = 0 := by
    simp only [d]; rw [Finset.sum_sub_distrib, hq_sum, hξ.2.1, sub_self]
  have hray_sum : ∀ u, ∑ i : Fin 5, ray u i = 1 := by
    intro u; simp only [ray]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hξ.2.1, hd_sum, mul_zero, add_zero]
  have hqs_pos : ∀ i : Fin 5, 0 < ray s i := by
    intro i
    have : ray s i = (1 - s) * ξ i + s * q i := by simp only [ray, d]; ring
    rw [this]
    have h1 : 0 < ξ i := hξ.1 i
    have h2 := hq i
    have hs0 := hs.1; have hs1 := hs.2
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · linarith
    · nlinarith only [h1, h2, hs_pos, hs1]
  have hqs_lt1 : ∀ i : Fin 5, ray s i < 1 := by
    intro i
    have hrest : 0 < ∑ j ∈ Finset.univ.erase i, ray s j := by
      have hne : (Finset.univ.erase i : Finset (Fin 5)).Nonempty := by
        by_cases hi : i = 0
        · exact ⟨1, Finset.mem_erase.mpr ⟨by rw [hi]; decide, Finset.mem_univ _⟩⟩
        · exact ⟨0, Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩⟩
      exact Finset.sum_pos (fun j _ => hqs_pos j) hne
    have hsplit := Finset.add_sum_erase Finset.univ (ray s) (Finset.mem_univ i)
    linarith [hray_sum s]
  have hts_spec := yzMinT_spec hqs_pos (hray_sum s)
  have hts_pos : 0 < t s := hts_spec.1
  have ht_der := isDeriv_ray_minT hd_sum hξ.2.1 hqs_pos
  set b := (1 / t s) * ((∑ i : Fin 4, ray s i.castSucc / (t s + ray s i.castSucc)) - 1 / (1 + t s))
  set t' := (∑ i : Fin 4, d i.castSucc / (t s + ray s i.castSucc)) / b
  have hray_d : ∀ i : Fin 5, IsDeriv (fun u => ray u i) (d i) s := fun i => by
    have := isDeriv_add (isDeriv_const (ξ i) s)
      (by simpa [mul_comm] using isDeriv_const_mul (d i) (isDeriv_id s))
    simpa [ray] using this
  have hd_log_div : ∀ i : Fin 4,
      IsDeriv (fun u => d i.castSucc * Real.log ((1 - ray u i.castSucc) / (t u + ray u i.castSucc)))
        (d i.castSucc * (-d i.castSucc / (1 - ray s i.castSucc) -
          (t' + d i.castSucc) / (t s + ray s i.castSucc))) s := by
    intro i
    have h1i : 0 < 1 - ray s i.castSucc := by linarith [hqs_lt1 i.castSucc]
    have hti : 0 < t s + ray s i.castSucc := by linarith [hqs_pos i.castSucc]
    have hsub1 : IsDeriv (fun u => 1 - ray u i.castSucc) (-d i.castSucc) s := by
      have h := isDeriv_sub (isDeriv_const 1 s) (hray_d i.castSucc); rwa [zero_sub] at h
    have hadd2 : IsDeriv (fun u => t u + ray u i.castSucc) (t' + d i.castSucc) s :=
      isDeriv_add ht_der (hray_d i.castSucc)
    have hd_num := isDeriv_comp (f := Real.log) (g := fun u => 1 - ray u i.castSucc) (isDeriv_log h1i) hsub1
    have hd_den := isDeriv_comp (f := Real.log) (g := fun u => t u + ray u i.castSucc) (isDeriv_log hti) hadd2
    have hsub := isDeriv_sub hd_num hd_den
    have hfc1 := Metric.continuousAt_iff.mp (isDeriv_continuousAt hsub1)
    have hfc2 := Metric.continuousAt_iff.mp (isDeriv_continuousAt hadd2)
    obtain ⟨δ1, hδ1, hn1⟩ := hfc1 ((1 - ray s i.castSucc) / 2) (by linarith)
    obtain ⟨δ2, hδ2, hn2⟩ := hfc2 ((t s + ray s i.castSucc) / 2) (by linarith)
    have heq_log : IsDeriv (fun u => Real.log ((1 - ray u i.castSucc) / (t u + ray u i.castSucc)))
        ((1 - ray s i.castSucc)⁻¹ * -d i.castSucc - (t s + ray s i.castSucc)⁻¹ * (t' + d i.castSucc)) s :=
      isDeriv_congr_nhds (min δ1 δ2) (lt_min hδ1 hδ2)
        (fun u hu => by
          have h1u : 0 < 1 - ray u i.castSucc := by
            have := (abs_lt.mp (by simpa [Real.dist_eq] using hn1 (by simpa [Real.dist_eq] using lt_of_lt_of_le hu (min_le_left _ _)))).1
            linarith
          have h2u : 0 < t u + ray u i.castSucc := by
            have := (abs_lt.mp (by simpa [Real.dist_eq] using hn2 (by simpa [Real.dist_eq] using lt_of_lt_of_le hu (min_le_right _ _)))).1
            linarith
          exact (Real.log_div h1u.ne' h2u.ne').symm)
        hsub
    have hmul := isDeriv_const_mul (d i.castSucc) heq_log
    have hrew : d i.castSucc * ((1 - ray s i.castSucc)⁻¹ * -d i.castSucc -
          (t s + ray s i.castSucc)⁻¹ * (t' + d i.castSucc)) =
        d i.castSucc * (-d i.castSucc / (1 - ray s i.castSucc) -
          (t' + d i.castSucc) / (t s + ray s i.castSucc)) := by
      field_simp [h1i.ne', hti.ne']
    rwa [hrew] at hmul
  have hd_sum1 := isDeriv_finset_sum (Finset.univ : Finset (Fin 4)) _ _ s (fun i _ => hd_log_div i)
  have hd_sum2 : IsDeriv (fun u => 3 * ∑ i : Fin 5, d i * Real.log (ray u i))
      (3 * ∑ i : Fin 5, d i ^ 2 / ray s i) s := by
    apply isDeriv_const_mul 3
    apply isDeriv_finset_sum
    intro i _
    have h1 := isDeriv_const_mul (d i) (isDeriv_comp (f := Real.log) (g := fun u => ray u i) (isDeriv_log (hqs_pos i)) (hray_d i))
    have hrew : d i * ((ray s i)⁻¹ * d i) = d i ^ 2 / ray s i := by
      field_simp [(hqs_pos i).ne']
    rwa [hrew] at h1
  have hd_sum3 := isDeriv_const (∑ i : Fin 5, d i * Real.log (yzCi r i)) s
  have hψ'_der := isDeriv_sub (isDeriv_add hd_sum1 hd_sum2) hd_sum3
  set v := 3 * (∑ i : Fin 5, d i ^ 2 / ray s i) -
    (∑ i : Fin 4, d i.castSucc ^ 2 / (1 - ray s i.castSucc)) -
    (∑ i : Fin 4, d i.castSucc ^ 2 / (t s + ray s i.castSucc)) -
    (∑ i : Fin 4, d i.castSucc / (t s + ray s i.castSucc)) ^ 2 / b
  have hv_eq :
      (∑ i : Fin 4, d i.castSucc * (-d i.castSucc / (1 - ray s i.castSucc) -
          (t' + d i.castSucc) / (t s + ray s i.castSucc))) +
      3 * (∑ i : Fin 5, d i ^ 2 / ray s i) - 0 = v := by
    simp only [v]
    have hsplit4 :
        ∑ i : Fin 4, d i.castSucc * (-d i.castSucc / (1 - ray s i.castSucc) -
          (t' + d i.castSucc) / (t s + ray s i.castSucc)) =
        -(∑ i : Fin 4, d i.castSucc ^ 2 / (1 - ray s i.castSucc)) -
        t' * (∑ i : Fin 4, d i.castSucc / (t s + ray s i.castSucc)) -
        ∑ i : Fin 4, d i.castSucc ^ 2 / (t s + ray s i.castSucc) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsplit4]
    have ht'mul : t' * (∑ i : Fin 4, d i.castSucc / (t s + ray s i.castSucc)) =
        (∑ i : Fin 4, d i.castSucc / (t s + ray s i.castSucc)) ^ 2 / b := by
      simp only [t']; ring
    linarith
  have hb1 := hess_bound_1 hqs_pos (hray_sum s) hd_sum
  have hb2 := hess_bound_2 (d := d) hts_pos hqs_pos
  have hb3 := (hess_bound_3 hts_pos hqs_pos (hray_sum s) hd_sum hts_spec.2).2
  have hv_nn : 0 ≤ v := by simp only [v]; linarith
  exact ⟨v, hv_nn, by rwa [hv_eq] at hψ'_der⟩

/-- **Interior Supporting-Plane Inequality**:
For any `r > 0` and any strictly interior probability vector `q` (`q_i > 0, ∑ q_i = 1`),
`∑ q_i log C_i ≤ yzW (yzMinT q) q + 3 * ∑ entG (q_i)`. -/
theorem yzF_ge_tangent_interior {r : Fin 4 → ℝ} (hr : ∀ i, 0 < r i)
    {q : Fin 5 → ℝ} (hq : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin 5, q i = 1) :
    ∑ i : Fin 5, q i * Real.log (yzCi r i) ≤ yzW (yzMinT q) q + 3 * ∑ i : Fin 5, entG (q i) := by
  set ξ := yzXiVec r
  have hξ := yzXiVec_props hr
  set d : Fin 5 → ℝ := fun i => q i - ξ i
  have hd_sum : ∑ i : Fin 5, d i = 0 := by
    simp only [d]; rw [Finset.sum_sub_distrib, hq_sum, hξ.2.1, sub_self]
  set ray : ℝ → Fin 5 → ℝ := fun s i => ξ i + s * d i
  set t : ℝ → ℝ := fun s => yzMinT (ray s)
  have hray_sum : ∀ s, ∑ i : Fin 5, ray s i = 1 := by
    intro s; simp only [ray]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hξ.2.1, hd_sum, mul_zero, add_zero]
  have hray_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 5, 0 < ray s i := by
    intro s hs i
    have : ray s i = (1 - s) * ξ i + s * q i := by simp only [ray, d]; ring
    rw [this]
    have h1 : 0 < ξ i := hξ.1 i
    have h2 := hq i
    have hs0 := hs.1; have hs1 := hs.2
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · linarith
    · nlinarith only [h1, h2, hs_pos, hs1]
  have hray_lt1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 5, ray s i < 1 := by
    intro s hs i
    have hrest : 0 < ∑ j ∈ Finset.univ.erase i, ray s j := by
      have hne : (Finset.univ.erase i : Finset (Fin 5)).Nonempty := by
        by_cases hi : i = 0
        · exact ⟨1, Finset.mem_erase.mpr ⟨by rw [hi]; decide, Finset.mem_univ _⟩⟩
        · exact ⟨0, Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩⟩
      exact Finset.sum_pos (fun j _ => hray_pos s hs j) hne
    have hsplit := Finset.add_sum_erase Finset.univ (ray s) (Finset.mem_univ i)
    linarith [hray_sum s]
  set ψ : ℝ → ℝ := fun s =>
    yzW (t s) (ray s) + 3 * (∑ i : Fin 5, entG (ray s i)) - ∑ i : Fin 5, ray s i * Real.log (yzCi r i)
  set ψ' : ℝ → ℝ := fun s =>
    (∑ i : Fin 4, d i.castSucc * Real.log ((1 - ray s i.castSucc) / (t s + ray s i.castSucc))) +
    3 * (∑ i : Fin 5, d i * Real.log (ray s i)) -
    ∑ i : Fin 5, d i * Real.log (yzCi r i)
  -- Helper: positivity of `yzC r` and `yzCi r i`.
  have hT_pos := yzT_pos hr
  have hξ_lt1 : ∀ i : Fin 4, yzXi r i < 1 := by
    intro i
    have := hray_lt1 0 ⟨le_rfl, zero_le_one⟩ i.castSucc
    simpa [ray, ξ, hξ.2.2.1 i] using this
  have hC_pos : 0 < yzC r := by
    unfold yzC
    have h0 := hξ_lt1 0; have h1 := hξ_lt1 1; have h2 := hξ_lt1 2; have h3 := hξ_lt1 3
    exact div_pos (by linarith) (by positivity)
  have hξ_pos4 : ∀ i : Fin 4, 0 < yzXi r i := fun i => by
    rw [← hξ.2.2.1 i]; exact hξ.1 i.castSucc
  have hξ5_pos : 0 < yzXi5 r := by rw [← hξ.2.2.2]; exact hξ.1 4
  -- Step 1: `ψ 0 = 0`!
  have hψ0 : ψ 0 = 0 := by
    have hr0 : ray 0 = ξ := by funext i; simp [ray]
    have ht0 : t 0 = yzT r := by simp only [t, hr0, ξ]; exact yzMinT_xi hr
    simp only [ψ, hr0, ht0]
    rw [yzW_eq_entG, entG_of_pos (by linarith), entG_of_pos hT_pos]
    have hξ0 : ξ 0 = yzXi r 0 := hξ.2.2.1 0
    have hξ1 : ξ 1 = yzXi r 1 := hξ.2.2.1 1
    have hξ2 : ξ 2 = yzXi r 2 := hξ.2.2.1 2
    have hξ3 : ξ 3 = yzXi r 3 := hξ.2.2.1 3
    have hξ4 : ξ 4 = yzXi5 r := hξ.2.2.2
    have hlogC : Real.log (yzC r) = Real.log (1 + yzT r) -
        (Real.log (1 - yzXi r 0) + Real.log (1 - yzXi r 1) +
         Real.log (1 - yzXi r 2) + Real.log (1 - yzXi r 3)) := by
      unfold yzC
      have h0 := hξ_lt1 0; have h1 := hξ_lt1 1; have h2 := hξ_lt1 2; have h3 := hξ_lt1 3
      rw [Real.log_div (by linarith) (by positivity),
        Real.log_mul (by positivity) (by linarith),
        Real.log_mul (by positivity) (by linarith),
        Real.log_mul (by linarith) (by linarith)]
    have hlog_root : Real.log (yzT r + yzXi r 0) + Real.log (yzT r + yzXi r 1) +
        Real.log (yzT r + yzXi r 2) + Real.log (yzT r + yzXi r 3) =
        3 * Real.log (yzT r) + Real.log (1 + yzT r) := by
      have hrt := yzXi_root_eq hr
      have h0 := hξ_pos4 0; have h1 := hξ_pos4 1; have h2 := hξ_pos4 2; have h3 := hξ_pos4 3
      have hL := congrArg Real.log hrt
      rw [Real.log_mul (by positivity) (by linarith),
        Real.log_mul (by positivity) (by linarith),
        Real.log_mul (by linarith) (by linarith),
        Real.log_mul (pow_pos hT_pos 3).ne' (by linarith),
        Real.log_pow, show yzT r + 1 = 1 + yzT r by ring] at hL
      push_cast at hL; linarith
    have hlogCi4 : ∀ i : Fin 4, Real.log (yzCi r i.castSucc) =
        Real.log (yzC r) + 3 * Real.log (yzXi r i) +
        Real.log (1 - yzXi r i) - Real.log (yzT r + yzXi r i) := by
      intro i
      simp only [yzCi, Fin.snoc_castSucc]
      have hxi := hξ_pos4 i; have h1i : 0 < 1 - yzXi r i := by linarith [hξ_lt1 i]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul hC_pos.ne' (pow_pos hxi 3).ne',
        Real.log_pow, Real.log_div h1i.ne' (by linarith)]
      push_cast; ring
    have hlogCi5 : Real.log (yzCi r 4) = Real.log (yzC r) + 3 * Real.log (yzXi5 r) := by
      change Real.log (yzCi r (Fin.last 4)) = _
      simp only [yzCi, Fin.snoc_last]
      rw [Real.log_mul hC_pos.ne' (pow_pos hξ5_pos 3).ne', Real.log_pow]; push_cast; ring
    have hsum1 : ∑ i : Fin 4, (entG (yzT r + ξ i.castSucc) + entG (1 - ξ i.castSucc)) =
        (yzT r + yzXi r 0) * Real.log (yzT r + yzXi r 0) + (1 - yzXi r 0) * Real.log (1 - yzXi r 0) +
        ((yzT r + yzXi r 1) * Real.log (yzT r + yzXi r 1) + (1 - yzXi r 1) * Real.log (1 - yzXi r 1)) +
        ((yzT r + yzXi r 2) * Real.log (yzT r + yzXi r 2) + (1 - yzXi r 2) * Real.log (1 - yzXi r 2)) +
        ((yzT r + yzXi r 3) * Real.log (yzT r + yzXi r 3) + (1 - yzXi r 3) * Real.log (1 - yzXi r 3)) := by
      rw [Fin.sum_univ_four]
      have h0 := hξ_pos4 0; have h1 := hξ_pos4 1; have h2 := hξ_pos4 2; have h3 := hξ_pos4 3
      have l0 := hξ_lt1 0; have l1 := hξ_lt1 1; have l2 := hξ_lt1 2; have l3 := hξ_lt1 3
      change (entG (yzT r + ξ 0) + entG (1 - ξ 0)) + (entG (yzT r + ξ 1) + entG (1 - ξ 1)) +
        (entG (yzT r + ξ 2) + entG (1 - ξ 2)) + (entG (yzT r + ξ 3) + entG (1 - ξ 3)) = _
      rw [hξ0, hξ1, hξ2, hξ3,
        entG_of_pos (by linarith), entG_of_pos (by linarith),
        entG_of_pos (by linarith), entG_of_pos (by linarith),
        entG_of_pos (by linarith), entG_of_pos (by linarith),
        entG_of_pos (by linarith), entG_of_pos (by linarith)]
    have hsum2 : ∑ i : Fin 5, entG (ξ i) =
        yzXi r 0 * Real.log (yzXi r 0) + yzXi r 1 * Real.log (yzXi r 1) +
        yzXi r 2 * Real.log (yzXi r 2) + yzXi r 3 * Real.log (yzXi r 3) +
        yzXi5 r * Real.log (yzXi5 r) := by
      rw [Fin.sum_univ_five, hξ0, hξ1, hξ2, hξ3, hξ4,
        entG_of_pos (hξ_pos4 0), entG_of_pos (hξ_pos4 1),
        entG_of_pos (hξ_pos4 2), entG_of_pos (hξ_pos4 3), entG_of_pos hξ5_pos]
    have hsum3 : ∑ i : Fin 5, ξ i * Real.log (yzCi r i) =
        yzXi r 0 * Real.log (yzCi r (0 : Fin 4).castSucc) +
        yzXi r 1 * Real.log (yzCi r (1 : Fin 4).castSucc) +
        yzXi r 2 * Real.log (yzCi r (2 : Fin 4).castSucc) +
        yzXi r 3 * Real.log (yzCi r (3 : Fin 4).castSucc) +
        yzXi5 r * Real.log (yzCi r 4) := by
      rw [Fin.sum_univ_five, hξ0, hξ1, hξ2, hξ3, hξ4]; rfl
    rw [hsum1, hsum2, hsum3, hlogCi4 0, hlogCi4 1, hlogCi4 2, hlogCi4 3, hlogCi5, hlogC]
    have hsumξ : yzXi r 0 + yzXi r 1 + yzXi r 2 + yzXi r 3 + yzXi5 r = 1 := by
      have := hξ.2.1
      rw [Fin.sum_univ_five] at this
      change ξ 0 + ξ 1 + ξ 2 + ξ 3 + ξ 4 = 1 at this
      rw [hξ0, hξ1, hξ2, hξ3, hξ4] at this
      exact this
    linear_combination -yzT r * hlog_root -
      (Real.log (1 + yzT r) - Real.log (1 - yzXi r 0) - Real.log (1 - yzXi r 1) -
        Real.log (1 - yzXi r 2) - Real.log (1 - yzXi r 3)) * hsumξ
  -- Step 2: `ψ' 0 = 0`!
  have hψ'0 : ψ' 0 = 0 := by
    have hr0 : ray 0 = ξ := by funext i; simp [ray]
    have ht0 : t 0 = yzT r := by simp only [t, hr0, ξ]; exact yzMinT_xi hr
    simp only [ψ', hr0, ht0]
    have hlogCi4 : ∀ i : Fin 4, Real.log (yzCi r i.castSucc) =
        Real.log (yzC r) + 3 * Real.log (yzXi r i) +
        Real.log ((1 - yzXi r i) / (yzT r + yzXi r i)) := by
      intro i
      simp only [yzCi, Fin.snoc_castSucc]
      have hxi := hξ_pos4 i; have h1i : 0 < 1 - yzXi r i := by linarith [hξ_lt1 i]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul hC_pos.ne' (pow_pos hxi 3).ne', Real.log_pow]
      push_cast; ring
    have hlogCi5 : Real.log (yzCi r 4) = Real.log (yzC r) + 3 * Real.log (yzXi5 r) := by
      change Real.log (yzCi r (Fin.last 4)) = _
      simp only [yzCi, Fin.snoc_last]
      rw [Real.log_mul hC_pos.ne' (pow_pos hξ5_pos 3).ne', Real.log_pow]; push_cast; ring
    rw [Fin.sum_univ_four, Fin.sum_univ_five, Fin.sum_univ_five]
    have hξ0 : ξ 0 = yzXi r 0 := hξ.2.2.1 0
    have hξ1 : ξ 1 = yzXi r 1 := hξ.2.2.1 1
    have hξ2 : ξ 2 = yzXi r 2 := hξ.2.2.1 2
    have hξ3 : ξ 3 = yzXi r 3 := hξ.2.2.1 3
    have hξ4 : ξ 4 = yzXi5 r := hξ.2.2.2
    change (d 0 * Real.log ((1 - ξ 0) / (yzT r + ξ 0)) +
        d 1 * Real.log ((1 - ξ 1) / (yzT r + ξ 1)) +
        d 2 * Real.log ((1 - ξ 2) / (yzT r + ξ 2)) +
        d 3 * Real.log ((1 - ξ 3) / (yzT r + ξ 3))) +
      3 * (d 0 * Real.log (ξ 0) + d 1 * Real.log (ξ 1) + d 2 * Real.log (ξ 2) +
        d 3 * Real.log (ξ 3) + d 4 * Real.log (ξ 4)) -
      (d 0 * Real.log (yzCi r (0 : Fin 4).castSucc) +
        d 1 * Real.log (yzCi r (1 : Fin 4).castSucc) +
        d 2 * Real.log (yzCi r (2 : Fin 4).castSucc) +
        d 3 * Real.log (yzCi r (3 : Fin 4).castSucc) +
        d 4 * Real.log (yzCi r 4)) = 0
    rw [hξ0, hξ1, hξ2, hξ3, hξ4, hlogCi4 0, hlogCi4 1, hlogCi4 2, hlogCi4 3, hlogCi5]
    rw [Fin.sum_univ_five] at hd_sum
    linear_combination -Real.log (yzC r) * hd_sum
  -- Step 3: For every `s ∈ [0, 1]`, `IsDeriv ψ (ψ' s) s` AND `IsDeriv ψ' (ψ'' s) s` with `0 ≤ ψ'' s`!
  have hderiv_ψ : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsDeriv ψ (ψ' s) s := by
    intro s hs
    have hqs_pos := hray_pos s hs
    have hqs_lt1 := hray_lt1 s hs
    have hts_spec := yzMinT_spec hqs_pos (hray_sum s)
    have hts_pos : 0 < t s := hts_spec.1
    have ht_der := isDeriv_ray_minT hd_sum hξ.2.1 hqs_pos
    set b := (1 / t s) * ((∑ i : Fin 4, ray s i.castSucc / (t s + ray s i.castSucc)) - 1 / (1 + t s))
    set t' := (∑ i : Fin 4, d i.castSucc / (t s + ray s i.castSucc)) / b
    have ht_cont_at := Metric.continuousAt_iff.mp (isDeriv_continuousAt ht_der)
    -- `IsDeriv (u ↦ ray u i) (d i) s`
    have hray_d : ∀ i : Fin 5, IsDeriv (fun u => ray u i) (d i) s := fun i => by
      have := isDeriv_add (isDeriv_const (ξ i) s)
        (by simpa [mul_comm] using isDeriv_const_mul (d i) (isDeriv_id s))
      simpa [ray] using this
    -- Helper: `IsDeriv (u ↦ entG (f u)) ((log (f s) + 1) * f') s` when `f s > 0` and `IsDeriv f f' s`!
    have hcomp_entG : ∀ (f : ℝ → ℝ) (f' : ℝ), 0 < f s → IsDeriv f f' s →
        IsDeriv (fun u => entG (f u)) ((Real.log (f s) + 1) * f') s := by
      intro f f' hfs hfd
      have hfc := Metric.continuousAt_iff.mp (isDeriv_continuousAt hfd)
      obtain ⟨δ, hδ, hf_near⟩ := hfc (f s / 2) (by linarith)
      exact isDeriv_congr_nhds δ hδ
        (fun u hu => by
          have hf_pos : 0 < f u := by
            have := (abs_lt.mp (by simpa [Real.dist_eq] using hf_near (by simpa [Real.dist_eq] using hu))).1
            linarith
          exact (entG_of_pos hf_pos).symm)
        (isDeriv_comp (isDeriv_xlogx hfs) hfd)
    have hd1 : IsDeriv (fun u => entG (1 + t u)) ((Real.log (1 + t s) + 1) * t') s :=
      hcomp_entG (fun u => 1 + t u) t' (by linarith)
        (by have h := isDeriv_add (isDeriv_const 1 s) ht_der; rwa [zero_add] at h)
    have hd2 : IsDeriv (fun u => 3 * entG (t u)) (3 * ((Real.log (t s) + 1) * t')) s :=
      isDeriv_const_mul 3 (hcomp_entG t t' hts_pos ht_der)
    have hd3 : IsDeriv (fun u => ∑ i : Fin 4, (entG (t u + ray u i.castSucc) + entG (1 - ray u i.castSucc)))
        (∑ i : Fin 4, ((Real.log (t s + ray s i.castSucc) + 1) * (t' + d i.castSucc) +
          (Real.log (1 - ray s i.castSucc) + 1) * (-d i.castSucc))) s := by
      apply isDeriv_finset_sum
      intro i _
      have ha := hcomp_entG (fun u => t u + ray u i.castSucc) (t' + d i.castSucc)
        (by linarith [hqs_pos i.castSucc]) (isDeriv_add ht_der (hray_d i.castSucc))
      have hb := hcomp_entG (fun u => 1 - ray u i.castSucc) (-d i.castSucc)
        (by linarith [hqs_lt1 i.castSucc])
        (by simpa using isDeriv_sub (isDeriv_const 1 s) (hray_d i.castSucc))
      exact isDeriv_add ha hb
    have hd4 : IsDeriv (fun u => 3 * ∑ i : Fin 5, entG (ray u i))
        (3 * ∑ i : Fin 5, (Real.log (ray s i) + 1) * d i) s :=
      isDeriv_const_mul 3 (isDeriv_finset_sum Finset.univ (fun i u => entG (ray u i))
        (fun i => (Real.log (ray s i) + 1) * d i) s
        (fun i _ => hcomp_entG (fun u => ray u i) (d i) (hqs_pos i) (hray_d i)))
    have hd5 : IsDeriv (fun u => ∑ i : Fin 5, ray u i * Real.log (yzCi r i))
        (∑ i : Fin 5, d i * Real.log (yzCi r i)) s := by
      apply isDeriv_finset_sum
      intro i _
      simpa [mul_comm] using isDeriv_const_mul (Real.log (yzCi r i)) (hray_d i)
    have hψ_fun : ψ = fun u =>
        (entG (1 + t u) + 3 * entG (t u) -
          ∑ i : Fin 4, (entG (t u + ray u i.castSucc) + entG (1 - ray u i.castSucc))) +
        3 * (∑ i : Fin 5, entG (ray u i)) - ∑ i : Fin 5, ray u i * Real.log (yzCi r i) := by
      funext u; simp only [ψ, yzW_eq_entG]
    rw [hψ_fun]
    have hcomb := isDeriv_sub (isDeriv_add (isDeriv_sub (isDeriv_add hd1 hd2) hd3) hd4) hd5
    -- Envelope cancellation: coefficient of `t'` is `log(1 + t) + 3 log t - ∑ log(t + q_i) = 0`!
    have hlog_root : Real.log (1 + t s) + 3 * Real.log (t s) -
        ∑ i : Fin 4, Real.log (t s + ray s i.castSucc) = 0 := by
      have hrt := hts_spec.2
      have hL := congrArg Real.log hrt
      have h0 := hqs_pos 0; have h1 := hqs_pos 1; have h2 := hqs_pos 2; have h3 := hqs_pos 3
      rw [Real.log_mul (by positivity) (by linarith),
        Real.log_mul (by positivity) (by linarith),
        Real.log_mul (by linarith) (by linarith),
        Real.log_mul (pow_pos hts_pos 3).ne' (by linarith),
        Real.log_pow, show t s + 1 = 1 + t s by ring] at hL
      push_cast at hL
      rw [Fin.sum_univ_four]
      change Real.log (1 + t s) + 3 * Real.log (t s) -
        (Real.log (t s + ray s 0) + Real.log (t s + ray s 1) +
         Real.log (t s + ray s 2) + Real.log (t s + ray s 3)) = 0
      linarith
    have hval_eq :
        ((Real.log (1 + t s) + 1) * t' + 3 * ((Real.log (t s) + 1) * t') -
          ∑ i : Fin 4, ((Real.log (t s + ray s i.castSucc) + 1) * (t' + d i.castSucc) +
            (Real.log (1 - ray s i.castSucc) + 1) * (-d i.castSucc))) +
        3 * (∑ i : Fin 5, (Real.log (ray s i) + 1) * d i) -
        ∑ i : Fin 5, d i * Real.log (yzCi r i) = ψ' s := by
      simp only [ψ']
      have hsum4_split :
          ∑ i : Fin 4, ((Real.log (t s + ray s i.castSucc) + 1) * (t' + d i.castSucc) +
            (Real.log (1 - ray s i.castSucc) + 1) * (-d i.castSucc)) =
          t' * (∑ i : Fin 4, Real.log (t s + ray s i.castSucc)) + 4 * t' -
          ∑ i : Fin 4, d i.castSucc * Real.log ((1 - ray s i.castSucc) / (t s + ray s i.castSucc)) := by
        rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
        have h0 := hqs_pos (0 : Fin 4).castSucc; have h1 := hqs_pos (1 : Fin 4).castSucc
        have h2 := hqs_pos (2 : Fin 4).castSucc; have h3 := hqs_pos (3 : Fin 4).castSucc
        have l0 := hqs_lt1 (0 : Fin 4).castSucc; have l1 := hqs_lt1 (1 : Fin 4).castSucc
        have l2 := hqs_lt1 (2 : Fin 4).castSucc; have l3 := hqs_lt1 (3 : Fin 4).castSucc
        rw [Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith),
          Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
        ring
      have hsum5_split : ∑ i : Fin 5, (Real.log (ray s i) + 1) * d i =
          (∑ i : Fin 5, d i * Real.log (ray s i)) + ∑ i : Fin 5, d i := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hsum4_split, hsum5_split, hd_sum, add_zero]
      linear_combination t' * hlog_root
    rwa [hval_eq] at hcomb
  have hderiv_ψ' : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ v : ℝ, 0 ≤ v ∧ IsDeriv ψ' v s :=
    fun s hs => yz_ray_deriv_psi' hr hq hq_sum hs
  -- Step 4: Two applications of `monotone_of_isDeriv_nonneg`!
  have hψ'_cont : ContinuousOn ψ' (Set.Icc 0 1) := fun s hs =>
    let ⟨_, _, hd⟩ := hderiv_ψ' s hs
    (isDeriv_continuousAt hd).continuousWithinAt
  have hψ'_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ' s := by
    intro s hs
    have hmono := monotone_of_isDeriv_nonneg hs.1 (hψ'_cont.mono (Set.Icc_subset_Icc_right hs.2))
      (fun u hu1 hu2 => hderiv_ψ' u ⟨hu1.le, le_trans hu2 hs.2⟩)
    linarith
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := fun s hs =>
    (isDeriv_continuousAt (hderiv_ψ s hs)).continuousWithinAt
  have hψ1_nn : 0 ≤ ψ 1 := by
    have hmono := monotone_of_isDeriv_nonneg zero_le_one hψ_cont
      (fun s hs1 hs2 => ⟨ψ' s, hψ'_nn s ⟨hs1.le, hs2⟩, hderiv_ψ s ⟨hs1.le, hs2⟩⟩)
    linarith
  have hr1 : ray 1 = q := by funext i; simp [ray, d]
  have ht1 : t 1 = yzMinT q := by simp only [t, hr1]
  simp only [ψ, hr1, ht1] at hψ1_nn
  linarith

/-! ### Section 6: Full Yang–Zhang Lemma 3 (`yang_zhang_lemma3`, All `t ≥ 0` and All `q ∈ Δ₄`) -/

/-- **Yang–Zhang Lemma 3 (`hexagon:2612.01413v1`)**:
For any positive trial ratios `r : Fin 4 → ℝ`, any positive reference law `ρ : Fin 5 → ℝ`,
and any real `d : ℝ`, if `exp(d) * ρ_i^3 ≤ C_i` for all 5 classes (`i = 0,1,2,3,4`),
then `d ≤ yzW t q + 3 * yzKL5 q ρ` for EVERY `t ≥ 0` and EVERY probability vector `q` on `Fin 5`! -/
theorem yang_zhang_lemma3 (r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (ρ : Fin 5 → ℝ) (hρ_pos : ∀ i, 0 < ρ i) (d : ℝ)
    (hcls4 : ∀ i : Fin 4, Real.exp d * (ρ i.castSucc) ^ 3 ≤
      yzC r * (yzXi r i) ^ 3 * ((1 - yzXi r i) / (yzT r + yzXi r i)))
    (hcls5 : Real.exp d * (ρ 4) ^ 3 ≤ yzC r * (yzXi5 r) ^ 3)
    (t : ℝ) (ht : 0 ≤ t)
    (q : Fin 5 → ℝ) (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin 5, q i = 1) :
    d ≤ yzW t q + 3 * yzKL5 q ρ := by
  -- Step 1: Extend `∑ q_i log C_i ≤ yzW t q + 3 * ∑ entG (q_i)` from interior `q` to ALL boundary `q`!
  have htan : ∑ i : Fin 5, q i * Real.log (yzCi r i) ≤
      yzW t q + 3 * ∑ i : Fin 5, entG (q i) := by
    -- Consider `q_ε(i) = (1 - ε) * q i + ε * (1 / 5)` for `ε ∈ (0, 1]` and pass `ε → 0+` by continuity!
    set f : ℝ → ℝ := fun ε =>
      let qε : Fin 5 → ℝ := fun i => (1 - ε) * q i + ε * (1 / 5)
      yzW t qε + 3 * (∑ i : Fin 5, entG (qε i)) - ∑ i : Fin 5, qε i * Real.log (yzCi r i)
    have hf_nn : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ f ε := by
      intro ε hε0 hε1
      set qε : Fin 5 → ℝ := fun i => (1 - ε) * q i + ε * (1 / 5)
      have hqε_pos : ∀ i : Fin 5, 0 < qε i := fun i => by
        simp only [qε]; have := hq_nn i; nlinarith
      have hqε_sum : ∑ i : Fin 5, qε i = 1 := by
        simp only [qε]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        norm_num; ring
      have h1 := yzF_ge_tangent_interior hr hqε_pos hqε_sum
      have h2 := yzW_ge_minT hqε_pos hqε_sum ht
      simp only [f]; linarith
    have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
      have hq_cont : ∀ i : Fin 5, ContinuousOn (fun ε : ℝ => (1 - ε) * q i + ε * (1 / 5)) (Set.Icc 0 1) :=
        fun i => ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
          (continuousOn_id.mul continuousOn_const)
      have hq_ge0 : ∀ i : Fin 5, ∀ ε ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ (1 - ε) * q i + ε * (1 / 5) :=
        fun i ε hε => by have := hq_nn i; have := hε.1; have := hε.2; nlinarith
      have hq_le1 : ∀ i : Fin 5, ∀ ε ∈ Set.Icc (0 : ℝ) 1, (1 - ε) * q i + ε * (1 / 5) ≤ 1 := by
        intro i ε hε
        have hqi1 : q i ≤ 1 := by
          have := Finset.single_le_sum (fun j _ => hq_nn j) (Finset.mem_univ i); linarith
        have := hq_nn i; have := hε.1; have := hε.2; nlinarith
      have hfun : f = fun ε =>
          (entG (1 + t) + 3 * entG t -
            ∑ i : Fin 4, (entG (t + ((1 - ε) * q i.castSucc + ε * (1 / 5))) +
              entG (1 - ((1 - ε) * q i.castSucc + ε * (1 / 5))))) +
          3 * (∑ i : Fin 5, entG ((1 - ε) * q i + ε * (1 / 5))) -
          ∑ i : Fin 5, ((1 - ε) * q i + ε * (1 / 5)) * Real.log (yzCi r i) := by
        funext ε; simp only [f, yzW_eq_entG]
      rw [hfun]
      have hc1 : ContinuousOn (fun ε : ℝ => ∑ i : Fin 4,
          (entG (t + ((1 - ε) * q i.castSucc + ε * (1 / 5))) +
           entG (1 - ((1 - ε) * q i.castSucc + ε * (1 / 5))))) (Set.Icc 0 1) := by
        apply continuousOn_sum; intro i _
        have ha : ContinuousOn (fun ε : ℝ => entG (t + ((1 - ε) * q i.castSucc + ε * (1 / 5)))) (Set.Icc 0 1) :=
          entG_continuousOn_Ici.comp ((continuousOn_const (c := t)).add (hq_cont i.castSucc))
            (fun ε hε => Set.mem_Ici.mpr (by linarith [hq_ge0 i.castSucc ε hε]))
        have hb : ContinuousOn (fun ε : ℝ => entG (1 - ((1 - ε) * q i.castSucc + ε * (1 / 5)))) (Set.Icc 0 1) :=
          entG_continuousOn_Ici.comp ((continuousOn_const (c := (1 : ℝ))).sub (hq_cont i.castSucc))
            (fun ε hε => Set.mem_Ici.mpr (by linarith [hq_le1 i.castSucc ε hε]))
        exact ha.add hb
      have hc2 : ContinuousOn (fun ε : ℝ => 3 * ∑ i : Fin 5, entG ((1 - ε) * q i + ε * (1 / 5))) (Set.Icc 0 1) :=
        continuousOn_const.mul (continuousOn_sum Finset.univ
          (f := fun (i : Fin 5) (ε : ℝ) => entG ((1 - ε) * q i + ε * (1 / 5)))
          (fun i _ => entG_continuousOn_Ici.comp (hq_cont i) (fun ε hε => Set.mem_Ici.mpr (hq_ge0 i ε hε))))
      have hc3 : ContinuousOn (fun ε : ℝ => ∑ i : Fin 5,
          ((1 - ε) * q i + ε * (1 / 5)) * Real.log (yzCi r i)) (Set.Icc 0 1) :=
        continuousOn_sum Finset.univ
          (f := fun (i : Fin 5) (ε : ℝ) => ((1 - ε) * q i + ε * (1 / 5)) * Real.log (yzCi r i))
          (fun i _ => (hq_cont i).mul continuousOn_const)
      exact ((continuousOn_const.sub hc1).add hc2).sub hc3
    have hf0 : 0 ≤ f 0 := by
      by_contra hlt; push Not at hlt
      obtain ⟨δ, hδ, hnear⟩ := Metric.continuousOn_iff.mp hf_cont 0 ⟨le_rfl, zero_le_one⟩ (-f 0) (by linarith)
      set ε := min 1 (δ / 2)
      have hε_pos : 0 < ε := lt_min one_pos (by linarith)
      have hε_le1 : ε ≤ 1 := min_le_left _ _
      have hε_lt : dist ε 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hclose := hnear ε ⟨hε_pos.le, hε_le1⟩ hε_lt
      rw [Real.dist_eq] at hclose
      have h1 := (abs_lt.mp hclose).2
      have h2 := hf_nn ε hε_pos hε_le1
      linarith
    have hf0_eq : f 0 = yzW t q + 3 * (∑ i : Fin 5, entG (q i)) - ∑ i : Fin 5, q i * Real.log (yzCi r i) := by
      simp [f]
    linarith
  -- Step 2: Subtract `3 * ∑ q_i log ρ_i` using `log(exp(d) * ρ_i^3) ≤ log C_i`!
  have hcls5_all : ∀ i : Fin 5, d + 3 * Real.log (ρ i) ≤ Real.log (yzCi r i) := by
    intro i
    have hρi := hρ_pos i
    have hCi_le : Real.exp d * (ρ i) ^ 3 ≤ yzCi r i := by
      refine Fin.lastCases ?_ ?_ i
      · simp only [yzCi, Fin.snoc_last]; exact hcls5
      · intro j; simp only [yzCi, Fin.snoc_castSucc]; exact hcls4 j
    have hlog := Real.log_le_log (by positivity) hCi_le
    rw [Real.log_mul (Real.exp_pos d).ne' (pow_pos hρi 3).ne', Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog; exact hlog
  have hsum_le : d + 3 * ∑ i : Fin 5, q i * Real.log (ρ i) ≤
      ∑ i : Fin 5, q i * Real.log (yzCi r i) := by
    calc
      d + 3 * ∑ i : Fin 5, q i * Real.log (ρ i)
          = ∑ i : Fin 5, q i * (d + 3 * Real.log (ρ i)) := by
            rw [Finset.mul_sum]
            have : ∑ i : Fin 5, q i * (d + 3 * Real.log (ρ i)) =
                d * (∑ i : Fin 5, q i) + ∑ i : Fin 5, 3 * (q i * Real.log (ρ i)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro i _; ring
            rw [this, hq_sum, mul_one]
      _ ≤ ∑ i : Fin 5, q i * Real.log (yzCi r i) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hcls5_all i) (hq_nn i))
  rw [yzKL5_eq_entG hρ_pos]
  linarith

end YangZhangLemma3

end
