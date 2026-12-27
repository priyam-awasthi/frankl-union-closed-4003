module
-- Adapted from lukeivers/frankl-union-closed-4002-lean4 @ 5a66e6cc (Apache-2.0): imports renamed, m_target tightened 2999/5000 -> 5997/10000.

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Yang–Zhang Lemma 4: Generalized Small Conditional Entropy (`0 < e ≤ e_start`)

Pure Mathlib 4.36.0, zero `sorry`, zero `native_decide`, standard axioms only.
Proves the generalized Yang–Zhang Lemma 4 (`hexagon:2612.01413v1`, Section 4):

For any finite probability distribution `Q` on `[0, 1]` with `m = E[Q] ≥ m_target`
and `0 < e = E[h(Q)] ≤ e_start` (with `R₀ = R₁ = P / (1 - xy)` when `xy < 1`),
the coordinate entropy gain `Δ_k` is strictly positive (`Δ_k > 0`).

Instantiated explicitly for `m_target = 5997 / 10000`, `e_start = 1 / 5000`
(`p > 4003 / 10000 = 0.4003`), and parameterized for further threshold improvements.
-/

namespace YangZhangLemma4

open scoped BigOperators

/-! ### Section 1: Minimal Self-Contained Real Calculus & Binary Entropy Toolkit -/

/-- Elementary ε-δ derivative of `f : ℝ → ℝ` at `x : ℝ`. -/
def IsDeriv (f : ℝ → ℝ) (f' x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y : ℝ, 0 < |y - x| → |y - x| < δ → |(f y - f x) / (y - x) - f'| < ε

lemma isDeriv_const (c x : ℝ) : IsDeriv (fun _ => c) 0 x := by
  intro ε hε; refine ⟨1, one_pos, fun y _ _ => ?_⟩; simp [hε]

lemma isDeriv_id (x : ℝ) : IsDeriv (fun t => t) 1 x := by
  intro ε hε; refine ⟨1, one_pos, fun y hy _ => ?_⟩
  rw [div_self (abs_pos.mp hy), sub_self, abs_zero]; exact hε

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
    have hne : y - x ≠ 0 := abs_pos.mp hy0; field_simp; ring
  rw [hrew]
  calc |((f y - f x) / (y - x) - f') + ((g y - g x) / (y - x) - g')|
      ≤ |(f y - f x) / (y - x) - f'| + |(g y - g x) / (y - x) - g'| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

lemma isDeriv_const_mul {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (hf : IsDeriv f f' x) :
    IsDeriv (fun t => c * f t) (c * f') x := by
  by_cases hc : c = 0
  · subst hc; simpa using isDeriv_const 0 x
  · intro ε hε
    have hcpos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨δ, hδ, hf1⟩ := hf (ε / |c|) (div_pos hε hcpos)
    refine ⟨δ, hδ, fun y hy0 hyd => ?_⟩
    have h1 := hf1 y hy0 hyd
    have hrew : (c * f y - c * f x) / (y - x) - c * f' = c * ((f y - f x) / (y - x) - f') := by
      have hne : y - x ≠ 0 := abs_pos.mp hy0; field_simp
    rw [hrew, abs_mul]
    calc |c| * |(f y - f x) / (y - x) - f'| < |c| * (ε / |c|) := mul_lt_mul_of_pos_left h1 hcpos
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
    simpa [Finset.sum_insert ha] using
      isDeriv_add (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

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
      have := abs_sub_abs_le_abs_sub ((f y - f x) / (y - x)) f'; linarith
    have hprod : |f y - f x| = |(f y - f x) / (y - x)| * |y - x| := by
      rw [← abs_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy)]
    rw [hprod]
    calc |(f y - f x) / (y - x)| * |y - x| ≤ M * |y - x| := mul_le_mul_of_nonneg_right hq (abs_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hy (min_le_right _ _)) hM
      _ = ε := mul_div_cancel₀ ε hM.ne'

lemma isDeriv_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : IsDeriv f f' x) (hg : IsDeriv g g' x) :
    IsDeriv (fun t => f t * g t) (f' * g x + f x * g') x := by
  intro ε hε
  have hfc := Metric.continuousAt_iff.mp (isDeriv_continuousAt hf)
  obtain ⟨δf1, hδf1, hf_bdd⟩ := hfc 1 one_pos
  obtain ⟨δf2, hδf2, hf_near⟩ := hfc (ε / (3 * (|g'| + 1))) (div_pos hε (by positivity))
  obtain ⟨δ1, hδ1, hf1⟩ := hf (ε / (3 * (|g x| + 1))) (div_pos hε (by positivity))
  obtain ⟨δ2, hδ2, hg1⟩ := hg (ε / (3 * (|f x| + 1))) (div_pos hε (by positivity))
  refine ⟨min (min δf1 δf2) (min δ1 δ2), lt_min (lt_min hδf1 hδf2) (lt_min hδ1 hδ2), fun y hy0 hyd => ?_⟩
  have hne : y - x ≠ 0 := abs_pos.mp hy0
  have hfy1 : |f y - f x| < 1 := by
    simpa [Real.dist_eq] using hf_bdd (by simpa [Real.dist_eq] using lt_of_lt_of_le hyd (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hfy2 : |f y - f x| < ε / (3 * (|g'| + 1)) := by
    simpa [Real.dist_eq] using hf_near (by simpa [Real.dist_eq] using lt_of_lt_of_le hyd (le_trans (min_le_left _ _) (min_le_right _ _)))
  have h1 := hf1 y hy0 (lt_of_lt_of_le hyd (le_trans (min_le_right _ _) (min_le_left _ _)))
  have h2 := hg1 y hy0 (lt_of_lt_of_le hyd (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hfy_le : |f y| ≤ |f x| + 1 := by have := abs_sub_abs_le_abs_sub (f y) (f x); linarith
  have hrew : (f y * g y - f x * g x) / (y - x) - (f' * g x + f x * g') =
      ((f y - f x) / (y - x) - f') * g x + f y * ((g y - g x) / (y - x) - g') + (f y - f x) * g' := by
    field_simp; ring
  rw [hrew]
  have ht1 : |((f y - f x) / (y - x) - f') * g x| < ε / 3 := by
    rw [abs_mul]
    calc |(f y - f x) / (y - x) - f'| * |g x|
        ≤ |(f y - f x) / (y - x) - f'| * (|g x| + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (ε / (3 * (|g x| + 1))) * (|g x| + 1) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = ε / 3 := by field_simp [show |g x| + 1 ≠ 0 by positivity]
  have ht2 : |f y * ((g y - g x) / (y - x) - g')| < ε / 3 := by
    rw [abs_mul]
    calc |f y| * |(g y - g x) / (y - x) - g'|
        ≤ (|f x| + 1) * |(g y - g x) / (y - x) - g'| := mul_le_mul_of_nonneg_right hfy_le (abs_nonneg _)
      _ < (|f x| + 1) * (ε / (3 * (|f x| + 1))) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε / 3 := by field_simp [show |f x| + 1 ≠ 0 by positivity]
  have ht3 : |(f y - f x) * g'| < ε / 3 := by
    rw [abs_mul]
    calc |f y - f x| * |g'| ≤ |f y - f x| * (|g'| + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (ε / (3 * (|g'| + 1))) * (|g'| + 1) := mul_lt_mul_of_pos_right hfy2 (by positivity)
      _ = ε / 3 := by field_simp [show |g'| + 1 ≠ 0 by positivity]
  have htri1 := abs_add_le (((f y - f x) / (y - x) - f') * g x + f y * ((g y - g x) / (y - x) - g')) ((f y - f x) * g')
  have htri2 := abs_add_le (((f y - f x) / (y - x) - f') * g x) (f y * ((g y - g x) / (y - x) - g'))
  linarith

lemma isDeriv_pow (n : ℕ) (x : ℝ) : IsDeriv (fun t => t ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
  induction n with
  | zero => simpa using isDeriv_const 1 x
  | succ k ih =>
    have hfun : (fun t : ℝ => t ^ (k + 1)) = fun t => t ^ k * t := by funext t; rw [pow_succ]
    rw [hfun]
    have hm := isDeriv_mul ih (isDeriv_id x)
    have hval : (k : ℝ) * x ^ (k - 1) * x + x ^ k * 1 = ((k + 1 : ℕ) : ℝ) * x ^ k := by
      cases k with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel]; push_cast; rw [pow_succ]; ring
    rw [hval] at hm
    rwa [Nat.add_sub_cancel]

lemma isDeriv_comp {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : IsDeriv f f' (g x)) (hg : IsDeriv g g' x) :
    IsDeriv (fun t => f (g t)) (f' * g') x := by
  intro ε hε
  have hgc := Metric.continuousAt_iff.mp (isDeriv_continuousAt hg)
  obtain ⟨δf, hδf, hf1⟩ := hf (ε / (2 * (|g'| + 1))) (div_pos hε (by positivity))
  obtain ⟨δg_cont, hδg_cont, hg_cont⟩ := hgc δf hδf
  obtain ⟨δg1, hδg1, hg1⟩ := hg 1 one_pos
  obtain ⟨δg2, hδg2, hg2⟩ := hg (ε / (2 * (|f'| + 1))) (div_pos hε (by positivity))
  refine ⟨min δg_cont (min δg1 δg2), lt_min hδg_cont (lt_min hδg1 hδg2), fun y hy0 hyd => ?_⟩
  have hne : y - x ≠ 0 := abs_pos.mp hy0
  have hgy_near : |g y - g x| < δf := by
    simpa [Real.dist_eq] using hg_cont (by simpa [Real.dist_eq] using lt_of_lt_of_le hyd (min_le_left _ _))
  have h1 := hg1 y hy0 (lt_of_lt_of_le hyd (le_trans (min_le_right _ _) (min_le_left _ _)))
  have h2 := hg2 y hy0 (lt_of_lt_of_le hyd (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hgq_le : |(g y - g x) / (y - x)| ≤ |g'| + 1 := by
    have := abs_sub_abs_le_abs_sub ((g y - g x) / (y - x)) g'; linarith
  by_cases hgy : g y = g x
  · dsimp only; rw [hgy, sub_self, zero_div, zero_sub, abs_neg]
    have h0 : |0 - g'| < ε / (2 * (|f'| + 1)) := by rw [hgy, sub_self, zero_div] at h2; exact h2
    rw [zero_sub, abs_neg] at h0; rw [abs_mul]
    calc |f'| * |g'| ≤ (|f'| + 1) * |g'| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (|f'| + 1) * (ε / (2 * (|f'| + 1))) := mul_lt_mul_of_pos_left h0 (by positivity)
      _ = ε / 2 := by field_simp [show |f'| + 1 ≠ 0 by positivity]
      _ < ε := by linarith
  · have hgy_pos : 0 < |g y - g x| := abs_pos.mpr (sub_ne_zero.mpr hgy)
    have hf_est := hf1 (g y) hgy_pos hgy_near
    have hrew : (f (g y) - f (g x)) / (y - x) - f' * g' =
        ((f (g y) - f (g x)) / (g y - g x) - f') * ((g y - g x) / (y - x)) +
        f' * ((g y - g x) / (y - x) - g') := by
      have hgyne : g y - g x ≠ 0 := sub_ne_zero.mpr hgy; field_simp; ring
    rw [hrew]
    have ht1 : |((f (g y) - f (g x)) / (g y - g x) - f') * ((g y - g x) / (y - x))| < ε / 2 := by
      rw [abs_mul]
      calc |(f (g y) - f (g x)) / (g y - g x) - f'| * |(g y - g x) / (y - x)|
          ≤ |(f (g y) - f (g x)) / (g y - g x) - f'| * (|g'| + 1) := mul_le_mul_of_nonneg_left hgq_le (abs_nonneg _)
        _ < (ε / (2 * (|g'| + 1))) * (|g'| + 1) := mul_lt_mul_of_pos_right hf_est (by positivity)
        _ = ε / 2 := by field_simp [show |g'| + 1 ≠ 0 by positivity]
    have ht2 : |f' * ((g y - g x) / (y - x) - g')| < ε / 2 := by
      rw [abs_mul]
      calc |f'| * |(g y - g x) / (y - x) - g'|
          ≤ (|f'| + 1) * |(g y - g x) / (y - x) - g'| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (|f'| + 1) * (ε / (2 * (|f'| + 1))) := mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ε / 2 := by field_simp [show |f'| + 1 ≠ 0 by positivity]
    have htri := abs_add_le (((f (g y) - f (g x)) / (g y - g x) - f') * ((g y - g x) / (y - x)))
      (f' * ((g y - g x) / (y - x) - g'))
    linarith

lemma isDeriv_log {x : ℝ} (hx : 0 < x) : IsDeriv Real.log x⁻¹ x := by
  intro ε hε
  refine ⟨min (x / 2) (ε * x ^ 2 / 2), lt_min (by positivity) (by positivity), fun y hy0 hyd => ?_⟩
  have hd1 : |y - x| < x / 2 := lt_of_lt_of_le hyd (min_le_left _ _)
  have hd2 : |y - x| < ε * x ^ 2 / 2 := lt_of_lt_of_le hyd (min_le_right _ _)
  have hy_pos : x / 2 < y := by have := (abs_lt.mp hd1).1; linarith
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
    rcases lt_or_gt_of_ne (abs_pos.mp hy0) with hneg | hpos
    · have h1 : x⁻¹ ≤ (Real.log y - Real.log x) / (y - x) := by
        rw [le_div_iff_of_neg hneg]; have : x⁻¹ * (y - x) = (y - x) / x := by field_simp [hx.ne']
        linarith
      have h2 : (Real.log y - Real.log x) / (y - x) ≤ y⁻¹ := by
        rw [div_le_iff_of_neg hneg]; have : y⁻¹ * (y - x) = (y - x) / y := by field_simp [hy0'.ne']
        linarith
      rw [abs_of_nonneg (by linarith), abs_of_neg hneg]
      have : y⁻¹ - x⁻¹ = -(y - x) / (x * y) := by field_simp [hx.ne', hy0'.ne']; ring
      linarith
    · have h1 : y⁻¹ ≤ (Real.log y - Real.log x) / (y - x) := by
        rw [le_div_iff₀ hpos]; have : y⁻¹ * (y - x) = (y - x) / y := by field_simp [hy0'.ne']
        linarith
      have h2 : (Real.log y - Real.log x) / (y - x) ≤ x⁻¹ := by
        rw [div_le_iff₀ hpos]; have : x⁻¹ * (y - x) = (y - x) / x := by field_simp [hx.ne']
        linarith
      rw [abs_of_nonpos (by linarith), abs_of_pos hpos]
      have : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by field_simp [hx.ne', hy0'.ne']
      linarith
  calc |(Real.log y - Real.log x) / (y - x) - x⁻¹| ≤ |y - x| / (x * y) := hbound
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
  have hsimp : 1 * Real.log x + x * x⁻¹ = Real.log x + 1 := by rw [one_mul, mul_inv_cancel₀ hx.ne']
  rwa [hsimp] at h

lemma isDeriv_congr_nhds {f g : ℝ → ℝ} {f' x : ℝ} (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (heq : ∀ y, |y - x| < δ₀ → f y = g y) (hf : IsDeriv f f' x) :
    IsDeriv g f' x := by
  intro ε hε
  obtain ⟨δ, hδ, hf1⟩ := hf ε hε
  refine ⟨min δ δ₀, lt_min hδ hδ₀, fun y hy0 hyd => ?_⟩
  rw [← heq x (by simpa using hδ₀), ← heq y (lt_of_lt_of_le hyd (min_le_right _ _))]
  exact hf1 y hy0 (lt_of_lt_of_le hyd (min_le_left _ _))

theorem monotone_of_isDeriv_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x, a < x → x < b → ∃ f' : ℝ, 0 ≤ f' ∧ IsDeriv f f' x) :
    f a ≤ f b := by
  -- Extend from interior `(a, b)` cleanly by shrinking `[a, b - δ]`!
  -- Actually `isCompact_Icc.exists_isMinOn` on `[a, b']` for `b' ∈ (a, b)` needs `hderiv` on `(a, b']`!
  apply le_of_forall_pos_le_add
  intro ε hε
  rcases eq_or_lt_of_le hab with rfl | hlt
  · linarith
  obtain ⟨δb, hδb, hb_near⟩ := Metric.continuousOn_iff.mp hcont b ⟨hab, le_rfl⟩ (ε / 2) (by linarith)
  set b' := max ((a + b) / 2) (b - δb / 2)
  have hab' : a < b' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hb'b : b' < b := max_lt (by linarith) (by linarith)
  have hfb' : f b' ≤ f b + ε / 2 := by
    have hdist : dist b' b < δb := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : b - δb / 2 ≤ b' := le_max_right _ _
      linarith
    have := hb_near b' ⟨hab'.le, hb'b.le⟩ hdist
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
  -- Now prove `f a ≤ f b' + ε / 2` on `[a, b']` where EVERY `c ∈ (a, b']` lies in `(a, b)`!
  set ε' := (ε / 2) / (b' - a)
  have hε' : 0 < ε' := div_pos (by linarith) (by linarith)
  set g : ℝ → ℝ := fun x => f x + ε' * x
  have hg_cont : ContinuousOn g (Set.Icc a b') :=
    (hcont.mono (Set.Icc_subset_Icc_right hb'b.le)).add (continuousOn_const.mul continuousOn_id)
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab'.le) hg_cont
  have hca : c = a := by
    by_contra hne
    have hca_lt : a < c := lt_of_le_of_ne hc_mem.1 (Ne.symm hne)
    obtain ⟨f', hf'0, hfd⟩ := hderiv c hca_lt (lt_of_le_of_lt hc_mem.2 hb'b)
    have hgd : IsDeriv g (f' + ε') c := by
      have hlin := isDeriv_const_mul ε' (isDeriv_id c)
      simpa [g, mul_one] using isDeriv_add hfd hlin
    obtain ⟨δ, hδ, hg1⟩ := hgd ((f' + ε') / 2) (by linarith)
    set step := min (δ / 2) ((c - a) / 2)
    have hstep_pos : 0 < step := lt_min (by linarith) (by linarith)
    set y := c - step
    have hy_mem : y ∈ Set.Icc a b' :=
      ⟨by have : step ≤ (c - a) / 2 := min_le_right _ _; linarith, by linarith [hc_mem.2]⟩
    have hyc : y - c = -step := by simp [y]
    have hy0 : 0 < |y - c| := by rw [hyc, abs_neg, abs_of_pos hstep_pos]; exact hstep_pos
    have hyd : |y - c| < δ := by
      rw [hyc, abs_neg, abs_of_pos hstep_pos]; have : step ≤ δ / 2 := min_le_left _ _; linarith
    have hq_pos : 0 < (g y - g c) / (y - c) := by linarith [(abs_lt.mp (hg1 y hy0 hyd)).1]
    have hgy_lt : g y < g c := by
      have := (lt_div_iff_of_neg (show y - c < 0 by linarith)).mp hq_pos; linarith
    have hgc_le : g c ≤ g y := hc_min hy_mem
    linarith
  have hgab' : g a ≤ g b' := by rw [← hca]; exact hc_min ⟨hab'.le, le_rfl⟩
  have hdiff : ε' * (b' - a) = ε / 2 := div_mul_cancel₀ (ε / 2) (by linarith)
  simp only [g] at hgab'
  linarith

noncomputable def entG (x : ℝ) : ℝ := if x = 0 then 0 else x * Real.log x

lemma entG_zero : entG 0 = 0 := by simp [entG]
lemma entG_one : entG 1 = 0 := by simp [entG]
lemma entG_of_pos {x : ℝ} (hx : 0 < x) : entG x = x * Real.log x := by simp [entG, hx.ne']

lemma entG_continuousOn_Ici : ContinuousOn entG (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · refine ⟨min (1 / 2) ((ε / 3) ^ 2), lt_min (by norm_num) (by positivity), fun y hy hyd => ?_⟩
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
  · have hd : IsDeriv entG (Real.log x + 1) x :=
      isDeriv_congr_nhds (x / 2) (by linarith)
        (fun y hy => (entG_of_pos (by have := (abs_lt.mp hy).1; linarith)).symm) (isDeriv_xlogx hx_pos)
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (isDeriv_continuousAt hd) ε hε
    exact ⟨δ, hδ, fun y _ hyd => hcont hyd⟩

noncomputable def binEnt (p : ℝ) : ℝ := -(entG p + entG (1 - p))

lemma binEnt_zero : binEnt 0 = 0 := by simp [binEnt, entG_zero, entG_one]
lemma binEnt_one : binEnt 1 = 0 := by simp [binEnt, entG_zero, entG_one]

lemma binEnt_of_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binEnt p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  simp only [binEnt, entG_of_pos hp0, entG_of_pos (show 0 < 1 - p by linarith)]; ring

lemma binEnt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEnt p := by
  rcases eq_or_lt_of_le hp0 with rfl | h0
  · simp [binEnt_zero]
  rcases eq_or_lt_of_le hp1 with rfl | h1
  · simp [binEnt_one]
  rw [binEnt_of_Ioo h0 h1]
  have l1 : Real.log p ≤ 0 := Real.log_nonpos h0.le h1.le
  have l2 : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  nlinarith

lemma binEnt_continuousOn : ContinuousOn binEnt (Set.Icc 0 1) := by
  unfold binEnt
  have h1 : ContinuousOn entG (Set.Icc 0 1) :=
    entG_continuousOn_Ici.mono (fun x hx => Set.mem_Ici.mpr hx.1)
  have h2 : ContinuousOn (fun x => entG (1 - x)) (Set.Icc 0 1) :=
    entG_continuousOn_Ici.comp (continuousOn_const.sub continuousOn_id)
      (fun x hx => Set.mem_Ici.mpr (by linarith [hx.2]))
  exact (h1.add h2).neg

/-! ### Section 2: Elementary Analytic Inequalities for Lemma 4 -/

private lemma atanh_lower_5 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) := by
  set L : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * (u + u ^ 3 / 3 + u ^ 5 / 5)
  have hL_der : ∀ u, 0 < u → u < t → IsDeriv L (2 * u ^ 6 / (1 - u ^ 2)) u := by
    intro u hu0 hut
    have hu1 : u < 1 := lt_trans hut ht1
    have hd1 := isDeriv_comp (f := Real.log) (g := fun v => 1 + v) (isDeriv_log (by linarith))
      (by simpa using isDeriv_add (isDeriv_const 1 u) (isDeriv_id u))
    have hd2 := isDeriv_comp (f := Real.log) (g := fun v => 1 - v) (isDeriv_log (by linarith))
      (by have h := isDeriv_sub (isDeriv_const 1 u) (isDeriv_id u); rwa [zero_sub] at h)
    have hd3 : IsDeriv (fun v => 2 * (v + v ^ 3 / 3 + v ^ 5 / 5)) (2 * (1 + u ^ 2 + u ^ 4)) u := by
      have hp3 := isDeriv_const_mul (1 / 3 : ℝ) (isDeriv_pow 3 u)
      have hp5 := isDeriv_const_mul (1 / 5 : ℝ) (isDeriv_pow 5 u)
      have hsum := isDeriv_add (isDeriv_add (isDeriv_id u) hp3) hp5
      have hmul := isDeriv_const_mul 2 hsum
      have hfun : (fun v : ℝ => 2 * (v + (1 / 3 : ℝ) * v ^ 3 + (1 / 5 : ℝ) * v ^ 5)) =
          fun v => 2 * (v + v ^ 3 / 3 + v ^ 5 / 5) := by funext v; ring
      have hval : 2 * (1 + 1 / 3 * ((3 : ℕ) * u ^ (3 - 1)) + 1 / 5 * ((5 : ℕ) * u ^ (5 - 1))) = 2 * (1 + u ^ 2 + u ^ 4) := by
        norm_num; ring
      rw [hfun, hval] at hmul; exact hmul
    have hall := isDeriv_sub (isDeriv_sub hd1 hd2) hd3
    have hval : (1 + u)⁻¹ * 1 - (1 - u)⁻¹ * -1 - 2 * (1 + u ^ 2 + u ^ 4) = 2 * u ^ 6 / (1 - u ^ 2) := by
      have h1 : 1 + u ≠ 0 := by linarith
      have h2 : 1 - u ≠ 0 := by linarith
      have h3 : 1 - u ^ 2 ≠ 0 := by nlinarith
      field_simp; ring
    rwa [hval] at hall
  have hL_cont : ContinuousOn L (Set.Icc 0 t) := by
    have hc1 : ContinuousOn (fun u => Real.log (1 + u)) (Set.Icc 0 t) := fun u hu =>
      (isDeriv_continuousAt (isDeriv_comp (f := Real.log) (g := fun v => 1 + v)
        (isDeriv_log (by linarith [hu.1])) (by simpa using isDeriv_add (isDeriv_const 1 u) (isDeriv_id u)))).continuousWithinAt
    have hc2 : ContinuousOn (fun u => Real.log (1 - u)) (Set.Icc 0 t) := fun u hu =>
      (isDeriv_continuousAt (isDeriv_comp (f := Real.log) (g := fun v => 1 - v)
        (isDeriv_log (by linarith [hu.2])) (by have h := isDeriv_sub (isDeriv_const 1 u) (isDeriv_id u); rwa [zero_sub] at h))).continuousWithinAt
    have hc3 : ContinuousOn (fun u => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5)) (Set.Icc 0 t) :=
      continuousOn_const.mul ((continuousOn_id.add ((continuousOn_id.pow 3).div_const 3)).add
        ((continuousOn_id.pow 5).div_const 5))
    exact (hc1.sub hc2).sub hc3
  have hL0 : L 0 = 0 := by simp [L]
  have hLt := monotone_of_isDeriv_nonneg ht0 hL_cont
    (fun u hu0 hut => ⟨2 * u ^ 6 / (1 - u ^ 2),
      div_nonneg (by positivity) (by nlinarith [lt_trans hut ht1]), hL_der u hu0 hut⟩)
  rw [Real.log_div (by linarith) (by linarith)]
  simp only [L] at hLt hL0; linarith

private lemma atanh_upper_5 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
  set U : ℝ → ℝ := fun u => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / (7 * (1 - t ^ 2))) -
    (Real.log (1 + u) - Real.log (1 - u))
  have hU_der : ∀ u, 0 < u → u < t →
      IsDeriv U (2 * u ^ 6 / (1 - t ^ 2) - 2 * u ^ 6 / (1 - u ^ 2)) u := by
    intro u hu0 hut
    have hu1 : u < 1 := lt_trans hut ht1
    have hd1 := isDeriv_comp (f := Real.log) (g := fun v => 1 + v) (isDeriv_log (by linarith))
      (by simpa using isDeriv_add (isDeriv_const 1 u) (isDeriv_id u))
    have hd2 := isDeriv_comp (f := Real.log) (g := fun v => 1 - v) (isDeriv_log (by linarith))
      (by have h := isDeriv_sub (isDeriv_const 1 u) (isDeriv_id u); rwa [zero_sub] at h)
    have hd3 : IsDeriv (fun v => 2 * (v + v ^ 3 / 3 + v ^ 5 / 5 + v ^ 7 / (7 * (1 - t ^ 2))))
        (2 * (1 + u ^ 2 + u ^ 4) + 2 * u ^ 6 / (1 - t ^ 2)) u := by
      have hp3 := isDeriv_const_mul (1 / 3 : ℝ) (isDeriv_pow 3 u)
      have hp5 := isDeriv_const_mul (1 / 5 : ℝ) (isDeriv_pow 5 u)
      have hp7 := isDeriv_const_mul (1 / (7 * (1 - t ^ 2))) (isDeriv_pow 7 u)
      have hmul := isDeriv_const_mul 2 (isDeriv_add (isDeriv_add (isDeriv_add (isDeriv_id u) hp3) hp5) hp7)
      have hfun : (fun v : ℝ => 2 * (v + (1 / 3 : ℝ) * v ^ 3 + (1 / 5 : ℝ) * v ^ 5 +
            1 / (7 * (1 - t ^ 2)) * v ^ 7)) =
          fun v => 2 * (v + v ^ 3 / 3 + v ^ 5 / 5 + v ^ 7 / (7 * (1 - t ^ 2))) := by funext v; ring
      have hval : 2 * (1 + 1 / 3 * ((3 : ℕ) * u ^ (3 - 1)) + 1 / 5 * ((5 : ℕ) * u ^ (5 - 1)) +
            1 / (7 * (1 - t ^ 2)) * ((7 : ℕ) * u ^ (7 - 1))) =
          2 * (1 + u ^ 2 + u ^ 4) + 2 * u ^ 6 / (1 - t ^ 2) := by
        have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith
        norm_num
        field_simp [h1t]
      rw [hfun, hval] at hmul; exact hmul
    have hall := isDeriv_sub hd3 (isDeriv_sub hd1 hd2)
    have hval : 2 * (1 + u ^ 2 + u ^ 4) + 2 * u ^ 6 / (1 - t ^ 2) - ((1 + u)⁻¹ * 1 - (1 - u)⁻¹ * -1) =
        2 * u ^ 6 / (1 - t ^ 2) - 2 * u ^ 6 / (1 - u ^ 2) := by
      have h1 : 1 + u ≠ 0 := by linarith
      have h2 : 1 - u ≠ 0 := by linarith
      have h3 : 1 - u ^ 2 ≠ 0 := by nlinarith
      have h4 : 1 - t ^ 2 ≠ 0 := by nlinarith
      field_simp; ring
    rwa [hval] at hall
  have hU_cont : ContinuousOn U (Set.Icc 0 t) := by
    have hc1 : ContinuousOn (fun u => Real.log (1 + u)) (Set.Icc 0 t) := fun u hu =>
      (isDeriv_continuousAt (isDeriv_comp (f := Real.log) (g := fun v => 1 + v)
        (isDeriv_log (by linarith [hu.1])) (by simpa using isDeriv_add (isDeriv_const 1 u) (isDeriv_id u)))).continuousWithinAt
    have hc2 : ContinuousOn (fun u => Real.log (1 - u)) (Set.Icc 0 t) := fun u hu =>
      (isDeriv_continuousAt (isDeriv_comp (f := Real.log) (g := fun v => 1 - v)
        (isDeriv_log (by linarith [hu.2])) (by have h := isDeriv_sub (isDeriv_const 1 u) (isDeriv_id u); rwa [zero_sub] at h))).continuousWithinAt
    have hc3 : ContinuousOn (fun u => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / (7 * (1 - t ^ 2)))) (Set.Icc 0 t) := by
      have hc : Continuous (fun u : ℝ => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / (7 * (1 - t ^ 2)))) :=
        continuous_const.mul (((continuous_id.add ((continuous_pow 3).div_const 3)).add
          ((continuous_pow 5).div_const 5)).add ((continuous_pow 7).div_const (7 * (1 - t ^ 2))))
      exact hc.continuousOn
    exact hc3.sub (hc1.sub hc2)
  have hU0 : U 0 = 0 := by simp [U]
  have hUt := monotone_of_isDeriv_nonneg ht0 hU_cont
    (fun u hu0 hut => ⟨2 * u ^ 6 / (1 - t ^ 2) - 2 * u ^ 6 / (1 - u ^ 2), by
      have h1 : 0 < 1 - t ^ 2 := by nlinarith
      have h2 : 1 - t ^ 2 ≤ 1 - u ^ 2 := by nlinarith
      have hle := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * u ^ 6) h1 h2
      linarith, hU_der u hu0 hut⟩)
  rw [Real.log_div (by linarith) (by linarith)]
  simp only [U] at hUt hU0; linarith

/-- `log 2` certified bounds: `693/1000 ≤ log 2 ≤ 694/1000` (from `log 2 = 2 atanh(1/3)`). -/
lemma log_two_bounds : (693 / 1000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (694 / 1000 : ℝ) := by
  have hr : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
  have hlo := atanh_lower_5 (t := 1 / 3) (by norm_num) (by norm_num)
  have hhi := atanh_upper_5 (t := 1 / 3) (by norm_num) (by norm_num)
  rw [hr] at hlo hhi
  constructor <;> linarith

/-- `Real.log 50 ≥ 7 / 2`, `Real.log 150 ≥ 5`, and `Real.log 150 ≤ 6`. -/
lemma log_50_150_bounds :
    (7 / 2 : ℝ) ≤ Real.log 50 ∧ (5 : ℝ) ≤ Real.log 150 ∧ Real.log 150 ≤ 6 := by
  have h2 := log_two_bounds
  refine ⟨?_, ?_, ?_⟩
  · -- `50 = 32 * (25/16) = 2^5 * (25/16)`, and `log(25/16) ≥ 1 - 16/25 = 9/25 = 0.36`!
    have h50 : Real.log 50 = 5 * Real.log 2 + Real.log (25 / 16) := by
      have : (50 : ℝ) = 2 ^ 5 * (25 / 16) := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hrem := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 25 / 16 by norm_num)
    norm_num at hrem
    linarith
  · -- `150 = 128 * (75/64) = 2^7 * (75/64)`, and `log(75/64) = log((1 + 11/139)/(1 - 11/139)) ≥ 22/139`!
    have h150 : Real.log 150 = 7 * Real.log 2 + Real.log (75 / 64) := by
      have : (150 : ℝ) = 2 ^ 7 * (75 / 64) := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    -- `log(75/64) = log(139/128) - log(128/139)`? Even simpler: `log(75/64) = 2 * log(√(75/64)) ≥ 2 * (1 - 8/√75)`:
    -- Or `log(75/64) ≥ 2 * (11/139)`: `log((1+u)/(1-u)) ≥ 2u` for `u = 11/139` (`log(1+u) ≥ u/(1+u)` and `-log(1-u) ≥ u/(1-u)`? Wait: `u/(1+u) + u = ...`, or `1 - 1/(1+u) + 1 - (1-u) = u/(1+u) + u` — better: `log(75/64) = log(75/70) + log(70/64)`!)
    have hsplit : Real.log (75 / 64) = Real.log (75 / 70) + Real.log (70 / 64) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have ha := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 75 / 70 by norm_num)
    have hb := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 70 / 64 by norm_num)
    norm_num at ha hb
    linarith
  · -- `150 ≤ 2^8 = 256`, so `log 150 ≤ 8 * log 2 ≤ 8 * 0.694 = 5.552 ≤ 6`!
    have hle : Real.log 150 ≤ Real.log (2 ^ 8) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hle; push_cast at hle; linarith

/-- Elementary bound: `-log(1 - r) ≥ r + r^2 / 2` for `r ∈ [0, 1)`. -/
lemma neg_log_one_sub_ge_quad {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    r + r ^ 2 / 2 ≤ -Real.log (1 - r) := by
  set f : ℝ → ℝ := fun u => -Real.log (1 - u) - u - u ^ 2 / 2
  have hf_der : ∀ u, 0 < u → u < r → IsDeriv f (u ^ 2 / (1 - u)) u := by
    intro u hu0 hur
    have hu1 : u < 1 := lt_trans hur hr1
    have hd1 := isDeriv_neg (isDeriv_comp (f := Real.log) (g := fun v => 1 - v)
      (isDeriv_log (by linarith))
      (by have h := isDeriv_sub (isDeriv_const 1 u) (isDeriv_id u); rwa [zero_sub] at h))
    have hd2 := isDeriv_id u
    have hd3 := isDeriv_const_mul (1 / 2 : ℝ) (isDeriv_pow 2 u)
    have hfun : (fun v : ℝ => -Real.log (1 - v) - v - (1 / 2 : ℝ) * v ^ 2) = f := by
      funext v; simp only [f]; ring
    have hall := isDeriv_sub (isDeriv_sub hd1 hd2) hd3
    rw [hfun] at hall
    have hval : -((1 - u)⁻¹ * -1) - 1 - 1 / 2 * ((2 : ℕ) * u ^ (2 - 1)) = u ^ 2 / (1 - u) := by
      have : 1 - u ≠ 0 := by linarith
      norm_num; field_simp; ring
    rw [hval] at hall; exact hall
  have hf_cont : ContinuousOn f (Set.Icc 0 r) := by
    have hc1 : ContinuousOn (fun u => -Real.log (1 - u)) (Set.Icc 0 r) := fun u hu =>
      (isDeriv_continuousAt (isDeriv_neg (isDeriv_comp (f := Real.log) (g := fun v => 1 - v)
        (isDeriv_log (by linarith [hu.2, hr1]))
        (by have h := isDeriv_sub (isDeriv_const 1 u) (isDeriv_id u); rwa [zero_sub] at h)))).continuousWithinAt
    exact (hc1.sub continuousOn_id).sub ((continuousOn_id.pow 2).div_const 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hfr := monotone_of_isDeriv_nonneg hr0 hf_cont
    (fun u hu0 hur => ⟨u ^ 2 / (1 - u), div_nonneg (sq_nonneg u) (by linarith [lt_trans hur hr1]),
      hf_der u hu0 hur⟩)
  rw [hf0] at hfr; simp only [f] at hfr; linarith

/-- **Lemma 4.1 Core Bound**: For `a ∈ (0, 1)` and `w ∈ [0, 1]`, with `v = a * (1 - a)`:
`binEnt w + 3 * d_bin(w ‖ a) ≥ (5 / 2) * v`. -/
theorem binEnt_add_three_kl_ge {w a : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ha0 : 0 < a) (ha1 : a < 1) :
    (5 / 2 : ℝ) * (a * (1 - a)) ≤
      binEnt w + 3 * ((if w = 0 then 0 else w * Real.log (w / a)) +
        (if 1 - w = 0 then 0 else (1 - w) * Real.log ((1 - w) / (1 - a)))) := by
  set Z := a * Real.sqrt a + (1 - a) * Real.sqrt (1 - a)
  have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0.le
  have h1a_sq : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hZ_pos : 0 < Z := by
    have h1 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
    have h2 : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.mpr (by linarith)
    simp only [Z]; positivity
  -- Step 1: `binEnt w + 3 * d_bin(w ‖ a) ≥ -2 * log Z` via binary KL nonnegativity `kl(w ‖ a^(3/2)/Z) ≥ 0`!
  set q0 := a * Real.sqrt a / Z
  set q1 := (1 - a) * Real.sqrt (1 - a) / Z
  have hq0_pos : 0 < q0 := div_pos (mul_pos ha0 (Real.sqrt_pos.mpr ha0)) hZ_pos
  have hq1_pos : 0 < q1 := div_pos (mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))) hZ_pos
  have hq_sum : q0 + q1 = 1 := by simp only [q0, q1, Z]; field_simp [hZ_pos.ne']
  -- Gibbs inequality: `w * log(w / q0) + (1 - w) * log((1 - w) / q1) ≥ 0`!
  have hkl_nn : 0 ≤ (if w = 0 then 0 else w * Real.log (w / q0)) +
      (if 1 - w = 0 then 0 else (1 - w) * Real.log ((1 - w) / q1)) := by
    have ht1 : w - q0 ≤ if w = 0 then 0 else w * Real.log (w / q0) := by
      rcases eq_or_lt_of_le hw0 with rfl | hw_pos
      · simp; linarith
      · simp only [hw_pos.ne', ↓reduceIte]
        have h := Real.log_le_sub_one_of_pos (div_pos hq0_pos hw_pos)
        rw [Real.log_div hq0_pos.ne' hw_pos.ne'] at h
        have hm := mul_le_mul_of_nonneg_left h hw_pos.le
        have h1 : w * (q0 / w - 1) = q0 - w := by field_simp [hw_pos.ne']
        rw [Real.log_div hw_pos.ne' hq0_pos.ne']; linarith
    have ht2 : (1 - w) - q1 ≤ if 1 - w = 0 then 0 else (1 - w) * Real.log ((1 - w) / q1) := by
      rcases eq_or_lt_of_le (show 0 ≤ 1 - w by linarith) with h0 | h1w_pos
      · rw [← h0]; simp; linarith
      · simp only [h1w_pos.ne', ↓reduceIte]
        have h := Real.log_le_sub_one_of_pos (div_pos hq1_pos h1w_pos)
        rw [Real.log_div hq1_pos.ne' h1w_pos.ne'] at h
        have hm := mul_le_mul_of_nonneg_left h h1w_pos.le
        have h1 : (1 - w) * (q1 / (1 - w) - 1) = q1 - (1 - w) := by field_simp [h1w_pos.ne']
        rw [Real.log_div h1w_pos.ne' hq1_pos.ne']; linarith
    linarith
  have hlog_q0 : Real.log q0 = (3 / 2 : ℝ) * Real.log a - Real.log Z := by
    have hsq : Real.log (Real.sqrt a) = (1 / 2 : ℝ) * Real.log a := by
      have : Real.log a = 2 * Real.log (Real.sqrt a) := by
        conv_lhs => rw [← ha_sq]
        rw [Real.log_pow]; push_cast; ring
      linarith
    simp only [q0]
    rw [Real.log_div (by positivity) hZ_pos.ne', Real.log_mul ha0.ne' (Real.sqrt_pos.mpr ha0).ne', hsq]
    ring
  have hlog_q1 : Real.log q1 = (3 / 2 : ℝ) * Real.log (1 - a) - Real.log Z := by
    have hsq : Real.log (Real.sqrt (1 - a)) = (1 / 2 : ℝ) * Real.log (1 - a) := by
      have : Real.log (1 - a) = 2 * Real.log (Real.sqrt (1 - a)) := by
        conv_lhs => rw [← h1a_sq]
        rw [Real.log_pow]; push_cast; ring
      linarith
    simp only [q1]
    rw [Real.log_div (by positivity) hZ_pos.ne',
      Real.log_mul (by linarith) (Real.sqrt_pos.mpr (by linarith)).ne', hsq]
    ring
  have hstep1 : -2 * Real.log Z ≤
      binEnt w + 3 * ((if w = 0 then 0 else w * Real.log (w / a)) +
        (if 1 - w = 0 then 0 else (1 - w) * Real.log ((1 - w) / (1 - a)))) := by
    have heq_w : (if w = 0 then 0 else w * Real.log (w / q0)) =
        entG w - w * Real.log q0 := by
      by_cases hw : w = 0
      · simp [hw, entG_zero]
      · simp only [hw, ↓reduceIte, entG]; rw [Real.log_div hw hq0_pos.ne']; ring
    have heq_1w : (if 1 - w = 0 then 0 else (1 - w) * Real.log ((1 - w) / q1)) =
        entG (1 - w) - (1 - w) * Real.log q1 := by
      by_cases hw : 1 - w = 0
      · simp [hw, entG_zero]
      · simp only [hw, ↓reduceIte, entG]; rw [Real.log_div hw hq1_pos.ne']; ring
    have heq_wa : (if w = 0 then 0 else w * Real.log (w / a)) = entG w - w * Real.log a := by
      by_cases hw : w = 0
      · simp [hw, entG_zero]
      · simp only [hw, ↓reduceIte, entG]; rw [Real.log_div hw ha0.ne']; ring
    have heq_1wa : (if 1 - w = 0 then 0 else (1 - w) * Real.log ((1 - w) / (1 - a))) =
        entG (1 - w) - (1 - w) * Real.log (1 - a) := by
      by_cases hw : 1 - w = 0
      · simp [hw, entG_zero]
      · simp only [hw, ↓reduceIte, entG]; rw [Real.log_div hw (by linarith)]; ring
    rw [heq_w, heq_1w, hlog_q0, hlog_q1] at hkl_nn
    rw [heq_wa, heq_1wa]
    unfold binEnt
    linarith
  -- Step 2: `Z^2 = 1 - 3 v + 2 v √v` where `v = a(1 - a) ∈ (0, 1/4]`, so `-2 log Z = -log(1 - r) ≥ (5/2) v`!
  set v := a * (1 - a)
  have hv_pos : 0 < v := mul_pos ha0 (by linarith)
  have hv_le : v ≤ 1 / 4 := by
    have : 0 ≤ (a - 1 / 2) ^ 2 := sq_nonneg _
    simp only [v]; linarith
  have hsqv : Real.sqrt v = Real.sqrt a * Real.sqrt (1 - a) := Real.sqrt_mul ha0.le (1 - a)
  have hZ2 : Z ^ 2 = 1 - (3 * v - 2 * v * Real.sqrt v) := by
    have h1 : (a * Real.sqrt a) ^ 2 = a ^ 3 := by rw [mul_pow, ha_sq]; ring
    have h2 : ((1 - a) * Real.sqrt (1 - a)) ^ 2 = (1 - a) ^ 3 := by rw [mul_pow, h1a_sq]; ring
    have h3 : (a * Real.sqrt a) * ((1 - a) * Real.sqrt (1 - a)) = v * Real.sqrt v := by
      rw [hsqv]; simp only [v]; ring
    have h4 : Z ^ 2 = (a * Real.sqrt a) ^ 2 + ((1 - a) * Real.sqrt (1 - a)) ^ 2 +
        2 * ((a * Real.sqrt a) * ((1 - a) * Real.sqrt (1 - a))) := by simp only [Z]; ring
    rw [h4, h1, h2, h3]; simp only [v]; ring
  set r := 3 * v - 2 * v * Real.sqrt v
  have hsqv_le : Real.sqrt v ≤ 1 / 2 := by
    have h := Real.sqrt_le_sqrt hv_le
    rwa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hr_ge : 2 * v ≤ r := by simp only [r]; nlinarith
  have hr_lt1 : r < 1 := by
    have hZ2_pos : 0 < Z ^ 2 := sq_pos_of_pos hZ_pos
    linarith
  have hlogZ2 : -2 * Real.log Z = -Real.log (1 - r) := by
    have : Real.log (Z ^ 2) = 2 * Real.log Z := by rw [Real.log_pow]; push_cast; ring
    rw [← hZ2]; linarith
  have hquad := neg_log_one_sub_ge_quad (by linarith) hr_lt1
  have hr_alg : (5 / 2 : ℝ) * v ≤ r + r ^ 2 / 2 := by
    have hr2 : 2 * v ^ 2 ≤ r ^ 2 / 2 := by nlinarith
    have hsq_id : 3 - 2 * Real.sqrt v + 2 * v - 5 / 2 = 2 * (Real.sqrt v - 1 / 2) ^ 2 := by
      have : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
      nlinarith
    have h3 : (5 / 2 : ℝ) * v ≤ v * (3 - 2 * Real.sqrt v) + 2 * v ^ 2 := by
      have : v * (3 - 2 * Real.sqrt v) + 2 * v ^ 2 - (5 / 2) * v = v * (3 - 2 * Real.sqrt v + 2 * v - 5 / 2) := by ring
      rw [hsq_id] at this
      have hnn : 0 ≤ v * (2 * (Real.sqrt v - 1 / 2) ^ 2) := by positivity
      linarith
    have hr_fac : r = v * (3 - 2 * Real.sqrt v) := by simp only [r]; ring
    linarith
  linarith

/-- **Lemma 4.2a (1D Diagonal Entropy Bound)**:
For all `x ∈ [0, 1]`, `(1 - x) log(1 - x) + (1 + x) log(1 + x) ≤ 2 (log 2) x^2`,
equivalently `2 x h(x) - h(x^2) ≤ 2 (log 2) x^2 (1 - x)`! -/
lemma sym_kl_le_two_log2_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    entG (1 - x) + entG (1 + x) ≤ 2 * Real.log 2 * x ^ 2 := by
  set ψ : ℝ → ℝ := fun u => 2 * Real.log 2 * u ^ 2 - entG (1 - u) - entG (1 + u)
  set ψ' : ℝ → ℝ := fun u => 4 * Real.log 2 * u + Real.log (1 - u) - Real.log (1 + u)
  have hlog2 := log_two_bounds
  have hψ0 : ψ 0 = 0 := by simp [ψ, entG_one]
  have hψ1 : ψ 1 = 0 := by
    simp only [ψ, sub_self, entG_zero, one_pow, mul_one, show (1 + 1 : ℝ) = 2 by norm_num,
      entG_of_pos (show (0 : ℝ) < 2 by norm_num)]
    ring
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := by
    have hc1 : ContinuousOn (fun u => entG (1 - u)) (Set.Icc 0 1) :=
      entG_continuousOn_Ici.comp (continuousOn_const.sub continuousOn_id)
        (fun u hu => Set.mem_Ici.mpr (by linarith [hu.2]))
    have hc2 : ContinuousOn (fun u => entG (1 + u)) (Set.Icc 0 1) :=
      entG_continuousOn_Ici.comp (continuousOn_const.add continuousOn_id)
        (fun u hu => Set.mem_Ici.mpr (by linarith [hu.1]))
    exact ((continuousOn_const.mul (continuousOn_id.pow 2)).sub hc1).sub hc2
  have hψ_der : ∀ u, 0 < u → u < 1 → IsDeriv ψ (ψ' u) u := by
    intro u hu0 hu1
    have hd0 : IsDeriv (fun v => 2 * Real.log 2 * v ^ 2) (4 * Real.log 2 * u) u := by
      have h := isDeriv_const_mul (2 * Real.log 2) (isDeriv_pow 2 u)
      have hval : 2 * Real.log 2 * ((2 : ℕ) * u ^ (2 - 1)) = 4 * Real.log 2 * u := by norm_num; ring
      rw [hval] at h; exact h
    have hd1 : IsDeriv (fun v => entG (1 - v)) (-(Real.log (1 - u) + 1)) u := by
      have hc := isDeriv_comp (f := fun v => v * Real.log v) (g := fun v => 1 - v)
        (isDeriv_xlogx (by linarith))
        (by have h := isDeriv_sub (isDeriv_const 1 u) (isDeriv_id u); rwa [zero_sub] at h)
      have h1 : (Real.log (1 - u) + 1) * -1 = -(Real.log (1 - u) + 1) := by ring
      rw [h1] at hc
      exact isDeriv_congr_nhds ((1 - u) / 2) (by linarith)
        (fun v hv => (entG_of_pos (by have := (abs_lt.mp hv).2; linarith)).symm) hc
    have hd2 : IsDeriv (fun v => entG (1 + v)) (Real.log (1 + u) + 1) u := by
      have hc := isDeriv_comp (f := fun v => v * Real.log v) (g := fun v => 1 + v)
        (isDeriv_xlogx (by linarith))
        (by simpa using isDeriv_add (isDeriv_const 1 u) (isDeriv_id u))
      rw [mul_one] at hc
      exact isDeriv_congr_nhds ((1 + u) / 2) (by linarith)
        (fun v hv => (entG_of_pos (by have := (abs_lt.mp hv).1; linarith)).symm) hc
    have hall := isDeriv_sub (isDeriv_sub hd0 hd1) hd2
    have hval : 4 * Real.log 2 * u - -(Real.log (1 - u) + 1) - (Real.log (1 + u) + 1) = ψ' u := by
      simp only [ψ']; ring
    rwa [hval] at hall
  have hψ'_der : ∀ u, 0 < u → u < 1 → IsDeriv ψ' (4 * Real.log 2 - 2 / (1 - u ^ 2)) u := by
    intro u hu0 hu1
    have hd0 : IsDeriv (fun v => 4 * Real.log 2 * v) (4 * Real.log 2) u := by
      simpa using isDeriv_const_mul (4 * Real.log 2) (isDeriv_id u)
    have hd1 := isDeriv_comp (f := Real.log) (g := fun v => 1 - v) (isDeriv_log (by linarith))
      (by have h := isDeriv_sub (isDeriv_const 1 u) (isDeriv_id u); rwa [zero_sub] at h)
    have hd2 := isDeriv_comp (f := Real.log) (g := fun v => 1 + v) (isDeriv_log (by linarith))
      (by simpa using isDeriv_add (isDeriv_const 1 u) (isDeriv_id u))
    have hall := isDeriv_sub (isDeriv_add hd0 hd1) hd2
    have hval : 4 * Real.log 2 + (1 - u)⁻¹ * -1 - (1 + u)⁻¹ * 1 = 4 * Real.log 2 - 2 / (1 - u ^ 2) := by
      have h1 : 1 - u ≠ 0 := by linarith
      have h2 : 1 + u ≠ 0 := by linarith
      have h3 : 1 - u ^ 2 ≠ 0 := by nlinarith
      field_simp; ring
    rwa [hval] at hall
  -- `ψ` cannot have a negative minimum on `[0, 1]`!
  -- Because if `ψ x < 0`, then `min_{u ∈ [0, 1]} ψ u < 0` is attained at some interior `c ∈ (0, 1)` where `ψ' c = 0`,
  -- AND `ψ'` is strictly increasing on `(0, x_0)` from `ψ' 0 = 0`, strictly decreasing on `(x_0, 1)` —
  -- so `ψ' c = 0` can ONLY occur at ONE point `c ∈ (x_0, 1)`, where `ψ' > 0` on `(0, c)` and `ψ' < 0` on `(c, 1)`,
  -- meaning `c` is a GLOBAL MAXIMUM (so `ψ c > ψ 0 = 0`) — contradiction!!
  suffices hnn : 0 ≤ ψ x by simp only [ψ] at hnn; linarith
  by_contra hlt; push Not at hlt
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hψ_cont
  have hc_neg : ψ c < 0 := lt_of_le_of_lt (hc_min ⟨hx0, hx1⟩) hlt
  have hc0 : 0 < c := lt_of_le_of_ne hc_mem.1 (by intro h; rw [← h, hψ0] at hc_neg; linarith)
  have hc1 : c < 1 := lt_of_le_of_ne hc_mem.2 (by intro h; rw [h, hψ1] at hc_neg; linarith)
  -- At an interior minimum `c ∈ (0, 1)`, `ψ' c = 0`!
  have hψ'c : ψ' c = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · obtain ⟨δ, hδ, hder⟩ := hψ_der c hc0 hc1 (-ψ' c / 2) (by linarith)
      set step := min (δ / 2) ((1 - c) / 2)
      have hstep : 0 < step := lt_min (by linarith) (by linarith)
      set y := c + step
      have hy_mem : y ∈ Set.Icc 0 1 := ⟨by linarith, by have : step ≤ (1 - c) / 2 := min_le_right _ _; linarith⟩
      have hq := (abs_lt.mp (hder y (by simp only [y, add_sub_cancel_left, abs_of_pos hstep]; exact hstep)
        (by simp only [y, add_sub_cancel_left, abs_of_pos hstep]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)))).2
      have hq_neg : (ψ y - ψ c) / (y - c) < 0 := by linarith
      have hψy : ψ y < ψ c := by have := (div_lt_iff₀ (show 0 < y - c by simp [y]; linarith)).mp hq_neg; linarith
      have hmin : ψ c ≤ ψ y := hc_min hy_mem; linarith
    · obtain ⟨δ, hδ, hder⟩ := hψ_der c hc0 hc1 (ψ' c / 2) (by linarith)
      set step := min (δ / 2) (c / 2)
      have hstep : 0 < step := lt_min (by linarith) (by linarith)
      set y := c - step
      have hy_mem : y ∈ Set.Icc 0 1 := ⟨by have : step ≤ c / 2 := min_le_right _ _; linarith, by linarith⟩
      have hq := (abs_lt.mp (hder y (by simp only [y, sub_sub_cancel_left, abs_neg, abs_of_pos hstep]; exact hstep)
        (by simp only [y, sub_sub_cancel_left, abs_neg, abs_of_pos hstep]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)))).1
      have hq_pos : 0 < (ψ y - ψ c) / (y - c) := by linarith
      have hψy : ψ y < ψ c := by have := (lt_div_iff_of_neg (show y - c < 0 by simp [y]; linarith)).mp hq_pos; linarith
      have hmin : ψ c ≤ ψ y := hc_min hy_mem; linarith
  -- Check sign of `ψ''(u) = 4 log 2 - 2 / (1 - u^2)` on `(0, c]`:
  -- Let `x0 = √(1 - 1 / (2 log 2)) ∈ (0, 1)`.
  set x0 := Real.sqrt (1 - 1 / (2 * Real.log 2))
  have hx0_sq_pos : 0 < 1 - 1 / (2 * Real.log 2) := by
    have : 1 / (2 * Real.log 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hx0_pos : 0 < x0 := Real.sqrt_pos.mpr hx0_sq_pos
  have hx0_sq : x0 ^ 2 = 1 - 1 / (2 * Real.log 2) := Real.sq_sqrt hx0_sq_pos.le
  have hx0_lt1 : x0 < 1 := by nlinarith [div_pos one_pos (show 0 < 2 * Real.log 2 by linarith)]
  have hψ'_cont : ∀ b < 1, ContinuousOn ψ' (Set.Icc 0 b) := by
    intro b hb u hu
    have hu1 : u < 1 := lt_of_le_of_lt hu.2 hb
    have hu0' : -1 < u := by linarith [hu.1]
    have hd : IsDeriv ψ' (4 * Real.log 2 - 2 / (1 - u ^ 2)) u := by
      have hd0 : IsDeriv (fun v => 4 * Real.log 2 * v) (4 * Real.log 2) u := by
        simpa using isDeriv_const_mul (4 * Real.log 2) (isDeriv_id u)
      have hd1 := isDeriv_comp (f := Real.log) (g := fun v => 1 - v) (isDeriv_log (by linarith))
        (by have h := isDeriv_sub (isDeriv_const 1 u) (isDeriv_id u); rwa [zero_sub] at h)
      have hd2 := isDeriv_comp (f := Real.log) (g := fun v => 1 + v) (isDeriv_log (by linarith))
        (by simpa using isDeriv_add (isDeriv_const 1 u) (isDeriv_id u))
      have hall := isDeriv_sub (isDeriv_add hd0 hd1) hd2
      have hval : 4 * Real.log 2 + (1 - u)⁻¹ * -1 - (1 + u)⁻¹ * 1 = 4 * Real.log 2 - 2 / (1 - u ^ 2) := by
        have h1 : 1 - u ≠ 0 := by linarith
        have h2 : 1 + u ≠ 0 := by linarith
        have h3 : 1 - u ^ 2 ≠ 0 := by nlinarith
        field_simp; ring
      rwa [hval] at hall
    exact (isDeriv_continuousAt hd).continuousWithinAt
  have hψ'0 : ψ' 0 = 0 := by simp [ψ']
  -- For EVERY `u ∈ (0, c)`, `ψ' u ≥ 0`!
  -- Wait: on `(0, x0]`, `ψ'' ≥ 0` so `ψ'` increases from `ψ' 0 = 0`, hence `ψ' u ≥ 0`!
  -- On `[x0, c]`, `ψ'' ≤ 0` so `ψ'` decreases to `ψ' c = 0`, hence `ψ' u ≥ ψ' c = 0`!
  -- Therefore `ψ' u ≥ 0` on ALL of `(0, c)`, so `ψ 0 ≤ ψ c`, contradicting `ψ c < 0 = ψ 0`!!
  have hψ'_nn_on_c : ∀ u, 0 < u → u < c → 0 ≤ ψ' u := by
    intro u hu0 huc
    by_cases hux : u ≤ x0
    · have hmono := monotone_of_isDeriv_nonneg hu0.le
        ((hψ'_cont c hc1).mono (Set.Icc_subset_Icc_right huc.le))
        (fun v hv0 hvu => ⟨4 * Real.log 2 - 2 / (1 - v ^ 2), by
          have hvx : v ≤ x0 := le_trans hvu.le hux
          have hv2 : v ^ 2 ≤ x0 ^ 2 := by nlinarith
          have hden : 1 / (2 * Real.log 2) ≤ 1 - v ^ 2 := by linarith [hx0_sq]
          have hle : 2 / (1 - v ^ 2) ≤ 2 / (1 / (2 * Real.log 2)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
          have hrhs : 2 / (1 / (2 * Real.log 2)) = 4 * Real.log 2 := by field_simp; ring
          linarith, hψ'_der v hv0 (lt_trans hvu (lt_trans huc hc1))⟩)
      linarith
    · push Not at hux
      have hmono := monotone_of_isDeriv_nonneg (f := fun v => -ψ' v) huc.le
        ((hψ'_cont c hc1).neg.mono (Set.Icc_subset_Icc_left hu0.le))
        (fun v hvu hvc => ⟨-(4 * Real.log 2 - 2 / (1 - v ^ 2)), by
          have hvx : x0 < v := lt_trans hux hvu
          have hv1 : v < 1 := lt_trans hvc hc1
          have hv2 : x0 ^ 2 ≤ v ^ 2 := by nlinarith
          have hden : 1 - v ^ 2 ≤ 1 / (2 * Real.log 2) := by linarith [hx0_sq]
          have hle : 2 / (1 / (2 * Real.log 2)) ≤ 2 / (1 - v ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by nlinarith) hden
          have hlhs : 2 / (1 / (2 * Real.log 2)) = 4 * Real.log 2 := by field_simp; ring
          linarith, isDeriv_neg (hψ'_der v (lt_trans hu0 hvu) (lt_trans hvc hc1))⟩)
      linarith
  have hψc_ge : ψ 0 ≤ ψ c :=
    monotone_of_isDeriv_nonneg hc0.le (hψ_cont.mono (Set.Icc_subset_Icc_right hc1.le))
      (fun u hu0 huc => ⟨ψ' u, hψ'_nn_on_c u hu0 huc, hψ_der u hu0 (lt_trans huc hc1)⟩)
  linarith

/-- **Lemma 4.2 (Yang–Zhang Eq. 4.2, Exact Pointwise Kernel Bound)**:
For all `x, y ∈ [0, 1]`:
`x * binEnt y + y * binEnt x - binEnt (x * y) ≤ 2 * Real.log 2 * x * y * Real.sqrt ((1 - x) * (1 - y))`. -/
theorem union_entropy_defect_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    x * binEnt y + y * binEnt x - binEnt (x * y) ≤
      2 * Real.log 2 * x * y * Real.sqrt ((1 - x) * (1 - y)) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [binEnt_zero]
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp [binEnt_zero]
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
  · simp [binEnt_one]
  rcases eq_or_lt_of_le hy1 with rfl | hy_lt1
  · simp [binEnt_one]
  -- Interior `x, y ∈ (0, 1)`: use the finite partial sum `T_N(t) = ∑_{j=1}^N (1 - t^j) / (j*(j+1))`!
  have hT_approx : ∀ t : ℝ, 0 < t → t < 1 → ∀ N : ℕ, 0 < N →
      let T : ℝ := ∑ j ∈ Finset.range N, (1 - t ^ (j + 1)) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))
      0 ≤ -((1 - t) / t) * Real.log (1 - t) - T ∧
      -((1 - t) / t) * Real.log (1 - t) - T ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
    intro t ht0 ht1 N hN T
    -- Exact identity: `T = ((1 - t) / t) * ∑_{j=1}^N t^j / j - (1 - t^N) / (N + 1)`!
    set P : ℝ := ∑ j ∈ Finset.range N, t ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
    have hT_eq : T = ((1 - t) / t) * P - (1 - t ^ N) / ((N + 1 : ℕ) : ℝ) := by
      have htel1 : ∑ j ∈ Finset.range N, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) =
          1 - 1 / ((N + 1 : ℕ) : ℝ) := by
        have h := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) N
        rw [show (1 : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) = (1 : ℝ) / (((0 + 1 : ℕ) : ℝ)) - 1 / ((N + 1 : ℕ) : ℝ) by norm_num, ← h]
        apply Finset.sum_congr rfl; intro j _
        have h1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp; push_cast; ring
      have htel2 : ∑ j ∈ Finset.range N, t ^ (j + 1) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) =
          1 - ((1 - t) / t) * P - t ^ N / ((N + 1 : ℕ) : ℝ) := by
        have hsplit : ∑ j ∈ Finset.range N, t ^ (j + 1) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) =
            P - (1 / t) * ∑ j ∈ Finset.range N, t ^ (j + 2) / ((j + 2 : ℕ) : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          have h1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [show j + 2 = (j + 1) + 1 by ring, pow_succ]
          field_simp [ht0.ne']; push_cast; ring
        have hshift : ∑ j ∈ Finset.range N, t ^ (j + 2) / ((j + 2 : ℕ) : ℝ) =
            P - t + t ^ (N + 1) / ((N + 1 : ℕ) : ℝ) := by
          have h := Finset.sum_range_sub (fun k : ℕ => t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) N
          rw [Finset.sum_sub_distrib] at h
          have h0 : t ^ (0 + 1) / (((0 + 1 : ℕ) : ℝ)) = t := by norm_num
          rw [h0] at h
          linarith
        rw [hsplit, hshift]
        rw [pow_succ]
        have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [ht0.ne', hN1]; ring
      have hT_sub : T = (∑ j ∈ Finset.range N, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) -
          ∑ j ∈ Finset.range N, t ^ (j + 1) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
        simp only [T]; rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hT_sub, htel1, htel2]; ring
    -- Bound `-log(1 - t) - P ∈ [0, t^(N+1) / ((N+1)*(1 - t))]` via `IsDeriv` on `[0, t]`!
    set R : ℝ → ℝ := fun u => -Real.log (1 - u) - ∑ j ∈ Finset.range N, u ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
    have hR_der : ∀ u, 0 < u → u < t → IsDeriv R (u ^ N / (1 - u)) u := by
      intro u hu0 hut
      have hu1 : u < 1 := lt_trans hut ht1
      have hd1 := isDeriv_neg (isDeriv_comp (f := Real.log) (g := fun v => 1 - v)
        (isDeriv_log (by linarith))
        (by have h := isDeriv_sub (isDeriv_const 1 u) (isDeriv_id u); rwa [zero_sub] at h))
      have hd2 : IsDeriv (fun v => ∑ j ∈ Finset.range N, v ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
          (∑ j ∈ Finset.range N, u ^ j) u := by
        apply isDeriv_finset_sum
        intro j _
        have h := isDeriv_const_mul (1 / ((j + 1 : ℕ) : ℝ)) (isDeriv_pow (j + 1) u)
        have hfun : (fun v : ℝ => 1 / ((j + 1 : ℕ) : ℝ) * v ^ (j + 1)) =
            fun v => v ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by funext v; ring
        have hval : 1 / ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * u ^ j) = u ^ j := by
          have : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
        rw [Nat.add_sub_cancel, hfun, hval] at h; exact h
      have hall := isDeriv_sub hd1 hd2
      have hgeom := geom_sum_mul u N
      have hval : -((1 - u)⁻¹ * -1) - ∑ j ∈ Finset.range N, u ^ j = u ^ N / (1 - u) := by
        have h1u : 1 - u ≠ 0 := by linarith
        have hg : (∑ j ∈ Finset.range N, u ^ j) * (1 - u) = 1 - u ^ N := by linarith
        field_simp; linarith
      rwa [hval] at hall
    have hR_cont : ContinuousOn R (Set.Icc 0 t) := by
      have hc1 : ContinuousOn (fun u => -Real.log (1 - u)) (Set.Icc 0 t) := fun u hu =>
        (isDeriv_continuousAt (isDeriv_neg (isDeriv_comp (f := Real.log) (g := fun v => 1 - v)
          (isDeriv_log (by linarith [hu.2]))
          (by have h := isDeriv_sub (isDeriv_const 1 u) (isDeriv_id u); rwa [zero_sub] at h)))).continuousWithinAt
      have hc2 : ContinuousOn (fun u => ∑ j ∈ Finset.range N, u ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) (Set.Icc 0 t) := by
        induction N with
        | zero => simp; exact continuousOn_const
        | succ k _ =>
          -- Direct finite-sum continuity:
          clear hR_der hc1
          have hsub : ∀ M : ℕ, ContinuousOn (fun u : ℝ => ∑ j ∈ Finset.range M, u ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) (Set.Icc 0 t) := by
            intro M; induction M with
            | zero => simpa using continuousOn_const
            | succ m ihm =>
              have hfun : (fun u : ℝ => ∑ j ∈ Finset.range (m + 1), u ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) =
                  fun u => (∑ j ∈ Finset.range m, u ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) + u ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
                funext u; exact Finset.sum_range_succ _ m
              rw [hfun]
              exact ihm.add ((continuousOn_id.pow (m + 1)).div continuousOn_const
                (fun _ _ => (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)))
          exact hsub (k + 1)
      exact hc1.sub hc2
    have hR0 : R 0 = 0 := by simp [R]
    have hR_nn : 0 ≤ R t := by
      have := monotone_of_isDeriv_nonneg ht0.le hR_cont
        (fun u hu0 hut => ⟨u ^ N / (1 - u), div_nonneg (pow_nonneg hu0.le N) (by linarith [lt_trans hut ht1]),
          hR_der u hu0 hut⟩)
      linarith
    have hR_ub : R t ≤ t ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - t)) := by
      set G : ℝ → ℝ := fun u => u ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - t)) - R u
      have hG0 : G 0 = 0 := by simp [G, hR0]
      have hG_cont : ContinuousOn G (Set.Icc 0 t) :=
        ((continuousOn_id.pow (N + 1)).div continuousOn_const (fun _ _ => by
          have : 0 < ((N + 1 : ℕ) : ℝ) * (1 - t) := by positivity
          exact this.ne')).sub hR_cont
      have hG_der : ∀ u, 0 < u → u < t → IsDeriv G (u ^ N / (1 - t) - u ^ N / (1 - u)) u := by
        intro u hu0 hut
        have hd1 := isDeriv_const_mul (1 / (((N + 1 : ℕ) : ℝ) * (1 - t))) (isDeriv_pow (N + 1) u)
        have hfun : (fun v : ℝ => 1 / (((N + 1 : ℕ) : ℝ) * (1 - t)) * v ^ (N + 1)) =
            fun v => v ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - t)) := by funext v; ring
        have hval : 1 / (((N + 1 : ℕ) : ℝ) * (1 - t)) * (((N + 1 : ℕ) : ℝ) * u ^ N) = u ^ N / (1 - t) := by
          have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h1t : 1 - t ≠ 0 := by linarith
          field_simp
        have hd1' : IsDeriv (fun v => v ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - t))) (u ^ N / (1 - t)) u := by
          rw [Nat.add_sub_cancel, hfun, hval] at hd1; exact hd1
        exact isDeriv_sub hd1' (hR_der u hu0 hut)
      have hGt := monotone_of_isDeriv_nonneg ht0.le hG_cont
        (fun u hu0 hut => ⟨u ^ N / (1 - t) - u ^ N / (1 - u), by
          have hle := div_le_div_of_nonneg_left (pow_nonneg hu0.le N) (show 0 < 1 - t by linarith) (show 1 - t ≤ 1 - u by linarith)
          linarith, hG_der u hu0 hut⟩)
      simp only [G] at hGt; linarith
    have hdiff_eq : -((1 - t) / t) * Real.log (1 - t) - T =
        ((1 - t) / t) * R t + (1 - t ^ N) / ((N + 1 : ℕ) : ℝ) := by
      rw [hT_eq]; simp only [R, P]; ring
    rw [hdiff_eq]
    have htN_le : t ^ N ≤ 1 := pow_le_one₀ ht0.le ht1.le
    constructor
    · exact add_nonneg (mul_nonneg (div_nonneg (by linarith) ht0.le) hR_nn)
        (div_nonneg (by linarith) (by positivity))
    · have h1 : ((1 - t) / t) * R t ≤ t ^ N / ((N + 1 : ℕ) : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hR_ub (div_nonneg (show 0 ≤ 1 - t by linarith) ht0.le)
        have hsimp : ((1 - t) / t) * (t ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - t))) =
            t ^ N / ((N + 1 : ℕ) : ℝ) := by
          rw [pow_succ]
          have h1t : 1 - t ≠ 0 := by linarith
          have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [ht0.ne', h1t, hN1]
        linarith
      have hsum : t ^ N / ((N + 1 : ℕ) : ℝ) + (1 - t ^ N) / ((N + 1 : ℕ) : ℝ) = 1 / ((N + 1 : ℕ) : ℝ) := by
        ring
      linarith
  -- Diagonal bound `S_N(z, z) ≤ 2 (log 2) (1 - z)` for any `z ∈ (0, 1)` and any `N > 0`!
  have hdiag : ∀ z : ℝ, 0 < z → z < 1 → ∀ N : ℕ, 0 < N →
      ∑ j ∈ Finset.range N, (1 - z ^ (j + 1)) ^ 2 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) ≤
      2 * Real.log 2 * (1 - z) := by
    intro z hz0 hz1 N hN
    -- Step 1: `S_N(z, z) ≤ 2 * (-((1 - z)/z) log(1 - z)) - (-((1 - z^2)/z^2) log(1 - z^2))` by taking `M ≥ N → ∞`!
    set Lz := 2 * (-((1 - z) / z) * Real.log (1 - z)) - (-((1 - z ^ 2) / z ^ 2) * Real.log (1 - z ^ 2))
    have hSN_le_Lz : ∑ j ∈ Finset.range N, (1 - z ^ (j + 1)) ^ 2 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) ≤ Lz := by
      apply le_of_forall_pos_le_add; intro ε hε
      obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / ε + 1)
      set M := max N (M0 + 1)
      have hMN : N ≤ M := le_max_left _ _
      have hM_pos : 0 < M := lt_of_lt_of_le hN hMN
      have hmono : ∑ j ∈ Finset.range N, (1 - z ^ (j + 1)) ^ 2 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) ≤
          ∑ j ∈ Finset.range M, (1 - z ^ (j + 1)) ^ 2 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) (fun j _ _ => by positivity)
      have hdecomp : ∑ j ∈ Finset.range M, (1 - z ^ (j + 1)) ^ 2 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) =
          2 * (∑ j ∈ Finset.range M, (1 - z ^ (j + 1)) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) -
          ∑ j ∈ Finset.range M, (1 - (z ^ 2) ^ (j + 1)) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [← pow_mul, mul_comm 2 (j + 1), pow_mul]; ring
      have ha1 := (hT_approx z hz0 hz1 M hM_pos).1
      have ha2 := (hT_approx (z ^ 2) (sq_pos_of_pos hz0) (by nlinarith) M hM_pos).2
      have hM_eps : 1 / ((M + 1 : ℕ) : ℝ) ≤ ε := by
        have hgt : 1 / ε < ((M + 1 : ℕ) : ℝ) := by
          have : (M0 : ℝ) < (M + 1 : ℕ) := by exact_mod_cast (show M0 < M + 1 by omega)
          linarith
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hgt; linarith
      simp only [Lz] at *; linarith
    -- Step 2: `Lz ≤ 2 * log 2 * (1 - z)` via `sym_kl_le_two_log2_sq`!
    have hLz_le : Lz ≤ 2 * Real.log 2 * (1 - z) := by
      have hsym := sym_kl_le_two_log2_sq hz0.le hz1.le
      rw [entG_of_pos (by linarith), entG_of_pos (by linarith)] at hsym
      have hlog1z2 : Real.log (1 - z ^ 2) = Real.log (1 - z) + Real.log (1 + z) := by
        rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring, Real.log_mul (by linarith) (by linarith)]
      have hLz_eq : Lz = ((1 - z) / z ^ 2) * ((1 - z) * Real.log (1 - z) + (1 + z) * Real.log (1 + z)) := by
        simp only [Lz, hlog1z2]; field_simp [hz0.ne']; ring
      rw [hLz_eq]
      have hm := mul_le_mul_of_nonneg_left hsym (div_nonneg (show 0 ≤ 1 - z by linarith) (sq_nonneg z))
      have hrhs : ((1 - z) / z ^ 2) * (2 * Real.log 2 * z ^ 2) = 2 * Real.log 2 * (1 - z) := by
        field_simp [hz0.ne']
      linarith
    linarith
  -- Step 3: Finite Cauchy–Schwarz on `S_N(x, y)` and let `N → ∞`!
  have hxy_pos : 0 < x * y := mul_pos hx_pos hy_pos
  have hxy_lt1 : x * y < 1 := by nlinarith
  have hquot_eq : (x * binEnt y + y * binEnt x - binEnt (x * y)) / (x * y) =
      -((1 - x) / x) * Real.log (1 - x) + (-((1 - y) / y) * Real.log (1 - y)) -
      (-((1 - x * y) / (x * y)) * Real.log (1 - x * y)) := by
    rw [binEnt_of_Ioo hx_pos hx_lt1, binEnt_of_Ioo hy_pos hy_lt1, binEnt_of_Ioo hxy_pos hxy_lt1,
      Real.log_mul hx_pos.ne' hy_pos.ne']
    field_simp [hx_pos.ne', hy_pos.ne']; ring
  suffices hquot_le : (x * binEnt y + y * binEnt x - binEnt (x * y)) / (x * y) ≤
      2 * Real.log 2 * Real.sqrt ((1 - x) * (1 - y)) by
    have hm := mul_le_mul_of_nonneg_left hquot_le hxy_pos.le
    rw [mul_div_cancel₀ _ hxy_pos.ne'] at hm
    linarith
  apply le_of_forall_pos_le_add; intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (3 / ε + 1)
  set N := N0 + 1
  have hN_pos : 0 < N := Nat.succ_pos N0
  set Sxy := ∑ j ∈ Finset.range N, (1 - x ^ (j + 1)) * (1 - y ^ (j + 1)) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))
  set Sxx := ∑ j ∈ Finset.range N, (1 - x ^ (j + 1)) ^ 2 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))
  set Syy := ∑ j ∈ Finset.range N, (1 - y ^ (j + 1)) ^ 2 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))
  have hcs : Sxy ^ 2 ≤ Sxx * Syy := by
    have hnn := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun j => (1 - x ^ (j + 1)) / Real.sqrt (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)))
      (fun j => (1 - y ^ (j + 1)) / Real.sqrt (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)))
    have h1 : ∑ j ∈ Finset.range N,
        ((1 - x ^ (j + 1)) / Real.sqrt (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) *
        ((1 - y ^ (j + 1)) / Real.sqrt (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) = Sxy := by
      apply Finset.sum_congr rfl; intro j _
      rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
    have h2 : ∑ j ∈ Finset.range N,
        ((1 - x ^ (j + 1)) / Real.sqrt (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) ^ 2 = Sxx := by
      apply Finset.sum_congr rfl; intro j _
      rw [div_pow, Real.sq_sqrt (by positivity)]
    have h3 : ∑ j ∈ Finset.range N,
        ((1 - y ^ (j + 1)) / Real.sqrt (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) ^ 2 = Syy := by
      apply Finset.sum_congr rfl; intro j _
      rw [div_pow, Real.sq_sqrt (by positivity)]
    rw [h1, h2, h3] at hnn; exact hnn
  have hSxx := hdiag x hx_pos hx_lt1 N hN_pos
  have hSyy := hdiag y hy_pos hy_lt1 N hN_pos
  have hSxx_nn : 0 ≤ Sxx := Finset.sum_nonneg (fun j _ => by positivity)
  have hSyy_nn : 0 ≤ Syy := Finset.sum_nonneg (fun j _ => by positivity)
  have hSxy_le : Sxy ≤ 2 * Real.log 2 * Real.sqrt ((1 - x) * (1 - y)) := by
    have hprod : Sxy ^ 2 ≤ (2 * Real.log 2 * Real.sqrt ((1 - x) * (1 - y))) ^ 2 := by
      have hlog2_pos : 0 < Real.log 2 := by linarith [log_two_bounds.1]
      have hrhs_sq : (2 * Real.log 2 * Real.sqrt ((1 - x) * (1 - y))) ^ 2 =
          (2 * Real.log 2 * (1 - x)) * (2 * Real.log 2 * (1 - y)) := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]; ring
      rw [hrhs_sq]
      exact le_trans hcs (mul_le_mul hSxx hSyy hSyy_nn (by positivity))
    have hRHS_nn : 0 ≤ 2 * Real.log 2 * Real.sqrt ((1 - x) * (1 - y)) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith [log_two_bounds.1])) (Real.sqrt_nonneg _)
    nlinarith
  have hSxy_decomp : Sxy =
      (∑ j ∈ Finset.range N, (1 - x ^ (j + 1)) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) +
      (∑ j ∈ Finset.range N, (1 - y ^ (j + 1)) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) -
      (∑ j ∈ Finset.range N, (1 - (x * y) ^ (j + 1)) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) := by
    simp only [Sxy]; rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; rw [mul_pow]; ring
  have hax := (hT_approx x hx_pos hx_lt1 N hN_pos).2
  have hay := (hT_approx y hy_pos hy_lt1 N hN_pos).2
  have haxy := (hT_approx (x * y) hxy_pos hxy_lt1 N hN_pos).1
  have h3N : 2 / ((N + 1 : ℕ) : ℝ) ≤ ε := by
    have hgt : 3 / ε < ((N + 1 : ℕ) : ℝ) := by
      have : (N0 : ℝ) < (N + 1 : ℕ) := by exact_mod_cast (show N0 < N + 1 by omega)
      linarith
    have h1 := (div_lt_iff₀ hε).mp hgt
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2div : 1 / ((N + 1 : ℕ) : ℝ) + 1 / ((N + 1 : ℕ) : ℝ) = 2 / ((N + 1 : ℕ) : ℝ) := by ring
  linarith

/-- **Lemma 4.3a**: `h(x) ≥ x(1 - x)(1 - log(1 - x))` for `x ∈ [0, 1)`. -/
lemma binEnt_ge_x_one_sub_x_mul_one_sub_log {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x * (1 - x) * (1 - Real.log (1 - x)) ≤ binEnt x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [binEnt_zero]
  rw [binEnt_of_Ioo hx_pos hx1]
  have h1 : 1 - x ≤ -Real.log x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
  have h2 : 0 ≤ -Real.log (1 - x) := by linarith [Real.log_nonpos (show 0 ≤ 1 - x by linarith) (by linarith)]
  have h3 : x * (1 - x) ≤ -x * Real.log x := by nlinarith
  have h4 : x * (1 - x) * (-Real.log (1 - x)) ≤ (1 - x) * (-Real.log (1 - x)) :=
    mul_le_mul_of_nonneg_right (by nlinarith) h2
  linarith

/-- **Lemma 4.3b**: `h(x) ≥ 2 x (1 - x)` for all `x ∈ [0, 1]`. -/
lemma binEnt_ge_two_mul_prod {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * x * (1 - x) ≤ binEnt x := by
  set f : ℝ → ℝ := fun u => binEnt u - 2 * u * (1 - u)
  have hf0 : f 0 = 0 := by simp [f, binEnt_zero]
  have hf1 : f 1 = 0 := by simp [f, binEnt_one]
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    binEnt_continuousOn.sub (by fun_prop)
  suffices hnn : 0 ≤ f x by simp only [f] at hnn; linarith
  by_contra hlt; push Not at hlt
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hf_cont
  have hc_neg : f c < 0 := lt_of_le_of_lt (hc_min ⟨hx0, hx1⟩) hlt
  have hc0 : 0 < c := lt_of_le_of_ne hc_mem.1 (by intro h; rw [← h, hf0] at hc_neg; linarith)
  have hc1 : c < 1 := lt_of_le_of_ne hc_mem.2 (by intro h; rw [h, hf1] at hc_neg; linarith)
  -- `f'(u) = log((1 - u) / u) - 2 + 4 u`, `f''(u) = -1/(u(1-u)) + 4 ≤ 0` everywhere on `(0, 1)`!
  -- So `f'` is DECREASING on `(0, 1)`. At interior min `c`, `f' c = 0`, so `f' u ≥ 0` on `(0, c)`, giving `f 0 ≤ f c` — contradiction!
  set f' : ℝ → ℝ := fun u => Real.log (1 - u) - Real.log u - 2 + 4 * u
  have hf_der : ∀ u, 0 < u → u < 1 → IsDeriv f (f' u) u := by
    intro u hu0 hu1
    have hd1 : IsDeriv (fun v => entG v) (Real.log u + 1) u :=
      isDeriv_congr_nhds (u / 2) (by linarith)
        (fun v hv => (entG_of_pos (by have := (abs_lt.mp hv).1; linarith)).symm) (isDeriv_xlogx hu0)
    have hd2 : IsDeriv (fun v => entG (1 - v)) (-(Real.log (1 - u) + 1)) u := by
      have hc := isDeriv_comp (f := fun v => v * Real.log v) (g := fun v => 1 - v)
        (isDeriv_xlogx (by linarith))
        (by have h := isDeriv_sub (isDeriv_const 1 u) (isDeriv_id u); rwa [zero_sub] at h)
      have h1 : (Real.log (1 - u) + 1) * -1 = -(Real.log (1 - u) + 1) := by ring
      rw [h1] at hc
      exact isDeriv_congr_nhds ((1 - u) / 2) (by linarith)
        (fun v hv => (entG_of_pos (by have := (abs_lt.mp hv).2; linarith)).symm) hc
    have hd3 : IsDeriv (fun v => 2 * v * (1 - v)) (2 - 4 * u) u := by
      have h := isDeriv_sub (isDeriv_const_mul 2 (isDeriv_id u)) (isDeriv_const_mul 2 (isDeriv_pow 2 u))
      have hfun : (fun v : ℝ => 2 * v - 2 * v ^ 2) = fun v => 2 * v * (1 - v) := by funext v; ring
      have hval : 2 * 1 - 2 * ((2 : ℕ) * u ^ (2 - 1)) = 2 - 4 * u := by norm_num; ring
      rw [hfun, hval] at h; exact h
    have hall := isDeriv_sub (isDeriv_neg (isDeriv_add hd1 hd2)) hd3
    have hfun : (fun v : ℝ => -(entG v + entG (1 - v)) - 2 * v * (1 - v)) = f := rfl
    have hval : -((Real.log u + 1) + -(Real.log (1 - u) + 1)) - (2 - 4 * u) = f' u := by
      simp only [f']; ring
    rw [hfun, hval] at hall; exact hall
  have hf'_der : ∀ u, 0 < u → u < 1 → IsDeriv f' (4 - 1 / (u * (1 - u))) u := by
    intro u hu0 hu1
    have hd1 := isDeriv_comp (f := Real.log) (g := fun v => 1 - v) (isDeriv_log (by linarith))
      (by have h := isDeriv_sub (isDeriv_const 1 u) (isDeriv_id u); rwa [zero_sub] at h)
    have hd2 := isDeriv_log hu0
    have hd3 := isDeriv_add (isDeriv_const (-2) u) (by simpa using isDeriv_const_mul 4 (isDeriv_id u))
    have hall := isDeriv_add (isDeriv_sub hd1 hd2) hd3
    have hfun : (fun v : ℝ => Real.log (1 - v) - Real.log v + (-2 + 4 * v)) = f' := by
      funext v; simp only [f']; ring
    have hval : (1 - u)⁻¹ * -1 - u⁻¹ + (0 + 4) = 4 - 1 / (u * (1 - u)) := by
      have h1 : 1 - u ≠ 0 := by linarith
      field_simp [hu0.ne', h1]; ring
    rw [hfun, hval] at hall; exact hall
  have hf'c : f' c = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · obtain ⟨δ, hδ, hder⟩ := hf_der c hc0 hc1 (-f' c / 2) (by linarith)
      set step := min (δ / 2) ((1 - c) / 2)
      have hstep : 0 < step := lt_min (by linarith) (by linarith)
      set y := c + step
      have hy_mem : y ∈ Set.Icc 0 1 := ⟨by linarith, by have : step ≤ (1 - c) / 2 := min_le_right _ _; linarith⟩
      have hq := (abs_lt.mp (hder y (by simp only [y, add_sub_cancel_left, abs_of_pos hstep]; exact hstep)
        (by simp only [y, add_sub_cancel_left, abs_of_pos hstep]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)))).2
      have hfy : f y < f c := by have := (div_lt_iff₀ (show 0 < y - c by simp [y]; linarith)).mp (by linarith : (f y - f c) / (y - c) < 0); linarith
      have hmin : f c ≤ f y := hc_min hy_mem; linarith
    · obtain ⟨δ, hδ, hder⟩ := hf_der c hc0 hc1 (f' c / 2) (by linarith)
      set step := min (δ / 2) (c / 2)
      have hstep : 0 < step := lt_min (by linarith) (by linarith)
      set y := c - step
      have hy_mem : y ∈ Set.Icc 0 1 := ⟨by have : step ≤ c / 2 := min_le_right _ _; linarith, by linarith⟩
      have hq := (abs_lt.mp (hder y (by simp only [y, sub_sub_cancel_left, abs_neg, abs_of_pos hstep]; exact hstep)
        (by simp only [y, sub_sub_cancel_left, abs_neg, abs_of_pos hstep]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)))).1
      have hfy : f y < f c := by have := (lt_div_iff_of_neg (show y - c < 0 by simp [y]; linarith)).mp (by linarith : 0 < (f y - f c) / (y - c)); linarith
      have hmin : f c ≤ f y := hc_min hy_mem; linarith
  have hf'_nn : ∀ u, 0 < u → u < c → 0 ≤ f' u := by
    intro u hu0 huc
    have hcont' : ContinuousOn (fun v => -f' v) (Set.Icc u c) := fun v hv =>
      (isDeriv_continuousAt (isDeriv_neg (hf'_der v (lt_of_lt_of_le hu0 hv.1) (lt_of_le_of_lt hv.2 hc1)))).continuousWithinAt
    have hmono := monotone_of_isDeriv_nonneg huc.le hcont'
      (fun v hvu hvc =>
        let hv0 : 0 < v := lt_trans hu0 hvu
        let hv1 : v < 1 := lt_trans hvc hc1
        ⟨-(4 - 1 / (v * (1 - v))), by
          have hle : 4 ≤ 1 / (v * (1 - v)) := by
            rw [le_div_iff₀ (mul_pos hv0 (by linarith))]
            have : 0 ≤ (2 * v - 1) ^ 2 := sq_nonneg _; linarith
          linarith, isDeriv_neg (hf'_der v hv0 hv1)⟩)
    linarith
  have hfc_ge : f 0 ≤ f c :=
    monotone_of_isDeriv_nonneg hc0.le (hf_cont.mono (Set.Icc_subset_Icc_right hc1.le))
      (fun u hu0 huc => ⟨f' u, hf'_nn u hu0 huc, hf_der u hu0 (lt_trans huc hc1)⟩)
  linarith

/-- **Lemma 4.3c (Tangent Line Bound on `g(t) = t^2 (1 - 2 log t)`)**:
If `0 < b < Real.exp (-1)` and `b^2 * (1 - 2 log b) + (1 - b) * (-4 * b * log b) ≤ 1`,
then `b^2 * (1 - 2 log b) + (t - b) * (-4 * b * log b) ≤ t^2 * (1 - 2 log t)` for ALL `t ∈ [0, 1]`! -/
theorem tangent_g_le {b t : ℝ} (hb0 : 0 < b) (hb_exp : b < Real.exp (-1))
    (htan1 : b ^ 2 * (1 - 2 * Real.log b) + (1 - b) * (-4 * b * Real.log b) ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    b ^ 2 * (1 - 2 * Real.log b) + (t - b) * (-4 * b * Real.log b) ≤
      if t = 0 then 0 else t ^ 2 * (1 - 2 * Real.log t) := by
  set g : ℝ → ℝ := fun u => if u = 0 then 0 else u ^ 2 * (1 - 2 * Real.log u)
  set L : ℝ → ℝ := fun u => b ^ 2 * (1 - 2 * Real.log b) + (u - b) * (-4 * b * Real.log b)
  set D : ℝ → ℝ := fun u => g u - L u
  set D' : ℝ → ℝ := fun u => -4 * u * Real.log u - (-4 * b * Real.log b)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have hfun : g = fun u => u ^ 2 - 2 * u * entG u := by
      funext u; by_cases hu : u = 0
      · simp [g, hu, entG_zero]
      · simp only [g, hu, ↓reduceIte, entG]; ring
    rw [hfun]
    exact (continuousOn_id.pow 2).sub
      ((continuousOn_const.mul continuousOn_id).mul (entG_continuousOn_Ici.mono (fun u hu => Set.mem_Ici.mpr hu.1)))
  have hD_cont : ContinuousOn D (Set.Icc 0 1) := hg_cont.sub (by fun_prop)
  have hD_der : ∀ u, 0 < u → u < 1 → IsDeriv D (D' u) u := by
    intro u hu0 _
    have hdg : IsDeriv g (-4 * u * Real.log u) u := by
      have h1 : IsDeriv (fun v => v ^ 2 - 2 * v * (v * Real.log v)) (-4 * u * Real.log u) u := by
        have ha := isDeriv_pow 2 u
        have hb := isDeriv_mul (isDeriv_const_mul 2 (isDeriv_id u)) (isDeriv_xlogx hu0)
        have hall := isDeriv_sub ha hb
        have hval : ((2 : ℕ) : ℝ) * u ^ (2 - 1) - (2 * 1 * (u * Real.log u) + 2 * u * (Real.log u + 1)) = -4 * u * Real.log u := by
          norm_num; ring
        rw [hval] at hall; exact hall
      exact isDeriv_congr_nhds (u / 2) (by linarith)
        (fun v hv => by
          have hv0 : 0 < v := by have := (abs_lt.mp hv).1; linarith
          simp only [g, hv0.ne', ↓reduceIte]; ring) h1
    have hdL : IsDeriv L (-4 * b * Real.log b) u := by
      have h1 := isDeriv_const_mul (-4 * b * Real.log b) (isDeriv_sub (isDeriv_id u) (isDeriv_const b u))
      have h2 := isDeriv_add (isDeriv_const (b ^ 2 * (1 - 2 * Real.log b)) u) h1
      have hfun : (fun v : ℝ => b ^ 2 * (1 - 2 * Real.log b) + (-4 * b * Real.log b) * (v - b)) = L := by
        funext v; simp only [L]; ring
      have hval : 0 + -4 * b * Real.log b * (1 - 0) = -4 * b * Real.log b := by ring
      rw [hfun, hval] at h2; exact h2
    exact isDeriv_sub hdg hdL
  have hD'_der : ∀ u, 0 < u → IsDeriv D' (-4 * (Real.log u + 1)) u := by
    intro u hu0
    have h := isDeriv_sub (isDeriv_const_mul (-4) (isDeriv_xlogx hu0)) (isDeriv_const (-4 * b * Real.log b) u)
    have hfun : (fun v : ℝ => -4 * (v * Real.log v) - -4 * b * Real.log b) = D' := by
      funext v; simp only [D']; ring
    have hval : -4 * (Real.log u + 1) - 0 = -4 * (Real.log u + 1) := by ring
    rw [hfun, hval] at h; exact h
  have hDb : D b = 0 := by simp [D, g, L, hb0.ne']
  have hD'b : D' b = 0 := by simp [D']
  have he_inv_lt1 : Real.exp (-1) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  have he_inv_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  -- Part A: On `[0, exp(-1)]`, `D''(u) = -4(log u + 1) ≥ 0`, so `D'` increases through `D' b = 0`!
  -- Thus `D` decreases on `[0, b]` to `D b = 0` and increases on `[b, exp(-1)]` from `D b = 0`!
  have hD_nn_left : ∀ u, 0 ≤ u → u ≤ Real.exp (-1) → 0 ≤ D u := by
    intro u hu0 hue
    rcases le_or_gt u b with hle | hgt
    · -- `0 ≤ u ≤ b`: `D' v ≤ 0` on `(u, b)` so `-D` increases on `[u, b]`, giving `D u ≥ D b = 0`!
      have hD'_np : ∀ v, u < v → v < b → D' v ≤ 0 := by
        intro v hvu hvb
        have hv0 : 0 < v := lt_of_le_of_lt hu0 hvu
        have hcont' : ContinuousOn D' (Set.Icc v b) := fun w hw =>
          (isDeriv_continuousAt (hD'_der w (lt_of_lt_of_le hv0 hw.1))).continuousWithinAt
        have hmono := monotone_of_isDeriv_nonneg hvb.le hcont'
          (fun w hwv hwb =>
            let hw0 : 0 < w := lt_trans hv0 hwv
            ⟨-4 * (Real.log w + 1), by
              have hw_lt : w < Real.exp (-1) := lt_trans hwb hb_exp
              have hlog := Real.log_lt_log hw0 hw_lt
              rw [Real.log_exp] at hlog; linarith, hD'_der w hw0⟩)
        linarith
      have hmono := monotone_of_isDeriv_nonneg (f := fun v => -D v) hle
        (hD_cont.neg.mono (fun v hv => ⟨le_trans hu0 hv.1, le_trans hv.2 (le_trans hb_exp.le he_inv_lt1.le)⟩))
        (fun v hvu hvb => ⟨-D' v, by linarith [hD'_np v hvu hvb],
          isDeriv_neg (hD_der v (lt_of_le_of_lt hu0 hvu) (lt_trans hvb (lt_trans hb_exp he_inv_lt1)))⟩)
      linarith
    · -- `b < u ≤ exp(-1)`: `D' v ≥ 0` on `(b, u)` so `D` increases on `[b, u]`, giving `D u ≥ D b = 0`!
      have hD'_nn : ∀ v, b < v → v < u → 0 ≤ D' v := by
        intro v hbv hvu
        have hcont' : ContinuousOn D' (Set.Icc b v) := fun w hw =>
          (isDeriv_continuousAt (hD'_der w (lt_of_lt_of_le hb0 hw.1))).continuousWithinAt
        have hmono := monotone_of_isDeriv_nonneg hbv.le hcont'
          (fun w hbw hwv =>
            let hw0 : 0 < w := lt_trans hb0 hbw
            ⟨-4 * (Real.log w + 1), by
              have hw_lt : w < Real.exp (-1) := lt_of_lt_of_le (lt_trans hwv hvu) hue
              have hlog := Real.log_lt_log hw0 hw_lt
              rw [Real.log_exp] at hlog; linarith, hD'_der w hw0⟩)
        linarith
      have hmono := monotone_of_isDeriv_nonneg hgt.le
        (hD_cont.mono (fun v hv => ⟨le_trans hb0.le hv.1, le_trans hv.2 (le_trans hue he_inv_lt1.le)⟩))
        (fun v hbv hvu => ⟨D' v, hD'_nn v hbv hvu,
          hD_der v (lt_trans hb0 hbv) (lt_of_lt_of_le hvu (le_trans hue he_inv_lt1.le))⟩)
      linarith
  -- Part B: On `[exp(-1), 1]`, `D''(u) = -4(log u + 1) ≤ 0` (concave!), with `D(exp(-1)) ≥ 0` and `D(1) ≥ 0`!
  suffices hDt : 0 ≤ D t by simp only [D, g, L] at hDt; linarith
  by_cases hte : t ≤ Real.exp (-1)
  · exact hD_nn_left t ht0 hte
  · push Not at hte
    by_contra hlt; push Not at hlt
    have hDe : 0 ≤ D (Real.exp (-1)) := hD_nn_left (Real.exp (-1)) he_inv_pos.le le_rfl
    have hD1 : 0 ≤ D 1 := by simp only [D, g, L]; norm_num; linarith
    obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr he_inv_lt1.le) (hD_cont.mono (Set.Icc_subset_Icc_left he_inv_pos.le))
    have hc_neg : D c < 0 := lt_of_le_of_lt (hc_min ⟨hte.le, ht1⟩) hlt
    have hce : Real.exp (-1) < c := lt_of_le_of_ne hc_mem.1 (by intro h; rw [← h] at hc_neg; linarith)
    have hc1 : c < 1 := lt_of_le_of_ne hc_mem.2 (by intro h; rw [h] at hc_neg; linarith)
    have hD'c : D' c = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · obtain ⟨δ, hδ, hder⟩ := hD_der c (lt_trans he_inv_pos hce) hc1 (-D' c / 2) (by linarith)
        set step := min (δ / 2) ((1 - c) / 2)
        have hstep : 0 < step := lt_min (by linarith) (by linarith)
        set y := c + step
        have hy_mem : y ∈ Set.Icc (Real.exp (-1)) 1 := ⟨by linarith, by have : step ≤ (1 - c) / 2 := min_le_right _ _; linarith⟩
        have hq := (abs_lt.mp (hder y (by simp only [y, add_sub_cancel_left, abs_of_pos hstep]; exact hstep)
          (by simp only [y, add_sub_cancel_left, abs_of_pos hstep]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)))).2
        have hDy : D y < D c := by have := (div_lt_iff₀ (show 0 < y - c by simp [y]; linarith)).mp (by linarith : (D y - D c) / (y - c) < 0); linarith
        have hmin : D c ≤ D y := hc_min hy_mem; linarith
      · obtain ⟨δ, hδ, hder⟩ := hD_der c (lt_trans he_inv_pos hce) hc1 (D' c / 2) (by linarith)
        set step := min (δ / 2) ((c - Real.exp (-1)) / 2)
        have hstep : 0 < step := lt_min (by linarith) (by linarith)
        set y := c - step
        have hy_mem : y ∈ Set.Icc (Real.exp (-1)) 1 := ⟨by have : step ≤ (c - Real.exp (-1)) / 2 := min_le_right _ _; linarith, by linarith⟩
        have hq := (abs_lt.mp (hder y (by simp only [y, sub_sub_cancel_left, abs_neg, abs_of_pos hstep]; exact hstep)
          (by simp only [y, sub_sub_cancel_left, abs_neg, abs_of_pos hstep]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)))).1
        have hDy : D y < D c := by have := (lt_div_iff_of_neg (show y - c < 0 by simp [y]; linarith)).mp (by linarith : 0 < (D y - D c) / (y - c)); linarith
        have hmin : D c ≤ D y := hc_min hy_mem; linarith
    -- On `(exp(-1), c)`, `D'' ≤ 0` so `D'` decreases to `D' c = 0`, hence `D' u ≥ 0` ⇒ `D(exp(-1)) ≤ D c` — contradiction!
    have hD'_nn : ∀ u, Real.exp (-1) < u → u < c → 0 ≤ D' u := by
      intro u hue huc
      have hu0 : 0 < u := lt_trans he_inv_pos hue
      have hcont' : ContinuousOn (fun v => -D' v) (Set.Icc u c) := fun v hv =>
        (isDeriv_continuousAt (isDeriv_neg (hD'_der v (lt_of_lt_of_le hu0 hv.1)))).continuousWithinAt
      have hmono := monotone_of_isDeriv_nonneg huc.le hcont'
        (fun v hvu hvc =>
          let hv0 : 0 < v := lt_trans hu0 hvu
          ⟨-(-4 * (Real.log v + 1)), by
            have hlog := Real.log_lt_log he_inv_pos (lt_trans hue hvu)
            rw [Real.log_exp] at hlog; linarith, isDeriv_neg (hD'_der v hv0)⟩)
      linarith
    have hDc_ge : D (Real.exp (-1)) ≤ D c :=
      monotone_of_isDeriv_nonneg hce.le (hD_cont.mono (Set.Icc_subset_Icc he_inv_pos.le hc1.le))
        (fun u hue huc => ⟨D' u, hD'_nn u hue huc, hD_der u (lt_trans he_inv_pos hue) (lt_trans huc hc1)⟩)
    linarith

/-- **Lemma 4.4 Pointwise Inequalities**:
(a) `(1 - y) - (1 - y) * √(1 - y) ≤ binEnt y / 2`,
(b) `√2 - √(1 + x) ≤ (1 - x) / 2`,
(c) For `xy < 1`, `(1 - xy) * S * √(1 - S^2) ≥ (x * √(1 - x^2) * (1 - y) * √(1 - y) + y * √(1 - y^2) * (1 - x) * √(1 - x))`,
where `S = (x + y - 2xy) / (1 - xy)`. -/
lemma split_lower_pointwise {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ((1 - y) - (1 - y) * Real.sqrt (1 - y) ≤ binEnt y / 2) ∧
    (Real.sqrt 2 - Real.sqrt (1 + x) ≤ (1 - x) / 2) ∧
    (x * y < 1 →
      let S := (x + y - 2 * x * y) / (1 - x * y)
      x * Real.sqrt (1 - x ^ 2) * ((1 - y) * Real.sqrt (1 - y)) +
      y * Real.sqrt (1 - y ^ 2) * ((1 - x) * Real.sqrt (1 - x)) ≤
      (1 - x * y) * (S * Real.sqrt (1 - S ^ 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- `(1 - y)(1 - √(1 - y)) ≤ (1 - y) y ≤ binEnt y / 2`!
    have h1 : 1 - y ≤ Real.sqrt (1 - y) := by
      have : (1 - y) ^ 2 ≤ 1 - y := by nlinarith
      calc 1 - y = Real.sqrt ((1 - y) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (1 - y) := Real.sqrt_le_sqrt this
    have h2 : (1 - y) * (1 - Real.sqrt (1 - y)) ≤ y * (1 - y) := by nlinarith
    have h3 := binEnt_ge_two_mul_prod hy0 hy1
    linarith
  · -- `(√2 - √(1 + x))(√2 + √(1 + x)) = 1 - x` and `√2 + √(1 + x) ≥ 2`!
    have hsum_ge2 : 2 ≤ Real.sqrt 2 + Real.sqrt (1 + x) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
      have h2 : (1 : ℝ) ≤ Real.sqrt (1 + x) := calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + x) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hprod : (Real.sqrt 2 - Real.sqrt (1 + x)) * (Real.sqrt 2 + Real.sqrt (1 + x)) = 1 - x := by
      have s1 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have s2 : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
      nlinarith
    nlinarith
  · intro hxy S
    have h1xy : 0 < 1 - x * y := by linarith
    have hS_num : (1 - x * y) * S = x * (1 - y) + y * (1 - x) := by
      simp only [S]; field_simp [h1xy.ne']; ring
    have hS_ge_x : x ≤ S := by
      simp only [S]; rw [le_div_iff₀ h1xy]
      have hdiff : x + y - 2 * x * y - x * (1 - x * y) = y * (1 - x) ^ 2 := by ring
      have hnn : 0 ≤ y * (1 - x) ^ 2 := mul_nonneg hy0 (sq_nonneg _)
      linarith
    have hS_ge_y : y ≤ S := by
      simp only [S]; rw [le_div_iff₀ h1xy]
      have hdiff : x + y - 2 * x * y - y * (1 - x * y) = x * (1 - y) ^ 2 := by ring
      have hnn : 0 ≤ x * (1 - y) ^ 2 := mul_nonneg hx0 (sq_nonneg _)
      linarith
    have h1mS : 1 - S = (1 - x) * (1 - y) / (1 - x * y) := by
      simp only [S]; field_simp [h1xy.ne']; ring
    have h1mS_ge : (1 - x) * (1 - y) ≤ 1 - S := by
      rw [h1mS, le_div_iff₀ h1xy]
      exact mul_le_of_le_one_right (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
    have h1mS2_x : (1 - x ^ 2) * (1 - y) ≤ 1 - S ^ 2 := by
      have h1 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
      have h2 : 1 - S ^ 2 = (1 - S) * (1 + S) := by ring
      rw [h1, h2]
      have ha : (1 - x) * (1 - y) ≤ 1 - S := h1mS_ge
      have hb : 1 + x ≤ 1 + S := by linarith
      nlinarith
    have h1mS2_y : (1 - y ^ 2) * (1 - x) ≤ 1 - S ^ 2 := by
      have h1 : 1 - y ^ 2 = (1 - y) * (1 + y) := by ring
      have h2 : 1 - S ^ 2 = (1 - S) * (1 + S) := by ring
      rw [h1, h2]
      have ha : (1 - x) * (1 - y) ≤ 1 - S := h1mS_ge
      have hb : 1 + y ≤ 1 + S := by linarith
      nlinarith
    have hsq_x : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y) ≤ Real.sqrt (1 - S ^ 2) := by
      rw [← Real.sqrt_mul (by nlinarith)]; exact Real.sqrt_le_sqrt h1mS2_x
    have hsq_y : Real.sqrt (1 - y ^ 2) * Real.sqrt (1 - x) ≤ Real.sqrt (1 - S ^ 2) := by
      rw [← Real.sqrt_mul (by nlinarith)]; exact Real.sqrt_le_sqrt h1mS2_y
    have hterm1 : x * Real.sqrt (1 - x ^ 2) * ((1 - y) * Real.sqrt (1 - y)) ≤
        x * (1 - y) * Real.sqrt (1 - S ^ 2) := by
      have : x * Real.sqrt (1 - x ^ 2) * ((1 - y) * Real.sqrt (1 - y)) =
          x * (1 - y) * (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hsq_x (mul_nonneg hx0 (by linarith))
    have hterm2 : y * Real.sqrt (1 - y ^ 2) * ((1 - x) * Real.sqrt (1 - x)) ≤
        y * (1 - x) * Real.sqrt (1 - S ^ 2) := by
      have : y * Real.sqrt (1 - y ^ 2) * ((1 - x) * Real.sqrt (1 - x)) =
          y * (1 - x) * (Real.sqrt (1 - y ^ 2) * Real.sqrt (1 - x)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hsq_y (mul_nonneg hy0 (by linarith))
    have hcombine : (1 - x * y) * (S * Real.sqrt (1 - S ^ 2)) =
        (x * (1 - y) + y * (1 - x)) * Real.sqrt (1 - S ^ 2) := by
      rw [← hS_num]; ring
    linarith

/-! ### Section 3: Master Generalized Lemma 4 Theorem and `m = 5997 / 10000` Instantiation -/

private lemma lemma4_4002_algebra {m e B u Fsplit : ℝ}
    (hm_ge : (5997 / 10000 : ℝ) ≤ m) (hm_lt1 : m < 1)
    (he_pos : 0 < e) (he_le : e ≤ 1 / 5000) (hB_nn : 0 ≤ B)
    (hu_ge : 2 * m * e - 2 * Real.log 2 * B ^ 2 ≤ u)
    (hB2_le : B ^ 2 ≤ m * e / 11)
    (hF_ge : 2 * max (1 - m - e / 2) 0 * max (Real.sqrt 2 * B - e / 4) 0 ≤ Fsplit) :
    0 < 6 * u - 7 * e + (5 / 2) * Fsplit ^ 2 / (1 - m ^ 2) := by
  set a := B / Real.sqrt e
  have hsqe_pos : 0 < Real.sqrt e := Real.sqrt_pos.mpr he_pos
  have ha_nn : 0 ≤ a := div_nonneg hB_nn hsqe_pos.le
  have ha_sq_le : a ^ 2 ≤ m / 11 := by
    simp only [a]; rw [div_pow, Real.sq_sqrt he_pos.le, div_le_div_iff₀ he_pos (by norm_num)]
    linarith
  set a_max := Real.sqrt (m / 11)
  have ha_le_max : a ≤ a_max := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha_nn).symm
      _ ≤ Real.sqrt (m / 11) := Real.sqrt_le_sqrt ha_sq_le
  have hlog2 := log_two_bounds
  have h1m2_pos : 0 < 1 - m ^ 2 := by nlinarith
  have hF_sq : 4 * (max (1 - m - e / 2) 0) ^ 2 * (max (Real.sqrt 2 * B - e / 4) 0) ^ 2 ≤ Fsplit ^ 2 := by
    have hnn : 0 ≤ 2 * max (1 - m - e / 2) 0 * max (Real.sqrt 2 * B - e / 4) 0 := by positivity
    have hsq := mul_le_mul hF_ge hF_ge hnn (le_trans hnn hF_ge)
    linarith
  suffices hdiv : 0 < (12 * m - 7) - 12 * Real.log 2 * a ^ 2 +
      10 * ((max (1 - m - e / 2) 0) ^ 2 / (1 - m ^ 2)) * (max (Real.sqrt 2 * a - Real.sqrt e / 4) 0) ^ 2 by
    have hcomb1 : e * ((12 * m - 7) - 12 * Real.log 2 * a ^ 2) ≤ 6 * u - 7 * e := by
      have ha2e : e * a ^ 2 = B ^ 2 := by
        simp only [a]; rw [div_pow, Real.sq_sqrt he_pos.le]; field_simp [he_pos.ne']
      have h1 : e * ((12 * m - 7) - 12 * Real.log 2 * a ^ 2) = 12 * m * e - 7 * e - 12 * Real.log 2 * (e * a ^ 2) := by ring
      rw [h1, ha2e]; linarith
    have hcomb2 : e * (10 * ((max (1 - m - e / 2) 0) ^ 2 / (1 - m ^ 2)) * (max (Real.sqrt 2 * a - Real.sqrt e / 4) 0) ^ 2) ≤
        (5 / 2) * Fsplit ^ 2 / (1 - m ^ 2) := by
      have hscale : Real.sqrt e * max (Real.sqrt 2 * a - Real.sqrt e / 4) 0 = max (Real.sqrt 2 * B - e / 4) 0 := by
        rw [mul_comm, max_mul_of_nonneg _ _ hsqe_pos.le]
        congr 1
        · have h1 : Real.sqrt 2 * a * Real.sqrt e = Real.sqrt 2 * B := by simp only [a]; field_simp [hsqe_pos.ne']
          have h2 : Real.sqrt e / 4 * Real.sqrt e = e / 4 := by
            have := Real.mul_self_sqrt he_pos.le; linarith
          linarith
        · ring
      have hsq_sc : e * (max (Real.sqrt 2 * a - Real.sqrt e / 4) 0) ^ 2 = (max (Real.sqrt 2 * B - e / 4) 0) ^ 2 := by
        have := congrArg (· ^ 2) hscale
        rw [mul_pow, Real.sq_sqrt he_pos.le] at this; exact this
      have hL : e * (10 * ((max (1 - m - e / 2) 0) ^ 2 / (1 - m ^ 2)) * (max (Real.sqrt 2 * a - Real.sqrt e / 4) 0) ^ 2) =
          (5 / 2) * (4 * (max (1 - m - e / 2) 0) ^ 2 * (max (Real.sqrt 2 * B - e / 4) 0) ^ 2) / (1 - m ^ 2) := by
        rw [← hsq_sc]; ring
      rw [hL]
      exact div_le_div_of_nonneg_right (by linarith) h1m2_pos.le
    have hmul_pos := mul_pos he_pos hdiv
    linarith
  set Fcoef := 10 * ((max (1 - m - e / 2) 0) ^ 2 / (1 - m ^ 2))
  have hFcoef_nn : 0 ≤ Fcoef := by positivity
  have hFcoef_le : 2 * Fcoef ≤ 12 * Real.log 2 := by
    have hmax_le : max (1 - m - e / 2) 0 ≤ 1 - m := max_le (by linarith) (by linarith)
    have hsq_le : (max (1 - m - e / 2) 0) ^ 2 ≤ (1 - m) ^ 2 := by nlinarith only [hmax_le, le_max_right (1 - m - e / 2) 0]
    have hfrac : (1 - m) ^ 2 / (1 - m ^ 2) = (1 - m) / (1 + m) := by
      rw [show 1 - m ^ 2 = (1 - m) * (1 + m) by ring]
      field_simp [show 1 - m ≠ 0 by linarith, show 1 + m ≠ 0 by linarith]
    have hmono_m : (1 - m) / (1 + m) ≤ (1 - 5997 / 10000) / (1 + 5997 / 10000) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h1 : Fcoef ≤ 10 * ((1 - 5997 / 10000) / (1 + 5997 / 10000)) := by
      have : (max (1 - m - e / 2) 0) ^ 2 / (1 - m ^ 2) ≤ (1 - m) ^ 2 / (1 - m ^ 2) :=
        div_le_div_of_nonneg_right hsq_le h1m2_pos.le
      simp only [Fcoef]; linarith
    linarith [hlog2.1]
  have hdec_a :
      -12 * Real.log 2 * a_max ^ 2 + Fcoef * (max (Real.sqrt 2 * a_max - Real.sqrt e / 4) 0) ^ 2 ≤
      -12 * Real.log 2 * a ^ 2 + Fcoef * (max (Real.sqrt 2 * a - Real.sqrt e / 4) 0) ^ 2 := by
    set p1 := max (Real.sqrt 2 * a - Real.sqrt e / 4) 0
    set p2 := max (Real.sqrt 2 * a_max - Real.sqrt e / 4) 0
    have hp1_nn : 0 ≤ p1 := le_max_right _ _
    have hp2_nn : 0 ≤ p2 := le_max_right _ _
    have hp_le : p1 ≤ p2 := max_le_max_right 0 (by nlinarith only [ha_le_max, Real.sqrt_nonneg 2])
    have hp_diff : p2 - p1 ≤ Real.sqrt 2 * (a_max - a) := by
      have h1 : Real.sqrt 2 * a - Real.sqrt e / 4 ≤ p1 := le_max_left _ _
      have h2 : p2 ≤ max (Real.sqrt 2 * a - Real.sqrt e / 4) 0 + Real.sqrt 2 * (a_max - a) := by
        apply max_le
        · linarith
        · linarith [hp1_nn, mul_nonneg (Real.sqrt_nonneg 2) (show 0 ≤ a_max - a by linarith)]
      linarith
    have hp_sum : p2 + p1 ≤ Real.sqrt 2 * (a_max + a) := by
      have h1 : p1 ≤ Real.sqrt 2 * a := max_le (by linarith) (mul_nonneg (Real.sqrt_nonneg 2) ha_nn)
      have h2 : p2 ≤ Real.sqrt 2 * a_max := max_le (by linarith) (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _))
      linarith
    have hp_sq_diff : p2 ^ 2 - p1 ^ 2 ≤ 2 * (a_max ^ 2 - a ^ 2) := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h1 : (p2 - p1) * (p2 + p1) ≤ (Real.sqrt 2 * (a_max - a)) * (Real.sqrt 2 * (a_max + a)) :=
        mul_le_mul hp_diff hp_sum (by linarith) (mul_nonneg (Real.sqrt_nonneg 2) (by linarith))
      nlinarith only [h1, hsq2]
    have ha_sq_diff : 0 ≤ a_max ^ 2 - a ^ 2 := by nlinarith only [ha_nn, ha_le_max]
    nlinarith only [hFcoef_nn, hFcoef_le, hp_sq_diff, ha_sq_diff]
  by_cases hm_big : (7 / 10 : ℝ) ≤ m
  · have ha2 : a_max ^ 2 = m / 11 := Real.sq_sqrt (by linarith)
    have hnonneg : 0 ≤ Fcoef * (max (Real.sqrt 2 * a_max - Real.sqrt e / 4) 0) ^ 2 := by positivity
    nlinarith only [hm_big, ha2, hnonneg, hlog2.2, hdec_a]
  push Not at hm_big
  have ha2 : a_max ^ 2 = m / 11 := Real.sq_sqrt (by linarith)
  have h1me : (1 - 1 / 5000 - m) / (1 + m) ≤ (max (1 - m - e / 2) 0) ^ 2 / (1 - m ^ 2) := by
    have hpos_m : 0 ≤ 1 - m - e / 2 := by linarith
    rw [max_eq_left hpos_m]
    have hnum : (1 - m) * (1 - 1 / 5000 - m) ≤ (1 - m - e / 2) ^ 2 := by nlinarith only [he_pos, he_le, hm_lt1]
    have hden : 1 - m ^ 2 = (1 - m) * (1 + m) := by ring
    rw [hden, div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (by linarith))]
    nlinarith only [hnum, hm_ge]
  have hpos_term : (32525 / 100000 : ℝ) ≤ max (Real.sqrt 2 * a_max - Real.sqrt e / 4) 0 := by
    have hsq2m : (329 / 1000 : ℝ) ≤ Real.sqrt 2 * a_max := by
      have h1 : (329 / 1000 : ℝ) ^ 2 ≤ 2 * (m / 11) := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by norm_num), Real.sqrt_mul (by norm_num)] at h2
      exact h2
    have hsqe : Real.sqrt e ≤ 15 / 1000 := by
      have h1 : e ≤ (15 / 1000 : ℝ) ^ 2 := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by norm_num)] at h2
    exact le_trans (by linarith) (le_max_left _ _)
  have hpos_sq : (32525 / 100000 : ℝ) ^ 2 ≤ (max (Real.sqrt 2 * a_max - Real.sqrt e / 4) 0) ^ 2 := by
    nlinarith only [hpos_term]
  have hF_lb : 10 * ((1 - 1 / 5000 - m) / (1 + m)) * (32525 / 100000 : ℝ) ^ 2 ≤
      Fcoef * (max (Real.sqrt 2 * a_max - Real.sqrt e / 4) 0) ^ 2 := by
    have h1 : 10 * ((1 - 1 / 5000 - m) / (1 + m)) ≤ Fcoef := by simp only [Fcoef]; linarith
    exact mul_le_mul h1 hpos_sq (by positivity) hFcoef_nn
  have hfinal : 0 < (12 - 12 * (694 / 1000 : ℝ) / 11) * m - 7 +
      10 * ((1 - 1 / 5000 - m) / (1 + m)) * (32525 / 100000 : ℝ) ^ 2 := by
    have h1mp : 0 < 1 + m := by linarith
    suffices hmul : 0 < (1 + m) * ((12 - 12 * (694 / 1000 : ℝ) / 11) * m - 7 +
        10 * ((1 - 1 / 5000 - m) / (1 + m)) * (32525 / 100000 : ℝ) ^ 2) by
      exact pos_of_mul_pos_right hmul h1mp.le
    have hsimp : (1 + m) * ((12 - 12 * (694 / 1000 : ℝ) / 11) * m - 7 +
        10 * ((1 - 1 / 5000 - m) / (1 + m)) * (32525 / 100000 : ℝ) ^ 2) =
        (1 + m) * ((12 - 12 * (694 / 1000 : ℝ) / 11) * m - 7) +
        10 * (1 - 1 / 5000 - m) * (32525 / 100000 : ℝ) ^ 2 := by
      field_simp [h1mp.ne']
    rw [hsimp]
    set δ := m - 5997 / 10000
    have hδ : 0 ≤ δ := by simp only [δ]; linarith
    have hm_eq : m = 5997 / 10000 + δ := by simp only [δ]; ring
    rw [hm_eq]
    nlinarith only [hδ]
  have hlog2_step : -12 * (694 / 1000 : ℝ) * (m / 11) ≤ -12 * Real.log 2 * a_max ^ 2 := by
    rw [ha2]; nlinarith only [hlog2.2, hm_ge]
  linarith

/-- **Generalized Yang–Zhang Lemma 4 (Finite Distribution Form)**:
Given ANY finite probability distribution `w` on `s` and `Q : α → ℝ` with `Q a ∈ [0, 1]`,
`m = ∑ w a * Q a ≥ m_target`, `0 < e = ∑ w a * binEnt (Q a) ≤ e_start`,
let `u = ∑ a, ∑ b, w a * w b * binEnt (Q a * Q b)` and
`Fsplit = ∑ a, ∑ b, w a * w b * (if Q a * Q b < 1 then (1 - Q a * Q b) * S(a,b) * √(1 - S(a,b)^2) else 0)`.
Then for `m_target = 5997 / 10000` and `e_start = 1 / 5000` (our frozen `cert_4002.json` WR target!):
`0 < 6 * u - 7 * e + (5 / 2) * Fsplit^2 / (1 - m^2)`! -/
theorem yang_zhang_lemma4_4002 {α : Type*} (s : Finset α) (w : α → ℝ) (Q : α → ℝ)
    (hw_nn : ∀ a ∈ s, 0 ≤ w a) (hw_sum : ∑ a ∈ s, w a = 1)
    (hQ_bd : ∀ a ∈ s, 0 ≤ Q a ∧ Q a ≤ 1)
    (hm_ge : (5997 / 10000 : ℝ) ≤ ∑ a ∈ s, w a * Q a)
    (he_pos : 0 < ∑ a ∈ s, w a * binEnt (Q a))
    (he_le : ∑ a ∈ s, w a * binEnt (Q a) ≤ 1 / 5000) :
    let m := ∑ a ∈ s, w a * Q a
    let e := ∑ a ∈ s, w a * binEnt (Q a)
    let u := ∑ a ∈ s, ∑ b ∈ s, w a * w b * binEnt (Q a * Q b)
    let Fsplit := ∑ a ∈ s, ∑ b ∈ s, w a * w b *
      (if Q a * Q b < 1 then
        let S := (Q a + Q b - 2 * Q a * Q b) / (1 - Q a * Q b)
        (1 - Q a * Q b) * (S * Real.sqrt (1 - S ^ 2))
      else 0)
    0 < 6 * u - 7 * e + (5 / 2) * Fsplit ^ 2 / (1 - m ^ 2) := by
  intro m e u Fsplit
  have hm_pos : 0 < m := by linarith
  have hm_lt1 : m < 1 := by
    by_contra hge; push Not at hge
    have h1 : m ≤ 1 := by
      calc m = ∑ a ∈ s, w a * Q a := rfl
        _ ≤ ∑ a ∈ s, w a * 1 := Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (hQ_bd a ha).2 (hw_nn a ha))
        _ = 1 := by simp [hw_sum]
    have hm1 : m = 1 := le_antisymm h1 hge
    -- If `m = 1`, then `w a * (1 - Q a) = 0` for all `a ∈ s`, so `e = 0`, contradicting `he_pos`!
    have hsum0 : ∑ a ∈ s, w a * (1 - Q a) = 0 := by
      have : ∑ a ∈ s, w a * (1 - Q a) = (∑ a ∈ s, w a) - m := by
        simp only [m, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _; ring
      linarith
    have he0 : e = 0 := by
      apply Finset.sum_eq_zero; intro a ha
      have hterm0 : w a * (1 - Q a) = 0 := by
        have hnn : ∀ b ∈ s, 0 ≤ w b * (1 - Q b) := fun b hb => mul_nonneg (hw_nn b hb) (by linarith [(hQ_bd b hb).2])
        exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 a ha
      rcases mul_eq_zero.mp hterm0 with hwa | hQa
      · rw [hwa, zero_mul]
      · have : Q a = 1 := by linarith
        rw [this, binEnt_one, mul_zero]
    linarith
  set B := ∑ a ∈ s, w a * (Q a * Real.sqrt (1 - Q a))
  have hB_nn : 0 ≤ B := Finset.sum_nonneg (fun a ha => mul_nonneg (hw_nn a ha) (mul_nonneg (hQ_bd a ha).1 (Real.sqrt_nonneg _)))
  -- Step 1 (`u ≥ 2 m e - 2 (log 2) B^2`): average `union_entropy_defect_le` over `(a, b) ∈ s × s`!
  have hu_ge : 2 * m * e - 2 * Real.log 2 * B ^ 2 ≤ u := by
    have hsum_ineq :
        ∑ a ∈ s, ∑ b ∈ s, w a * w b * (Q a * binEnt (Q b) + Q b * binEnt (Q a) - binEnt (Q a * Q b)) ≤
        ∑ a ∈ s, ∑ b ∈ s, w a * w b * (2 * Real.log 2 * Q a * Q b * Real.sqrt ((1 - Q a) * (1 - Q b))) := by
      apply Finset.sum_le_sum; intro a ha
      apply Finset.sum_le_sum; intro b hb
      exact mul_le_mul_of_nonneg_left
        (union_entropy_defect_le (hQ_bd a ha).1 (hQ_bd a ha).2 (hQ_bd b hb).1 (hQ_bd b hb).2)
        (mul_nonneg (hw_nn a ha) (hw_nn b hb))
    have hLHS : ∑ a ∈ s, ∑ b ∈ s, w a * w b * (Q a * binEnt (Q b) + Q b * binEnt (Q a) - binEnt (Q a * Q b)) =
        2 * m * e - u := by
      have h1 : ∑ a ∈ s, ∑ b ∈ s, w a * w b * (Q a * binEnt (Q b)) = m * e := by
        simp only [m, e]; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
      have h2 : ∑ a ∈ s, ∑ b ∈ s, w a * w b * (Q b * binEnt (Q a)) = m * e := by
        rw [Finset.sum_comm]; simp only [m, e]; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      have hsplit : ∑ a ∈ s, ∑ b ∈ s, w a * w b * (Q a * binEnt (Q b) + Q b * binEnt (Q a) - binEnt (Q a * Q b)) =
          (∑ a ∈ s, ∑ b ∈ s, w a * w b * (Q a * binEnt (Q b))) +
          (∑ a ∈ s, ∑ b ∈ s, w a * w b * (Q b * binEnt (Q a))) - u := by
        simp only [u]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro a _
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro b _; ring
      rw [hsplit, h1, h2]; ring
    have hRHS : ∑ a ∈ s, ∑ b ∈ s, w a * w b * (2 * Real.log 2 * Q a * Q b * Real.sqrt ((1 - Q a) * (1 - Q b))) =
        2 * Real.log 2 * B ^ 2 := by
      rw [sq, Finset.sum_mul]
      simp only [B, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a ha
      apply Finset.sum_congr rfl; intro b hb
      rw [Real.sqrt_mul (by linarith [(hQ_bd a ha).2])]; ring
    linarith
  -- Step 2 (`B^2 ≤ m * e / 11`): 2-stage bootstrap via `tangent_g_le`!
  have hB2_le : B ^ 2 ≤ m * e / 11 := by
    set b := B / m
    have hb_nn : 0 ≤ b := div_nonneg hB_nn hm_pos.le
    -- Coarse bound `b^2 ≤ e / m` via Cauchy–Schwarz + `h(x) ≥ x(1-x)`!
    have hb2_coarse : b ^ 2 ≤ e / m := by
      have hcs : B ^ 2 ≤ m * ∑ a ∈ s, w a * (Q a * (1 - Q a)) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq s
          (fun a => Real.sqrt (w a * Q a))
          (fun a => Real.sqrt (w a * Q a * (1 - Q a)))
        have h1 : ∑ a ∈ s, Real.sqrt (w a * Q a) * Real.sqrt (w a * Q a * (1 - Q a)) = B := by
          apply Finset.sum_congr rfl; intro a ha
          have hwa := hw_nn a ha; have hqa := (hQ_bd a ha).1; have h1q : 0 ≤ 1 - Q a := by linarith [(hQ_bd a ha).2]
          rw [Real.sqrt_mul (mul_nonneg hwa hqa), ← mul_assoc, Real.mul_self_sqrt (mul_nonneg hwa hqa)]; ring
        have h2 : ∑ a ∈ s, Real.sqrt (w a * Q a) ^ 2 = m := by
          apply Finset.sum_congr rfl; intro a ha; exact Real.sq_sqrt (mul_nonneg (hw_nn a ha) (hQ_bd a ha).1)
        have h3 : ∑ a ∈ s, Real.sqrt (w a * Q a * (1 - Q a)) ^ 2 = ∑ a ∈ s, w a * (Q a * (1 - Q a)) := by
          apply Finset.sum_congr rfl; intro a ha
          rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (hw_nn a ha) (hQ_bd a ha).1) (by linarith [(hQ_bd a ha).2]))]; ring
        rw [h1, h2, h3] at h; exact h
      have hsum_le : ∑ a ∈ s, w a * (Q a * (1 - Q a)) ≤ e := by
        apply Finset.sum_le_sum; intro a ha
        have h2 := binEnt_ge_two_mul_prod (hQ_bd a ha).1 (hQ_bd a ha).2
        have h1 : Q a * (1 - Q a) ≤ binEnt (Q a) := by
          have : 0 ≤ Q a * (1 - Q a) := mul_nonneg (hQ_bd a ha).1 (by linarith [(hQ_bd a ha).2])
          linarith
        exact mul_le_mul_of_nonneg_left h1 (hw_nn a ha)
      have hB2_me : B ^ 2 ≤ m * e := le_trans hcs (mul_le_mul_of_nonneg_left hsum_le hm_pos.le)
      simp only [b]; rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]; nlinarith
    -- Bootstrap helper: for any `b0 ∈ (0, exp(-1))` with `b ≤ b0` and `tangent(b0, 1) ≤ 1`,
    -- `e / m ≥ b^2 * (1 - 2 log b0)`! (Wait: even stronger, evaluate tangent at `b` itself when `b > 0`!)
    by_cases hB0 : B = 0
    · rw [hB0, zero_pow (by decide)]; positivity
    have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
    have hb_pos : 0 < b := div_pos hB_pos hm_pos
    have h50 := log_50_150_bounds
    have hexp_inv : (1 / 3 : ℝ) < Real.exp (-1) := by
      have h1_lt : (1 : ℝ) < Real.log 3 := by
        have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
        have h2 := log_two_bounds.1
        have : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
        norm_num at h; linarith
      have hexp1 : Real.exp 1 < 3 := by
        have := Real.exp_lt_exp.mpr h1_lt; rwa [Real.exp_log (by norm_num)] at this
      rw [Real.exp_neg, one_div]; exact inv_lt_inv₀ (by norm_num) (Real.exp_pos 1) |>.mpr hexp1
    -- Stage 1: `b ≤ 1 / 50` (since `b^2 ≤ e / m ≤ (1/5000)/(2999/5000) = 1/2999 < 1/2500 = (1/50)^2`)!
    have hb_le1 : b ≤ 1 / 50 := by
      have h1 : b ^ 2 ≤ (1 / 50 : ℝ) ^ 2 := by
        have : e / m ≤ 2 / 5997 := by rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
        linarith
      nlinarith
    -- Reusable Jensen step: if `b ≤ b_cap ≤ 1 / 50`, then `b^2 * (1 - 2 log b) ≤ e / m`!
    have hjensen_g : b ^ 2 * (1 - 2 * Real.log b) ≤ e / m := by
      have hb_exp : b < Real.exp (-1) := by linarith
      have hlogb_neg : Real.log b ≤ 0 := Real.log_nonpos hb_pos.le (by linarith)
      have htan1 : b ^ 2 * (1 - 2 * Real.log b) + (1 - b) * (-4 * b * Real.log b) ≤ 1 := by
        have hneg_bl : 0 ≤ -b * Real.log b := by nlinarith
        have hblog_tight : -b * Real.log b ≤ 3 / 25 := by
          have h1 : -Real.log b = Real.log 50 + Real.log (1 / (50 * b)) := by
            rw [← Real.log_mul (by norm_num) (by positivity)]
            have : (50 : ℝ) * (1 / (50 * b)) = b⁻¹ := by field_simp [hb_pos.ne']
            rw [this, Real.log_inv]
          have h2 : Real.log 50 ≤ 6 := le_trans (Real.log_le_log (by norm_num) (by norm_num : (50 : ℝ) ≤ 150)) h50.2.2
          have h3 : Real.log (1 / (50 * b)) ≤ 1 / (50 * b) - 1 := Real.log_le_sub_one_of_pos (by positivity)
          have h4 : -Real.log b ≤ 5 + 1 / (50 * b) := by linarith
          have hm := mul_le_mul_of_nonneg_left h4 hb_pos.le
          have h5 : b * (5 + 1 / (50 * b)) = 5 * b + 1 / 50 := by field_simp [hb_pos.ne']
          linarith
        nlinarith
      -- Apply `tangent_g_le` to `t_a = √(1 - Q a)` weighted by `w a * Q a / m`!
      have hsum_tan :
          ∑ a ∈ s, (w a * Q a) * (b ^ 2 * (1 - 2 * Real.log b) + (Real.sqrt (1 - Q a) - b) * (-4 * b * Real.log b)) ≤
          ∑ a ∈ s, w a * binEnt (Q a) := by
        apply Finset.sum_le_sum; intro a ha
        have hwa := hw_nn a ha; have hqa := (hQ_bd a ha).1; have hqa1 := (hQ_bd a ha).2
        have hta0 : 0 ≤ Real.sqrt (1 - Q a) := Real.sqrt_nonneg _
        have hta1 : Real.sqrt (1 - Q a) ≤ 1 := calc
          Real.sqrt (1 - Q a) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
          _ = 1 := Real.sqrt_one
        have htan := tangent_g_le hb_pos hb_exp htan1 hta0 hta1
        have hterm_le : Q a * (if Real.sqrt (1 - Q a) = 0 then 0 else Real.sqrt (1 - Q a) ^ 2 * (1 - 2 * Real.log (Real.sqrt (1 - Q a)))) ≤
            binEnt (Q a) := by
          rcases eq_or_lt_of_le hqa1 with h1 | hlt1
          · rw [h1]; simp [binEnt_one]
          · have h1q : 0 < 1 - Q a := by linarith
            have hsq_pos : 0 < Real.sqrt (1 - Q a) := Real.sqrt_pos.mpr h1q
            simp only [hsq_pos.ne', ↓reduceIte, Real.sq_sqrt h1q.le]
            have hlog_sq : 2 * Real.log (Real.sqrt (1 - Q a)) = Real.log (1 - Q a) := by
              conv_rhs => rw [← Real.sq_sqrt h1q.le]
              rw [Real.log_pow]; push_cast; ring
            rw [hlog_sq, ← mul_assoc]
            exact binEnt_ge_x_one_sub_x_mul_one_sub_log hqa hlt1
        have hm1 := mul_le_mul_of_nonneg_left htan (mul_nonneg hwa hqa)
        have hm2 := mul_le_mul_of_nonneg_left hterm_le hwa
        linarith
      have hLHS_eq :
          ∑ a ∈ s, (w a * Q a) * (b ^ 2 * (1 - 2 * Real.log b) + (Real.sqrt (1 - Q a) - b) * (-4 * b * Real.log b)) =
          m * (b ^ 2 * (1 - 2 * Real.log b)) := by
        have h1 : ∑ a ∈ s, (w a * Q a) * (b ^ 2 * (1 - 2 * Real.log b) + (Real.sqrt (1 - Q a) - b) * (-4 * b * Real.log b)) =
            (b ^ 2 * (1 - 2 * Real.log b)) * m + (-4 * b * Real.log b) * (B - b * m) := by
          simp only [m, B, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro a _; ring
        have hbm : b * m = B := div_mul_cancel₀ B hm_pos.ne'
        rw [h1, hbm, sub_self, mul_zero, add_zero]; ring
      rw [hLHS_eq] at hsum_tan
      exact (le_div_iff₀ hm_pos).mpr (by linarith)
    -- Stage 1 consequence: `1 - 2 log b ≥ 1 + 2 log 50 ≥ 8`, so `b^2 ≤ e / (8 m) ≤ 1 / (8 * 2999) ≤ (1 / 150)^2`!
    have hlogb_1 : -Real.log b ≥ 7 / 2 := by
      have h1 := Real.log_le_log hb_pos hb_le1
      rw [one_div, Real.log_inv] at h1; linarith [h50.1]
    have hb_le2 : b ≤ 1 / 150 := by
      have h8 : 8 * b ^ 2 ≤ e / m := by nlinarith
      have h1 : b ^ 2 ≤ (1 / 150 : ℝ) ^ 2 := by
        have : e / m ≤ 2 / 5997 := by rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
        linarith
      nlinarith
    -- Stage 2 consequence: `1 - 2 log b ≥ 1 + 2 log 150 ≥ 11`, so `11 * b^2 ≤ e / m`, i.e., `B^2 ≤ m * e / 11`!
    have hlogb_2 : -Real.log b ≥ 5 := by
      have h1 := Real.log_le_log hb_pos hb_le2
      rw [one_div, Real.log_inv] at h1; linarith [h50.2.1]
    have h11 : 11 * b ^ 2 ≤ e / m := by nlinarith
    have hB2_eq : b ^ 2 = B ^ 2 / m ^ 2 := div_pow B m 2
    rw [hB2_eq, mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos] at h11
    nlinarith
  -- Step 3 (`Fsplit ≥ 2 * (1 - m - e/2)_+ * (√2 B - e/4)_+`):
  have hF_ge : 2 * max (1 - m - e / 2) 0 * max (Real.sqrt 2 * B - e / 4) 0 ≤ Fsplit := by
    have hsum_F :
        ∑ a ∈ s, ∑ b ∈ s, w a * w b *
          (Q a * Real.sqrt (1 - Q a ^ 2) * ((1 - Q b) * Real.sqrt (1 - Q b)) +
           Q b * Real.sqrt (1 - Q b ^ 2) * ((1 - Q a) * Real.sqrt (1 - Q a))) ≤ Fsplit := by
      apply Finset.sum_le_sum; intro a ha
      apply Finset.sum_le_sum; intro b hb
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw_nn a ha) (hw_nn b hb))
      by_cases hlt : Q a * Q b < 1
      · simp only [hlt, ↓reduceIte]
        exact (split_lower_pointwise (hQ_bd a ha).1 (hQ_bd a ha).2 (hQ_bd b hb).1 (hQ_bd b hb).2).2.2 hlt
      · simp only [hlt, ↓reduceIte]
        have hQa1 : Q a = 1 := by nlinarith [(hQ_bd a ha).1, (hQ_bd a ha).2, (hQ_bd b hb).1, (hQ_bd b hb).2]
        have hQb1 : Q b = 1 := by nlinarith [(hQ_bd a ha).1, (hQ_bd a ha).2, (hQ_bd b hb).1, (hQ_bd b hb).2]
        simp [hQa1, hQb1]
    set I1 := ∑ a ∈ s, w a * ((1 - Q a) * Real.sqrt (1 - Q a))
    set I2 := ∑ a ∈ s, w a * (Q a * Real.sqrt (1 - Q a ^ 2))
    have hI1_nn : 0 ≤ I1 := Finset.sum_nonneg (fun a ha => mul_nonneg (hw_nn a ha) (mul_nonneg (by linarith [(hQ_bd a ha).2]) (Real.sqrt_nonneg _)))
    have hI2_nn : 0 ≤ I2 := Finset.sum_nonneg (fun a ha => mul_nonneg (hw_nn a ha) (mul_nonneg (hQ_bd a ha).1 (Real.sqrt_nonneg _)))
    have hLHS_eq : ∑ a ∈ s, ∑ b ∈ s, w a * w b *
        (Q a * Real.sqrt (1 - Q a ^ 2) * ((1 - Q b) * Real.sqrt (1 - Q b)) +
         Q b * Real.sqrt (1 - Q b ^ 2) * ((1 - Q a) * Real.sqrt (1 - Q a))) = 2 * I1 * I2 := by
      have h1 : ∑ a ∈ s, ∑ b ∈ s, w a * w b * (Q a * Real.sqrt (1 - Q a ^ 2) * ((1 - Q b) * Real.sqrt (1 - Q b))) = I2 * I1 := by
        simp only [I1, I2]; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
      have h2 : ∑ a ∈ s, ∑ b ∈ s, w a * w b * (Q b * Real.sqrt (1 - Q b ^ 2) * ((1 - Q a) * Real.sqrt (1 - Q a))) = I2 * I1 := by
        rw [Finset.sum_comm]; simp only [I1, I2]; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      have hsp : ∑ a ∈ s, ∑ b ∈ s, w a * w b *
          (Q a * Real.sqrt (1 - Q a ^ 2) * ((1 - Q b) * Real.sqrt (1 - Q b)) +
           Q b * Real.sqrt (1 - Q b ^ 2) * ((1 - Q a) * Real.sqrt (1 - Q a))) =
          (∑ a ∈ s, ∑ b ∈ s, w a * w b * (Q a * Real.sqrt (1 - Q a ^ 2) * ((1 - Q b) * Real.sqrt (1 - Q b)))) +
          (∑ a ∈ s, ∑ b ∈ s, w a * w b * (Q b * Real.sqrt (1 - Q b ^ 2) * ((1 - Q a) * Real.sqrt (1 - Q a)))) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro b _; ring
      rw [hsp, h1, h2]; ring
    have hI1_ge : 1 - m - e / 2 ≤ I1 := by
      have hpt : ∑ a ∈ s, w a * ((1 - Q a) - (1 - Q a) * Real.sqrt (1 - Q a)) ≤ e / 2 := by
        calc ∑ a ∈ s, w a * ((1 - Q a) - (1 - Q a) * Real.sqrt (1 - Q a))
            ≤ ∑ a ∈ s, w a * (binEnt (Q a) / 2) := Finset.sum_le_sum (fun a ha =>
              mul_le_mul_of_nonneg_left (split_lower_pointwise (hQ_bd a ha).1 (hQ_bd a ha).2 (hQ_bd a ha).1 (hQ_bd a ha).2).1 (hw_nn a ha))
          _ = e / 2 := by simp only [e, Finset.sum_div]; apply Finset.sum_congr rfl; intro a _; ring
      have hL : ∑ a ∈ s, w a * ((1 - Q a) - (1 - Q a) * Real.sqrt (1 - Q a)) = 1 - m - I1 := by
        have h1m : ∑ a ∈ s, w a * (1 - Q a) = 1 - m := by
          calc ∑ a ∈ s, w a * (1 - Q a)
              = (∑ a ∈ s, w a) - ∑ a ∈ s, w a * Q a := by
                rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _; ring
            _ = 1 - m := by simp only [m, hw_sum]
        rw [← h1m]; simp only [I1, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _; ring
      linarith
    have hI2_ge : Real.sqrt 2 * B - e / 4 ≤ I2 := by
      have hpt : ∑ a ∈ s, w a * (Q a * Real.sqrt (1 - Q a) * (Real.sqrt 2 - Real.sqrt (1 + Q a))) ≤ e / 4 := by
        calc ∑ a ∈ s, w a * (Q a * Real.sqrt (1 - Q a) * (Real.sqrt 2 - Real.sqrt (1 + Q a)))
            ≤ ∑ a ∈ s, w a * (Q a * (1 - Q a) / 2) := by
              apply Finset.sum_le_sum; intro a ha
              apply mul_le_mul_of_nonneg_left _ (hw_nn a ha)
              have h1 := (split_lower_pointwise (hQ_bd a ha).1 (hQ_bd a ha).2 (hQ_bd a ha).1 (hQ_bd a ha).2).2.1
              have hsq_le : Real.sqrt (1 - Q a) ≤ 1 := calc
                Real.sqrt (1 - Q a) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [(hQ_bd a ha).1])
                _ = 1 := Real.sqrt_one
              have hdiff_nn : 0 ≤ Real.sqrt 2 - Real.sqrt (1 + Q a) := by
                have := Real.sqrt_le_sqrt (show 1 + Q a ≤ 2 by linarith [(hQ_bd a ha).2]); linarith
              calc Q a * Real.sqrt (1 - Q a) * (Real.sqrt 2 - Real.sqrt (1 + Q a))
                  ≤ Q a * 1 * ((1 - Q a) / 2) := by
                    have ha1 : Q a * Real.sqrt (1 - Q a) ≤ Q a * 1 := mul_le_mul_of_nonneg_left hsq_le (hQ_bd a ha).1
                    exact mul_le_mul ha1 h1 hdiff_nn (by linarith [(hQ_bd a ha).1])
                _ = Q a * (1 - Q a) / 2 := by ring
          _ ≤ ∑ a ∈ s, w a * (binEnt (Q a) / 4) := by
              apply Finset.sum_le_sum; intro a ha
              have hb := binEnt_ge_two_mul_prod (hQ_bd a ha).1 (hQ_bd a ha).2
              exact mul_le_mul_of_nonneg_left (by linarith) (hw_nn a ha)
          _ = e / 4 := by simp only [e, Finset.sum_div]; apply Finset.sum_congr rfl; intro a _; ring
      have hL : ∑ a ∈ s, w a * (Q a * Real.sqrt (1 - Q a) * (Real.sqrt 2 - Real.sqrt (1 + Q a))) =
          Real.sqrt 2 * B - I2 := by
        have hsq_prod : ∀ a ∈ s, Real.sqrt (1 - Q a) * Real.sqrt (1 + Q a) = Real.sqrt (1 - Q a ^ 2) := by
          intro a ha
          rw [← Real.sqrt_mul (by linarith [(hQ_bd a ha).2]), show (1 - Q a) * (1 + Q a) = 1 - Q a ^ 2 by ring]
        simp only [B, I2, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro a ha
        rw [← hsq_prod a ha]; ring
      linarith
    have hm1 : max (1 - m - e / 2) 0 ≤ I1 := max_le hI1_ge hI1_nn
    have hm2 : max (Real.sqrt 2 * B - e / 4) 0 ≤ I2 := max_le hI2_ge hI2_nn
    have hprod : 2 * max (1 - m - e / 2) 0 * max (Real.sqrt 2 * B - e / 4) 0 ≤ 2 * I1 * I2 := by
      have := mul_le_mul hm1 hm2 (le_max_right _ _) hI1_nn
      linarith
    linarith
  -- Step 4: Combine via `lemma4_4002_algebra`!
  exact lemma4_4002_algebra hm_ge hm_lt1 he_pos he_le hB_nn hu_ge hB2_le hF_ge

end YangZhangLemma4

end
