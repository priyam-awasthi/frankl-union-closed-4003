module
-- Adapted from lukeivers/frankl-union-closed-4002-lean4 @ 5a66e6cc (Apache-2.0): imports renamed to Submission.Frankl4003.*.

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-
Frankl's Union-Closed Sets Conjecture — Lean 4.36.0 Certification Library
Layer 2: `RationalLogCert.lean`
Zero-`Real.log`-in-box reflective rational interval-arithmetic & integer supporting-plane engine:
  1. Isolated zero-calculus range-reduced `atanh` series lemma bounding `Real.log r` for every
     positive rational `r : ℚ` via exact powers of 2 (`logInterval_sound`).
  2. Exact integer repeated-squaring upper bound on `Real.exp` (`expUpperInt_sound`) and pure-integer
     Yang–Zhang (`hexagon:2612.01413v1`) Lemma 3 supporting-plane checker (`checkYZPairCert_sound`).
  3. Certified rational interval arithmetic for `entTerm`, binary entropy `binEnt h(p)`, and
     union entropy `h(p + q - p*q)` on any rational box `[lo, hi]`, plus analytic boundary lemmas
     near `p → 0` and `p → 1` (zero derivatives!).
  4. Reusable reflective subdivision checker `checkCover : List RatBox → Bool` verified via pure
     kernel `decide` (ZERO `native_decide`, ZERO `sorry`, standard axioms only).
-/

@[expose] public section

open Finset BigOperators

namespace RationalLogCert

/-! ### Section 1: Self-Contained Zero-Calculus `atanh` Series Bounds -/

/-- Single-term Shannon entropy `-p log p` (with `0 log 0 = 0`, in nats). -/
noncomputable def entTerm (p : ℝ) : ℝ :=
  if p = 0 then 0 else -p * Real.log p

/-- Binary Shannon entropy `h(p) = -p log p - (1 - p) log (1 - p)` (in nats). -/
noncomputable def binEnt (p : ℝ) : ℝ :=
  entTerm p + entTerm (1 - p)

lemma entTerm_zero : entTerm 0 = 0 := by simp [entTerm]
lemma entTerm_one : entTerm 1 = 0 := by simp [entTerm]

lemma entTerm_eq_of_pos {p : ℝ} (hp : 0 < p) : entTerm p = -p * Real.log p := by
  simp [entTerm, hp.ne']

lemma entTerm_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ entTerm p := by
  by_cases h0 : p = 0
  · simp [entTerm, h0]
  · have hp : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
    rw [entTerm_eq_of_pos hp]
    have hlog : Real.log p ≤ 0 := Real.log_nonpos hp0 hp1
    nlinarith

lemma binEnt_symm (p : ℝ) : binEnt (1 - p) = binEnt p := by
  unfold binEnt; ring_nf

private lemma pow_succ_sub_bounds {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * a ^ m ≤ (a + 1) ^ (m + 1) - a ^ (m + 1) ∧
    (a + 1) ^ (m + 1) - a ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * (a + 1) ^ m := by
  have hgeom : (a + 1) ^ (m + 1) - a ^ (m + 1) =
      ∑ r ∈ Finset.range (m + 1), (a + 1) ^ r * a ^ (m - r) := by
    have h := geom_sum₂_mul (a + 1) a (m + 1)
    have hsub : a + 1 - a = 1 := by ring
    rw [hsub, mul_one] at h
    exact h.symm
  rw [hgeom]
  constructor
  · calc
      ((m + 1 : ℕ) : ℝ) * a ^ m = ∑ _r ∈ Finset.range (m + 1), a ^ m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Finset.range (m + 1), (a + 1) ^ r * a ^ (m - r) := by
        apply Finset.sum_le_sum; intro r hr
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h1 : a ^ r ≤ (a + 1) ^ r := pow_le_pow_left₀ ha (by linarith) r
        have h2 : a ^ r * a ^ (m - r) = a ^ m := by rw [← pow_add, Nat.add_sub_cancel' hrm]
        have h3 : a ^ r * a ^ (m - r) ≤ (a + 1) ^ r * a ^ (m - r) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg ha _)
        linarith
  · calc
      ∑ r ∈ Finset.range (m + 1), (a + 1) ^ r * a ^ (m - r)
          ≤ ∑ _r ∈ Finset.range (m + 1), (a + 1) ^ m := by
            apply Finset.sum_le_sum; intro r hr
            have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have h1 : a ^ (m - r) ≤ (a + 1) ^ (m - r) := pow_le_pow_left₀ ha (by linarith) _
            have h2 : (a + 1) ^ r * (a + 1) ^ (m - r) = (a + 1) ^ m := by
              rw [← pow_add, Nat.add_sub_cancel' hrm]
            have h3 : (a + 1) ^ r * a ^ (m - r) ≤ (a + 1) ^ r * (a + 1) ^ (m - r) :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) _)
            linarith
      _ = ((m + 1 : ℕ) : ℝ) * (a + 1) ^ m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma riemann_pow_bounds {M : ℕ} (hM : 0 < M) (m : ℕ) :
    (∑ k ∈ Finset.range M, ((k : ℝ) / (M : ℝ)) ^ m) / (M : ℝ) ≤ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ∧
    (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
      (∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ m) / (M : ℝ) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have htelesc : ∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) ^ (m + 1) - (k : ℝ) ^ (m + 1)) =
      (M : ℝ) ^ (m + 1) := by
    have h := Finset.sum_range_sub (fun k : ℕ => (k : ℝ) ^ (m + 1)) M
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hlo : ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range M, (k : ℝ) ^ m ≤ (M : ℝ) ^ (m + 1) := by
    rw [← htelesc, Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have h := (pow_succ_sub_bounds (Nat.cast_nonneg k) m).1
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hhi : (M : ℝ) ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ m := by
    rw [← htelesc, Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have h := (pow_succ_sub_bounds (Nat.cast_nonneg k) m).2
    simpa [Nat.cast_add, Nat.cast_one] using h
  constructor
  · have hrew : (∑ k ∈ Finset.range M, ((k : ℝ) / (M : ℝ)) ^ m) / (M : ℝ) =
        (∑ k ∈ Finset.range M, (k : ℝ) ^ m) / (M : ℝ) ^ (m + 1) := by
      simp_rw [div_pow]; rw [← Finset.sum_div, div_div, ← pow_succ]
    rw [hrew, div_le_div_iff₀ (pow_pos hMr _) hmpos]; linarith
  · have hrew : (∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ m) / (M : ℝ) =
        (∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ m) / (M : ℝ) ^ (m + 1) := by
      simp_rw [div_pow]; rw [← Finset.sum_div, div_div, ← pow_succ]
    rw [hrew, div_le_div_iff₀ hmpos (pow_pos hMr _)]; linarith

/-- **Isolated Master `atanh` Series Lemma (Zero Calculus)**:
For every `K : ℕ` and every `t ∈ [0, 1)`,
`2 * ∑_{j < K} t^(2j+1)/(2j+1) ≤ log ((1 + t) / (1 - t)) ≤ 2 * ∑_{j < K} t^(2j+1)/(2j+1) + 2*t^(2K+1)/((2K+1)*(1 - t^2))`. -/
theorem atanh_series_bounds (K : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (∑ j ∈ Finset.range K, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) ≤
      Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (∑ j ∈ Finset.range K, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) +
      2 * t ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - t ^ 2)) := by
  have hriemann : ∀ M : ℕ, 0 < M →
      let d := t / (M : ℝ)
      (∑ k ∈ Finset.range M, (2 * d / (1 - ((k : ℝ) * d) ^ 2) - d ^ 2)) ≤
        Real.log ((1 + t) / (1 - t)) ∧
      Real.log ((1 + t) / (1 - t)) ≤
        (∑ k ∈ Finset.range M, (2 * d / (1 - (((k + 1 : ℕ) : ℝ) * d) ^ 2) + d ^ 2)) := by
    intro M hM d
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hd0 : 0 ≤ d := div_nonneg ht0 hMr.le
    have htel1 : Real.log (1 + t) =
        ∑ k ∈ Finset.range M, (Real.log (1 + ((k + 1 : ℕ) : ℝ) * d) - Real.log (1 + (k : ℝ) * d)) := by
      have h := Finset.sum_range_sub (fun k : ℕ => Real.log (1 + (k : ℝ) * d)) M
      have hMd : (M : ℝ) * d = t := mul_div_cancel₀ t hMr.ne'
      simp only [Nat.cast_zero, zero_mul, add_zero, Real.log_one, sub_zero, hMd] at h
      exact h.symm
    have htel2 : -Real.log (1 - t) =
        ∑ k ∈ Finset.range M, (Real.log (1 - (k : ℝ) * d) - Real.log (1 - ((k + 1 : ℕ) : ℝ) * d)) := by
      have h := Finset.sum_range_sub (fun k : ℕ => -Real.log (1 - (k : ℝ) * d)) M
      have hMd : (M : ℝ) * d = t := mul_div_cancel₀ t hMr.ne'
      simp only [Nat.cast_zero, zero_mul, sub_zero, Real.log_one, neg_zero, hMd] at h
      rw [← h]; apply Finset.sum_congr rfl; intro k _; ring
    have hlog_eq : Real.log ((1 + t) / (1 - t)) =
        ∑ k ∈ Finset.range M,
          ((Real.log (1 + ((k + 1 : ℕ) : ℝ) * d) - Real.log (1 + (k : ℝ) * d)) +
           (Real.log (1 - (k : ℝ) * d) - Real.log (1 - ((k + 1 : ℕ) : ℝ) * d))) := by
      rw [Real.log_div (by linarith) (by linarith), Finset.sum_add_distrib, ← htel1]
      linarith [htel2]
    rw [hlog_eq]
    constructor <;> apply Finset.sum_le_sum <;> intro k hk
    · have hkM : (k + 1 : ℕ) ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hk1_le : ((k + 1 : ℕ) : ℝ) * d ≤ t := by
        have hle : ((k + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hkM
        calc ((k + 1 : ℕ) : ℝ) * d ≤ (M : ℝ) * d := mul_le_mul_of_nonneg_right hle hd0
          _ = t := mul_div_cancel₀ t hMr.ne'
      set a := (k : ℝ) * d
      set b := ((k + 1 : ℕ) : ℝ) * d
      have hba : b = a + d := by simp [a, b, Nat.cast_add, add_mul]
      have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hd0
      have hb1 : b < 1 := lt_of_le_of_lt hk1_le ht1
      have ha1 : a < 1 := by linarith
      have h1 : d / (1 + b) ≤ Real.log (1 + b) - Real.log (1 + a) := by
        rw [← Real.log_div (by linarith) (by linarith)]
        have h := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith : 0 < 1 + b) (by linarith : 0 < 1 + a))
        have heq : 1 - ((1 + b) / (1 + a))⁻¹ = d / (1 + b) := by
          rw [inv_div]; field_simp [show 1 + b ≠ 0 by linarith, show 1 + a ≠ 0 by linarith]; linarith
        linarith
      have h2 : d / (1 - a) ≤ Real.log (1 - a) - Real.log (1 - b) := by
        rw [← Real.log_div (by linarith) (by linarith)]
        have h := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith : 0 < 1 - a) (by linarith : 0 < 1 - b))
        have heq : 1 - ((1 - a) / (1 - b))⁻¹ = d / (1 - a) := by
          rw [inv_div]; field_simp [show 1 - a ≠ 0 by linarith, show 1 - b ≠ 0 by linarith]; linarith
        linarith
      have h3 : d / (1 + a) - d ^ 2 ≤ d / (1 + b) := by
        have hdiff : d / (1 + a) - d / (1 + b) = d ^ 2 / ((1 + a) * (1 + b)) := by
          field_simp [show 1 + a ≠ 0 by linarith, show 1 + b ≠ 0 by linarith]; nlinarith
        have hden : 1 ≤ (1 + a) * (1 + b) := by nlinarith
        have hle : d ^ 2 / ((1 + a) * (1 + b)) ≤ d ^ 2 := div_le_self (sq_nonneg d) hden
        linarith
      have h4 : d / (1 + a) + d / (1 - a) = 2 * d / (1 - a ^ 2) := by
        field_simp [show 1 + a ≠ 0 by linarith, show 1 - a ≠ 0 by linarith,
          show 1 - a ^ 2 ≠ 0 by nlinarith]; ring
      linarith
    · have hkM : (k + 1 : ℕ) ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hk1_le : ((k + 1 : ℕ) : ℝ) * d ≤ t := by
        have hle : ((k + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hkM
        calc ((k + 1 : ℕ) : ℝ) * d ≤ (M : ℝ) * d := mul_le_mul_of_nonneg_right hle hd0
          _ = t := mul_div_cancel₀ t hMr.ne'
      set a := (k : ℝ) * d
      set b := ((k + 1 : ℕ) : ℝ) * d
      have hba : b = a + d := by simp [a, b, Nat.cast_add, add_mul]
      have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hd0
      have hb1 : b < 1 := lt_of_le_of_lt hk1_le ht1
      have ha1 : a < 1 := by linarith
      have h1 : Real.log (1 + b) - Real.log (1 + a) ≤ d / (1 + a) := by
        rw [← Real.log_div (by linarith) (by linarith)]
        have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + b) (by linarith : 0 < 1 + a))
        have heq : (1 + b) / (1 + a) - 1 = d / (1 + a) := by
          field_simp [show 1 + a ≠ 0 by linarith]; linarith
        linarith
      have h2 : Real.log (1 - a) - Real.log (1 - b) ≤ d / (1 - b) := by
        rw [← Real.log_div (by linarith) (by linarith)]
        have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 - a) (by linarith : 0 < 1 - b))
        have heq : (1 - a) / (1 - b) - 1 = d / (1 - b) := by
          field_simp [show 1 - b ≠ 0 by linarith]; linarith
        linarith
      have h3 : d / (1 + a) ≤ d / (1 + b) + d ^ 2 := by
        have hdiff : d / (1 + a) - d / (1 + b) = d ^ 2 / ((1 + a) * (1 + b)) := by
          field_simp [show 1 + a ≠ 0 by linarith, show 1 + b ≠ 0 by linarith]; nlinarith
        have hden : 1 ≤ (1 + a) * (1 + b) := by nlinarith
        have hle : d ^ 2 / ((1 + a) * (1 + b)) ≤ d ^ 2 := div_le_self (sq_nonneg d) hden
        linarith
      have h4 : d / (1 + b) + d / (1 - b) = 2 * d / (1 - b ^ 2) := by
        field_simp [show 1 + b ≠ 0 by linarith, show 1 - b ≠ 0 by linarith,
          show 1 - b ^ 2 ≠ 0 by nlinarith]; ring
      linarith
  have hgeom_inv : ∀ u : ℝ, 0 ≤ u → u < 1 →
      1 / (1 - u ^ 2) = (∑ j ∈ Finset.range K, u ^ (2 * j)) + u ^ (2 * K) / (1 - u ^ 2) := by
    intro u hu0 hu1
    have hne : 1 - u ^ 2 ≠ 0 := by nlinarith
    have hg := geom_sum_mul (u ^ 2) K
    have hpow : ∀ j, (u ^ 2) ^ j = u ^ (2 * j) := fun j => (pow_mul u 2 j).symm
    simp_rw [hpow] at hg
    have hmul : ((∑ j ∈ Finset.range K, u ^ (2 * j)) * (1 - u ^ 2)) = 1 - u ^ (2 * K) := by
      have : (u ^ 2) ^ K = u ^ (2 * K) := (pow_mul u 2 K).symm
      linarith
    field_simp [hne]; linarith
  constructor
  · apply le_of_forall_pos_le_add; intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt ((t ^ 2 + 2 * (K : ℝ)) / ε + 1)
    have hMpos : 0 < M := by
      have : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
      exact_mod_cast this
    have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
    set d := t / (M : ℝ)
    have h1 := (hriemann M hMpos).1
    have h2 : ∑ k ∈ Finset.range M, (2 * d * ∑ j ∈ Finset.range K, ((k : ℝ) * d) ^ (2 * j)) ≤
        ∑ k ∈ Finset.range M, (2 * d / (1 - ((k : ℝ) * d) ^ 2)) := by
      apply Finset.sum_le_sum; intro k hk
      have hkd_lt : (k : ℝ) * d < 1 := by
        have hle : (k : ℝ) ≤ M := by exact_mod_cast (Finset.mem_range.mp hk).le
        have : (k : ℝ) * d ≤ t := by
          calc (k : ℝ) * d ≤ (M : ℝ) * d := mul_le_mul_of_nonneg_right hle (div_nonneg ht0 hMr.le)
            _ = t := mul_div_cancel₀ t hMr.ne'
        linarith
      have hkd_nn : 0 ≤ (k : ℝ) * d := mul_nonneg (Nat.cast_nonneg k) (div_nonneg ht0 hMr.le)
      have hg := hgeom_inv ((k : ℝ) * d) hkd_nn hkd_lt
      have hden_pos : 0 < 1 - ((k : ℝ) * d) ^ 2 := by nlinarith
      have hrem_nn : 0 ≤ ((k : ℝ) * d) ^ (2 * K) / (1 - ((k : ℝ) * d) ^ 2) :=
        div_nonneg (pow_nonneg hkd_nn _) hden_pos.le
      rw [show 2 * d / (1 - ((k : ℝ) * d) ^ 2) = 2 * d * (1 / (1 - ((k : ℝ) * d) ^ 2)) by ring, hg]
      nlinarith [div_nonneg ht0 hMr.le]
    have h3 : 2 * (∑ j ∈ Finset.range K, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) -
        2 * (K : ℝ) / (M : ℝ) ≤
        ∑ k ∈ Finset.range M, (2 * d * ∑ j ∈ Finset.range K, ((k : ℝ) * d) ^ (2 * j)) := by
      have hswap : ∑ k ∈ Finset.range M, (2 * d * ∑ j ∈ Finset.range K, ((k : ℝ) * d) ^ (2 * j)) =
          2 * ∑ j ∈ Finset.range K, t ^ (2 * j + 1) *
            ((∑ k ∈ Finset.range M, ((k : ℝ) / (M : ℝ)) ^ (2 * j)) / (M : ℝ)) := by
        trans (∑ j ∈ Finset.range K, ∑ k ∈ Finset.range M, 2 * d * ((k : ℝ) * d) ^ (2 * j))
        · simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          have hkd : (k : ℝ) * d = t * ((k : ℝ) / (M : ℝ)) := by simp [d]; ring
          rw [hkd, mul_pow, pow_succ]; simp only [d]; ring
      rw [hswap]
      have hshift : ∀ j : ℕ,
          (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) - 1 / (M : ℝ) ≤
          (∑ k ∈ Finset.range M, ((k : ℝ) / (M : ℝ)) ^ (2 * j)) / (M : ℝ) := by
        intro j
        have hr := (riemann_pow_bounds hMpos (2 * j)).2
        have hdiff : ∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ (2 * j) -
            ∑ k ∈ Finset.range M, ((k : ℝ) / (M : ℝ)) ^ (2 * j) ≤ 1 := by
          rw [← Finset.sum_sub_distrib]
          have ht := Finset.sum_range_sub (fun k : ℕ => ((k : ℝ) / (M : ℝ)) ^ (2 * j)) M
          have hval : ((M : ℝ) / (M : ℝ)) ^ (2 * j) = 1 := by rw [div_self hMr.ne', one_pow]
          have h0 : ((0 : ℕ) : ℝ) / (M : ℝ) = 0 := by simp
          rw [ht, hval, h0]
          have : (0 : ℝ) ^ (2 * j) ≥ 0 := pow_nonneg le_rfl _
          linarith
        have hdiv : (∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ (2 * j)) / (M : ℝ) -
            (∑ k ∈ Finset.range M, ((k : ℝ) / (M : ℝ)) ^ (2 * j)) / (M : ℝ) ≤ 1 / (M : ℝ) := by
          rw [← sub_div]; exact div_le_div_of_nonneg_right hdiff hMr.le
        linarith
      have hsum_le : ∑ j ∈ Finset.range K, t ^ (2 * j + 1) *
            ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) - 1 / (M : ℝ)) ≤
          ∑ j ∈ Finset.range K, t ^ (2 * j + 1) *
            ((∑ k ∈ Finset.range M, ((k : ℝ) / (M : ℝ)) ^ (2 * j)) / (M : ℝ)) := by
        apply Finset.sum_le_sum; intro j _
        exact mul_le_mul_of_nonneg_left (hshift j) (pow_nonneg ht0 _)
      have hpow_le1 : ∑ j ∈ Finset.range K, t ^ (2 * j + 1) * (1 / (M : ℝ)) ≤ (K : ℝ) / (M : ℝ) := by
        calc
          ∑ j ∈ Finset.range K, t ^ (2 * j + 1) * (1 / (M : ℝ))
              ≤ ∑ _j ∈ Finset.range K, (1 : ℝ) * (1 / (M : ℝ)) := by
                apply Finset.sum_le_sum; intro j _
                exact mul_le_mul_of_nonneg_right (pow_le_one₀ ht0 ht1.le) (by positivity)
          _ = (K : ℝ) / (M : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hexp : ∑ j ∈ Finset.range K, t ^ (2 * j + 1) *
            ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) - 1 / (M : ℝ)) =
          (∑ j ∈ Finset.range K, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) -
          (∑ j ∈ Finset.range K, t ^ (2 * j + 1) * (1 / (M : ℝ))) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      have h2K : 2 * ((K : ℝ) / (M : ℝ)) = 2 * (K : ℝ) / (M : ℝ) := by ring
      linarith
    have hdsum : ∑ _k ∈ Finset.range M, d ^ 2 = t ^ 2 / (M : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; simp only [d]; field_simp [hMr.ne']
    rw [Finset.sum_sub_distrib, hdsum] at h1
    have hM_small : (t ^ 2 + 2 * (K : ℝ)) / (M : ℝ) ≤ ε := by
      rw [div_le_iff₀ hMr]
      have hgt : (t ^ 2 + 2 * (K : ℝ)) / ε < M := by linarith
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    have hcomb : (t ^ 2 + 2 * (K : ℝ)) / (M : ℝ) = t ^ 2 / (M : ℝ) + 2 * (K : ℝ) / (M : ℝ) := by ring
    linarith
  · apply le_of_forall_pos_le_add; intro ε hε
    have hden_pos : 0 < 1 - t ^ 2 := by nlinarith
    obtain ⟨M, hM⟩ := exists_nat_gt ((t ^ 2 + 2 * (K : ℝ) + 2 / (1 - t ^ 2)) / ε + 1)
    have hMpos : 0 < M := by
      have : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
      exact_mod_cast this
    have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
    set d := t / (M : ℝ)
    have h1 := (hriemann M hMpos).2
    have h2 : ∑ k ∈ Finset.range M, (2 * d / (1 - (((k + 1 : ℕ) : ℝ) * d) ^ 2)) ≤
        ∑ k ∈ Finset.range M,
          (2 * d * ((∑ j ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) * d) ^ (2 * j)) +
            (((k + 1 : ℕ) : ℝ) * d) ^ (2 * K) / (1 - t ^ 2))) := by
      apply Finset.sum_le_sum; intro k hk
      have hkM : (k + 1 : ℕ) ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hkd_le : ((k + 1 : ℕ) : ℝ) * d ≤ t := by
        have hle : ((k + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hkM
        calc ((k + 1 : ℕ) : ℝ) * d ≤ (M : ℝ) * d := mul_le_mul_of_nonneg_right hle (div_nonneg ht0 hMr.le)
          _ = t := mul_div_cancel₀ t hMr.ne'
      have hkd_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) (div_nonneg ht0 hMr.le)
      have hg := hgeom_inv (((k + 1 : ℕ) : ℝ) * d) hkd_nn (lt_of_le_of_lt hkd_le ht1)
      have hden_le : 1 - t ^ 2 ≤ 1 - (((k + 1 : ℕ) : ℝ) * d) ^ 2 := by nlinarith
      have hrem_le : (((k + 1 : ℕ) : ℝ) * d) ^ (2 * K) / (1 - (((k + 1 : ℕ) : ℝ) * d) ^ 2) ≤
          (((k + 1 : ℕ) : ℝ) * d) ^ (2 * K) / (1 - t ^ 2) :=
        div_le_div_of_nonneg_left (pow_nonneg hkd_nn _) hden_pos hden_le
      rw [show 2 * d / (1 - (((k + 1 : ℕ) : ℝ) * d) ^ 2) =
        2 * d * (1 / (1 - (((k + 1 : ℕ) : ℝ) * d) ^ 2)) by ring, hg]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hrem_le) (by positivity)
    have hshift : ∀ m : ℕ,
        (∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ m) / (M : ℝ) ≤
        (1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 / (M : ℝ) := by
      intro m
      have hr := (riemann_pow_bounds hMpos m).1
      have hdiff : ∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ m -
          ∑ k ∈ Finset.range M, ((k : ℝ) / (M : ℝ)) ^ m ≤ 1 := by
        rw [← Finset.sum_sub_distrib]
        have ht := Finset.sum_range_sub (fun k : ℕ => ((k : ℝ) / (M : ℝ)) ^ m) M
        have hval : ((M : ℝ) / (M : ℝ)) ^ m = 1 := by rw [div_self hMr.ne', one_pow]
        have h0 : ((0 : ℕ) : ℝ) / (M : ℝ) = 0 := by simp
        rw [ht, hval, h0]
        have : (0 : ℝ) ^ m ≥ 0 := pow_nonneg le_rfl _
        linarith
      have hdiv : (∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ m) / (M : ℝ) -
          (∑ k ∈ Finset.range M, ((k : ℝ) / (M : ℝ)) ^ m) / (M : ℝ) ≤ 1 / (M : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right hdiff hMr.le
      linarith
    have h3 : ∑ k ∈ Finset.range M,
          (2 * d * ((∑ j ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) * d) ^ (2 * j)) +
            (((k + 1 : ℕ) : ℝ) * d) ^ (2 * K) / (1 - t ^ 2))) ≤
        2 * (∑ j ∈ Finset.range K, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) +
        2 * t ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - t ^ 2)) +
        (2 * (K : ℝ) + 2 / (1 - t ^ 2)) / (M : ℝ) := by
      have hsplit : ∑ k ∈ Finset.range M,
            (2 * d * ((∑ j ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) * d) ^ (2 * j)) +
              (((k + 1 : ℕ) : ℝ) * d) ^ (2 * K) / (1 - t ^ 2))) =
          (2 * ∑ j ∈ Finset.range K, t ^ (2 * j + 1) *
            ((∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ (2 * j)) / (M : ℝ))) +
          (2 * t ^ (2 * K + 1) / (1 - t ^ 2)) *
            ((∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ (2 * K)) / (M : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · trans (∑ j ∈ Finset.range K, ∑ k ∈ Finset.range M, 2 * d * (((k + 1 : ℕ) : ℝ) * d) ^ (2 * j))
          · simp_rw [Finset.mul_sum]; exact Finset.sum_comm
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _
            have hkd : ((k + 1 : ℕ) : ℝ) * d = t * (((k + 1 : ℕ) : ℝ) / (M : ℝ)) := by simp [d]; ring
            rw [hkd, mul_pow, pow_succ]; simp only [d]; ring
        · rw [Finset.sum_div, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          have hkd : ((k + 1 : ℕ) : ℝ) * d = t * (((k + 1 : ℕ) : ℝ) / (M : ℝ)) := by simp [d]; ring
          rw [hkd, mul_pow, pow_succ]; simp only [d]; ring
      rw [hsplit]
      have hpart1 : 2 * ∑ j ∈ Finset.range K, t ^ (2 * j + 1) *
            ((∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ (2 * j)) / (M : ℝ)) ≤
          2 * (∑ j ∈ Finset.range K, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) +
          2 * (K : ℝ) / (M : ℝ) := by
        have hsum_le : ∑ j ∈ Finset.range K, t ^ (2 * j + 1) *
              ((∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ (2 * j)) / (M : ℝ)) ≤
            ∑ j ∈ Finset.range K, t ^ (2 * j + 1) *
              ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) + 1 / (M : ℝ)) := by
          apply Finset.sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_left (hshift (2 * j)) (pow_nonneg ht0 _)
        have hpow_le1 : ∑ j ∈ Finset.range K, t ^ (2 * j + 1) * (1 / (M : ℝ)) ≤ (K : ℝ) / (M : ℝ) := by
          calc
            ∑ j ∈ Finset.range K, t ^ (2 * j + 1) * (1 / (M : ℝ))
                ≤ ∑ _j ∈ Finset.range K, (1 : ℝ) * (1 / (M : ℝ)) := by
                  apply Finset.sum_le_sum; intro j _
                  exact mul_le_mul_of_nonneg_right (pow_le_one₀ ht0 ht1.le) (by positivity)
            _ = (K : ℝ) / (M : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have hexp : ∑ j ∈ Finset.range K, t ^ (2 * j + 1) *
              ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) + 1 / (M : ℝ)) =
            (∑ j ∈ Finset.range K, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) +
            (∑ j ∈ Finset.range K, t ^ (2 * j + 1) * (1 / (M : ℝ))) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
        have h2K : 2 * ((K : ℝ) / (M : ℝ)) = 2 * (K : ℝ) / (M : ℝ) := by ring
        linarith
      have hpart2 : (2 * t ^ (2 * K + 1) / (1 - t ^ 2)) *
            ((∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ (2 * K)) / (M : ℝ)) ≤
          2 * t ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - t ^ 2)) +
          2 / (1 - t ^ 2) / (M : ℝ) := by
        have hsh := hshift (2 * K)
        have hcoeff_nn : 0 ≤ 2 * t ^ (2 * K + 1) / (1 - t ^ 2) :=
          div_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht0 _)) hden_pos.le
        have hmul := mul_le_mul_of_nonneg_left hsh hcoeff_nn
        have hpow1 : t ^ (2 * K + 1) ≤ 1 := pow_le_one₀ ht0 ht1.le
        have herr : (2 * t ^ (2 * K + 1) / (1 - t ^ 2)) * (1 / (M : ℝ)) ≤
            2 / (1 - t ^ 2) / (M : ℝ) := by
          have : 2 * t ^ (2 * K + 1) / (1 - t ^ 2) ≤ 2 / (1 - t ^ 2) :=
            div_le_div_of_nonneg_right (by linarith) hden_pos.le
          have := mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hMr.le)
          simpa [div_eq_mul_inv] using this
        have hmain : (2 * t ^ (2 * K + 1) / (1 - t ^ 2)) * (1 / ((2 * K + 1 : ℕ) : ℝ)) =
            2 * t ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - t ^ 2)) := by
          rw [mul_one_div, div_div, mul_comm (1 - t ^ 2)]
        linarith
      have hcomb : (2 * (K : ℝ) + 2 / (1 - t ^ 2)) / (M : ℝ) =
          2 * (K : ℝ) / (M : ℝ) + 2 / (1 - t ^ 2) / (M : ℝ) := by ring
      linarith
    have hdsum : ∑ _k ∈ Finset.range M, d ^ 2 = t ^ 2 / (M : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; simp only [d]; field_simp [hMr.ne']
    rw [Finset.sum_add_distrib, hdsum] at h1
    have hM_small : (t ^ 2 + 2 * (K : ℝ) + 2 / (1 - t ^ 2)) / (M : ℝ) ≤ ε := by
      rw [div_le_iff₀ hMr]
      have hgt : (t ^ 2 + 2 * (K : ℝ) + 2 / (1 - t ^ 2)) / ε < M := by linarith
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    have hcomb : (t ^ 2 + 2 * (K : ℝ) + 2 / (1 - t ^ 2)) / (M : ℝ) =
        t ^ 2 / (M : ℝ) + (2 * (K : ℝ) + 2 / (1 - t ^ 2)) / (M : ℝ) := by ring
    linarith

/-! ### Section 2: Computable Range-Reduced Rational Log Interval Arithmetic -/

/-- Computable recursive rational partial sum `∑_{j < K} t^(2j+1) / (2j+1)`. -/
def atanhSum : ℕ → ℚ → ℚ
  | 0, _ => 0
  | K + 1, t => atanhSum K t + t ^ (2 * K + 1) / ((2 * K + 1 : ℕ) : ℚ)

lemma atanhSum_eq_finset_sum (K : ℕ) (t : ℚ) :
    atanhSum K t = (Finset.range K).sum (fun j => t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℚ)) := by
  induction K with
  | zero => simp [atanhSum]
  | succ K ih => simp [atanhSum, Finset.sum_range_succ, ih]

/-- Computable rational partial sum `2 * ∑_{j < K} t^(2j+1) / (2j+1)`. -/
def atanhPoly (K : ℕ) (t : ℚ) : ℚ :=
  2 * atanhSum K t

/-- Computable rational tail upper bound `2 * t^(2K+1) / ((2K+1) * (1 - t^2))` for `t ∈ [0, 1)`. -/
def atanhErr (K : ℕ) (t : ℚ) : ℚ :=
  2 * t ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℚ) * (1 - t ^ 2))

/-- Certified 12-digit rational lower and upper bounds on `Real.log 2`. -/
def log2Lo : ℚ := 693147180559 / 1000000000000
def log2Hi : ℚ := 693147180560 / 1000000000000

theorem log2_bounds : (log2Lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (log2Hi : ℝ) := by
  -- Use `2 = (4 / 3) * (3 / 2)` so `t₁ = 1/7` and `t₂ = 1/5`, giving 13+ digits at `K = 8`!
  have h1 := atanh_series_bounds 8 (t := 1 / 7) (by norm_num) (by norm_num)
  have h2 := atanh_series_bounds 8 (t := 1 / 5) (by norm_num) (by norm_num)
  have hr1 : (1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ)) = 4 / 3 := by norm_num
  have hr2 : (1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ)) = 3 / 2 := by norm_num
  rw [hr1] at h1
  rw [hr2] at h2
  have hlog2 : Real.log 2 = Real.log (4 / 3) + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1 h2
  norm_num at h1 h2
  unfold log2Lo log2Hi
  push_cast
  constructor <;> linarith

/-- Certified rational interval `(lo, hi)` for `Real.log m` when `1 ≤ m` (no `Real.log` in computation!). -/
def logGeOneInterval (K : ℕ) (m : ℚ) : ℚ × ℚ :=
  let t := (m - 1) / (m + 1)
  let s := atanhPoly K t
  (s, s + atanhErr K t)

theorem logGeOneInterval_sound (K : ℕ) (m : ℚ) (hm : 1 ≤ m) :
    ((logGeOneInterval K m).1 : ℝ) ≤ Real.log (m : ℝ) ∧
    Real.log (m : ℝ) ≤ ((logGeOneInterval K m).2 : ℝ) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set tQ : ℚ := (m - 1) / (m + 1)
  have htR : (tQ : ℝ) = ((m : ℝ) - 1) / ((m : ℝ) + 1) := by simp [tQ]
  have ht0 : 0 ≤ (tQ : ℝ) := by rw [htR]; exact div_nonneg (by linarith) (by linarith)
  have ht1 : (tQ : ℝ) < 1 := by
    rw [htR, div_lt_one (by linarith : (0 : ℝ) < (m : ℝ) + 1)]; linarith
  have hrat : (1 + (tQ : ℝ)) / (1 - (tQ : ℝ)) = (m : ℝ) := by
    rw [htR]; field_simp [show (m : ℝ) + 1 ≠ 0 by linarith]; ring
  have h := atanh_series_bounds K ht0 ht1
  rw [hrat] at h
  have hpoly : ((atanhPoly K tQ : ℚ) : ℝ) =
      2 * (∑ j ∈ Finset.range K, (tQ : ℝ) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) := by
    unfold atanhPoly; rw [atanhSum_eq_finset_sum]; push_cast; rfl
  have herr : ((atanhErr K tQ : ℚ) : ℝ) =
      2 * (tQ : ℝ) ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - (tQ : ℝ) ^ 2)) := by
    unfold atanhErr; push_cast; rfl
  unfold logGeOneInterval
  dsimp only
  push_cast
  rw [hpoly, herr]
  exact h

/-- Computable power-of-2 reduction of `r : ℚ` (`0 < r`) into `[1, 2)` using explicit fuel:
returns `(k, m)` such that `r = m * 2^k` (with `k : ℤ` and `1 ≤ m < 2` whenever fuel suffices). -/
def scaleDown (fuel : ℕ) (k : ℤ) (m : ℚ) : ℤ × ℚ :=
  match fuel with
  | 0 => (k, m)
  | fuel' + 1 => if m < 2 then (k, m) else scaleDown fuel' (k + 1) (m / 2)

def scaleUp (fuel : ℕ) (k : ℤ) (m : ℚ) : ℤ × ℚ :=
  match fuel with
  | 0 => (k, m)
  | fuel' + 1 => if 1 ≤ m then (k, m) else scaleUp fuel' (k - 1) (m * 2)

def scaleToUnit (fuel : ℕ) (r : ℚ) : ℤ × ℚ :=
  if 1 ≤ r then scaleDown fuel 0 r else scaleUp fuel 0 r

private lemma scaleDown_spec (fuel : ℕ) (k : ℤ) (m : ℚ) (hm : 1 ≤ m) :
    let res := scaleDown fuel k m
    1 ≤ res.2 ∧ (m : ℝ) * (2 : ℝ) ^ k = (res.2 : ℝ) * (2 : ℝ) ^ res.1 := by
  induction fuel generalizing k m with
  | zero => exact ⟨hm, rfl⟩
  | succ f ih =>
    unfold scaleDown
    split_ifs with hlt
    · exact ⟨hm, rfl⟩
    · have hm2 : 2 ≤ m := not_lt.mp hlt
      have hm' : 1 ≤ m / 2 := by linarith
      obtain ⟨h1, h2⟩ := ih (k + 1) (m / 2) hm'
      refine ⟨h1, ?_⟩
      rw [← h2]
      push_cast
      rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring

private lemma scaleUp_spec (fuel : ℕ) (k : ℤ) (m : ℚ) :
    let res := scaleUp fuel k m
    (m : ℝ) * (2 : ℝ) ^ k = (res.2 : ℝ) * (2 : ℝ) ^ res.1 := by
  induction fuel generalizing k m with
  | zero => rfl
  | succ f ih =>
    unfold scaleUp
    split_ifs with hge
    · rfl
    · have h := ih (k - 1) (m * 2)
      dsimp only at h ⊢
      rw [← h]
      push_cast
      rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring

/-- Computable certified rational interval `(lo, hi)` for `Real.log r` for ANY `r : ℚ`.
Uses `fuel = 128` (covers `r ∈ [2^-128, 2^128]`), with safe fallback if `r` is outside fuel range. -/
def logInterval (K : ℕ) (r : ℚ) : ℚ × ℚ :=
  let (k, m) := scaleToUnit 128 r
  if 1 ≤ m then
    let (mlo, mhi) := logGeOneInterval K m
    if 0 ≤ k then
      (mlo + (k : ℚ) * log2Lo, mhi + (k : ℚ) * log2Hi)
    else
      (mlo + (k : ℚ) * log2Hi, mhi + (k : ℚ) * log2Lo)
  else
    -- Fallback if `r < 2^-128`: invert `r` (valid for `0 < r < 1`)
    let (lo, hi) := logGeOneInterval K r⁻¹
    (-hi, -lo)

/-- **Master Soundness Theorem for `logInterval`**:
For EVERY positive rational `r : ℚ` (`0 < r`) and EVERY order `K : ℕ`,
`(logInterval K r).1 ≤ Real.log r ≤ (logInterval K r).2`. -/
theorem logInterval_sound (K : ℕ) (r : ℚ) (hr : 0 < r) :
    ((logInterval K r).1 : ℝ) ≤ Real.log (r : ℝ) ∧
    Real.log (r : ℝ) ≤ ((logInterval K r).2 : ℝ) := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  unfold logInterval
  set sc := scaleToUnit 128 r with hsc_def
  have hsc_eq : (r : ℝ) = (sc.2 : ℝ) * (2 : ℝ) ^ sc.1 := by
    have h0 : (r : ℝ) = (r : ℝ) * (2 : ℝ) ^ (0 : ℤ) := by simp
    rw [h0]
    rw [hsc_def]
    unfold scaleToUnit
    split_ifs with h1
    · exact (scaleDown_spec 128 0 r h1).2
    · exact scaleUp_spec 128 0 r
  dsimp only
  split_ifs with hm1 hk0
  · have hm_pos : (0 : ℝ) < (sc.2 : ℝ) := by
      have : (1 : ℝ) ≤ (sc.2 : ℝ) := by exact_mod_cast hm1
      linarith
    have hlog_split : Real.log (r : ℝ) = Real.log (sc.2 : ℝ) + (sc.1 : ℝ) * Real.log 2 := by
      rw [hsc_eq, Real.log_mul hm_pos.ne' (zpow_ne_zero sc.1 (by norm_num)), Real.log_zpow]
    have hml := logGeOneInterval_sound K sc.2 hm1
    have hl2 := log2_bounds
    have hkR : (0 : ℝ) ≤ (sc.1 : ℝ) := by exact_mod_cast hk0
    dsimp only
    push_cast
    rw [hlog_split]
    constructor <;> nlinarith
  · have hm_pos : (0 : ℝ) < (sc.2 : ℝ) := by
      have : (1 : ℝ) ≤ (sc.2 : ℝ) := by exact_mod_cast hm1
      linarith
    have hlog_split : Real.log (r : ℝ) = Real.log (sc.2 : ℝ) + (sc.1 : ℝ) * Real.log 2 := by
      rw [hsc_eq, Real.log_mul hm_pos.ne' (zpow_ne_zero sc.1 (by norm_num)), Real.log_zpow]
    have hml := logGeOneInterval_sound K sc.2 hm1
    have hl2 := log2_bounds
    have hkR : (sc.1 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk0)
    dsimp only
    push_cast
    rw [hlog_split]
    constructor <;> nlinarith
  · -- Fallback branch: `sc.2 < 1`, which implies `r < 1` (since `1 ≤ r` gives `1 ≤ sc.2` by `scaleDown_spec`)
    have hr_lt1 : r < 1 := by
      by_contra hge
      have h1 : 1 ≤ r := not_lt.mp hge
      have : 1 ≤ sc.2 := by
        simp only [sc, scaleToUnit, ite_eq_left h1]
        exact (scaleDown_spec 128 0 r h1).1
      exact hm1 this
    have hinv1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr_lt1.le
    have h := logGeOneInterval_sound K r⁻¹ hinv1
    have hlog_inv : Real.log ((r⁻¹ : ℚ) : ℝ) = -Real.log (r : ℝ) := by
      push_cast; exact Real.log_inv (r : ℝ)
    rw [hlog_inv] at h
    dsimp only
    push_cast
    constructor <;> linarith

/-! ### Section 3: Pure-Integer Repeated-Squaring Upper Bound for `Real.exp` (Yang–Zhang Lemma 3 Engine) -/

/-- Elementary 1-line upper bound `exp y ≤ (1 - y)⁻¹` for `0 ≤ y < 1`. -/
lemma exp_le_inv_one_sub {y : ℝ} (hy1 : y < 1) :
    Real.exp y ≤ (1 - y)⁻¹ := by
  have h := Real.add_one_le_exp (-y)
  have h1 : 0 < 1 - y := by linarith
  have h2 : 1 - y ≤ (Real.exp y)⁻¹ := by rw [← Real.exp_neg]; linarith
  have h3 := inv_anti₀ h1 h2
  simpa using h3

/-- Ceiling-rounded integer repeated squaring matching `check_wr.py` lines 106–110:
computes `E : ℕ` such that `Real.exp ((c * 2^steps) / n) ≤ E / S` using ONLY integer arithmetic! -/
def expSqLoop (S : ℕ) : ℕ → ℕ → ℕ
  | 0, E => E
  | steps + 1, E => expSqLoop S steps ((E * E + S - 1) / S)

def expUpperInt (S c n steps : ℕ) : ℕ :=
  let E0 := (S * n + n - c - 1) / (n - c)
  expSqLoop S steps E0

private lemma ceil_div_ge (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbr]
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
    have hmul : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
    omega
  exact_mod_cast hnat

private lemma expSqLoop_sound (S steps E : ℕ) (hS : 0 < S) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ (E : ℝ) / (S : ℝ)) :
    x ^ (2 ^ steps) ≤ (expSqLoop S steps E : ℝ) / (S : ℝ) := by
  induction steps generalizing E x with
  | zero => simpa [expSqLoop] using hx
  | succ k ih =>
    unfold expSqLoop
    have hSr : (0 : ℝ) < S := by exact_mod_cast hS
    have hx2 : x ^ 2 ≤ (((E * E + S - 1) / S : ℕ) : ℝ) / (S : ℝ) := by
      have h1 : x ^ 2 ≤ ((E : ℝ) / (S : ℝ)) ^ 2 := pow_le_pow_left₀ hx0 hx 2
      have h2 : ((E : ℝ) / (S : ℝ)) ^ 2 = ((E * E : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) := by
        push_cast; field_simp [hSr.ne']
      have h3 : ((E * E : ℕ) : ℝ) / (S : ℝ) ≤ (((E * E + S - 1) / S : ℕ) : ℝ) :=
        ceil_div_ge (E * E) S hS
      have h4 := div_le_div_of_nonneg_right h3 hSr.le
      linarith
    have hpow : x ^ (2 ^ (k + 1)) = (x ^ 2) ^ (2 ^ k) := by
      rw [← pow_mul, pow_succ']
    rw [hpow]
    exact ih ((E * E + S - 1) / S) (sq_nonneg x) hx2

/-- **Soundness of Pure-Integer `expUpperInt`**:
For any `0 < S`, `c < n`, and `steps : ℕ`:
`Real.exp ((c : ℝ) * (2 ^ steps : ℝ) / (n : ℝ)) ≤ (expUpperInt S c n steps : ℝ) / (S : ℝ)`. -/
theorem expUpperInt_sound (S c n steps : ℕ) (hS : 0 < S) (hcn : c < n) :
    Real.exp ((c : ℝ) * (2 ^ steps : ℝ) / (n : ℝ)) ≤ (expUpperInt S c n steps : ℝ) / (S : ℝ) := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnc : 0 < n - c := by omega
  have hncr : (0 : ℝ) < (n - c : ℕ) := by exact_mod_cast hnc
  have hy_lt1 : (c : ℝ) / (n : ℝ) < 1 := (div_lt_one hnr).mpr (by exact_mod_cast hcn)
  have hexp0 : Real.exp ((c : ℝ) / (n : ℝ)) ≤ ((n : ℝ) / ((n - c : ℕ) : ℝ)) := by
    have h := exp_le_inv_one_sub hy_lt1
    have hrew : (1 - (c : ℝ) / (n : ℝ))⁻¹ = (n : ℝ) / ((n - c : ℕ) : ℝ) := by
      rw [Nat.cast_sub hcn.le]
      field_simp [hnr.ne', show (n : ℝ) - (c : ℝ) ≠ 0 by linarith [show (c : ℝ) < n by exact_mod_cast hcn]]
    linarith
  have hE0 : (n : ℝ) / ((n - c : ℕ) : ℝ) ≤ (((S * n + n - c - 1) / (n - c) : ℕ) : ℝ) / (S : ℝ) := by
    have hceil := ceil_div_ge (S * n) (n - c) hnc
    have heq : (S * n + (n - c) - 1) = S * n + n - c - 1 := by omega
    rw [heq] at hceil
    have hdiv := div_le_div_of_nonneg_right hceil hSr.le
    have hL : ((S * n : ℕ) : ℝ) / ((n - c : ℕ) : ℝ) / (S : ℝ) = (n : ℝ) / ((n - c : ℕ) : ℝ) := by
      push_cast; field_simp [hSr.ne', hncr.ne']
    linarith
  have hbase : Real.exp ((c : ℝ) / (n : ℝ)) ≤ (((S * n + n - c - 1) / (n - c) : ℕ) : ℝ) / (S : ℝ) :=
    le_trans hexp0 hE0
  have hpow := expSqLoop_sound S steps ((S * n + n - c - 1) / (n - c)) hS
    (Real.exp_pos _).le hbase
  have hexp_pow : Real.exp ((c : ℝ) / (n : ℝ)) ^ (2 ^ steps) =
      Real.exp ((c : ℝ) * (2 ^ steps : ℝ) / (n : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hexp_pow] at hpow
  exact hpow

/-- **Pure-Integer Yang–Zhang Lemma 3 Supporting-Plane Certificate Checker** (mirrors `check_wr.py`
lines 99–114 with ZERO `Real.log` and ZERO `Real.exp`!).
Checks that integer trial parameters `(x₁, x₂, x₃, x₄, J)` and scaled integer reference law
`(p₁, p₂, p₃, p₄, p₅)` (with `∑ p_i = M^4`) certify `C_i ≥ exp(c * 2^steps / n) * ρ_i^3` for all 5 classes! -/
def checkYZPairCert (M S c n steps J : ℕ) (x : Fin 4 → ℕ) (p : Fin 5 → ℕ) : Bool :=
  let R := J ^ 4
  let D := (J + x 0) * (J + x 1) * (J + x 2) * (J + x 3) - R
  let Q : Fin 4 → ℕ := fun i => x i * J ^ 3
  let sumQ := Q 0 + Q 1 + Q 2 + Q 3
  let H := (D - Q 0) * (D - Q 1) * (D - Q 2) * (D - Q 3)
  let E := expUpperInt S c n steps
  let U := (D + R) * M ^ 12 * S
  decide (0 < M ∧ 0 < S ∧ 0 < J ∧ c < n ∧ sumQ < D ∧
    p 0 + p 1 + p 2 + p 3 + p 4 = M ^ 4 ∧
    (∀ i : Fin 5, 0 < p i) ∧
    (∀ i : Fin 4, 0 < x i) ∧
    (∀ i : Fin 4, E * (p i.castSucc) ^ 3 * H * (R + Q i) ≤ U * (Q i) ^ 3 * (D - Q i)) ∧
    E * (p 4) ^ 3 * H ≤ U * (D - sumQ) ^ 3)

/-- **Soundness of `checkYZPairCert`**:
When `checkYZPairCert` returns `true`, the exact Yang–Zhang Lemma 3 real-valued inequalities
`Real.exp (c * 2^steps / n) * (p_i / M^4)^3 ≤ C_i` hold for all 5 classes (`i = 0,1,2,3,4`),
with `r_i = x_i / J`, `T = (∏ (1 + r_i) - 1)⁻¹`, `ξ_i = T * r_i`, `ξ_5 = 1 - ∑ ξ_i`,
`C = (1 + T) / ∏ (1 - ξ_i)`, `C_i = C * ξ_i^3 * (1 - ξ_i) / (T + ξ_i)`, `C_5 = C * ξ_5^3`,
and `ρ_i = p_i / M^4` is a strictly positive probability distribution on `Fin 5` (`∀ i, 0 < ρ_i`, `∑ ρ_i = 1`)! -/
theorem checkYZPairCert_sound (M S c n steps J : ℕ) (x : Fin 4 → ℕ) (p : Fin 5 → ℕ)
    (hok : checkYZPairCert M S c n steps J x p = true) :
    let r : Fin 4 → ℝ := fun i => (x i : ℝ) / (J : ℝ)
    let T : ℝ := ((1 + r 0) * (1 + r 1) * (1 + r 2) * (1 + r 3) - 1)⁻¹
    let ξ : Fin 4 → ℝ := fun i => T * r i
    let ξ5 : ℝ := 1 - (ξ 0 + ξ 1 + ξ 2 + ξ 3)
    let C : ℝ := (1 + T) / ((1 - ξ 0) * (1 - ξ 1) * (1 - ξ 2) * (1 - ξ 3))
    let d : ℝ := (c : ℝ) * (2 ^ steps : ℝ) / (n : ℝ)
    (0 < T ∧ 0 < ξ5 ∧ ∀ i : Fin 4, 0 < ξ i ∧ ξ i < 1) ∧
    (∀ i : Fin 5, 0 < (p i : ℝ) / (M : ℝ) ^ 4) ∧
    (∑ i : Fin 5, (p i : ℝ) / (M : ℝ) ^ 4) = 1 ∧
    (∀ i : Fin 4, Real.exp d * ((p i.castSucc : ℝ) / (M : ℝ) ^ 4) ^ 3 ≤
      C * (ξ i) ^ 3 * ((1 - ξ i) / (T + ξ i))) ∧
    Real.exp d * ((p 4 : ℝ) / (M : ℝ) ^ 4) ^ 3 ≤ C * ξ5 ^ 3 := by
  unfold checkYZPairCert at hok
  simp only [decide_eq_true_eq] at hok
  rcases hok with ⟨hM, hS, hJ, hcn, hsumQ_lt, hp_sum, hp_pos, hx_pos, hcls4, hcls5⟩
  intro r T ξ ξ5 C d
  set R : ℕ := J ^ 4
  set D : ℕ := (J + x 0) * (J + x 1) * (J + x 2) * (J + x 3) - R
  set Q : Fin 4 → ℕ := fun i => x i * J ^ 3
  set sumQ : ℕ := Q 0 + Q 1 + Q 2 + Q 3
  set H : ℕ := (D - Q 0) * (D - Q 1) * (D - Q 2) * (D - Q 3)
  set E : ℕ := expUpperInt S c n steps
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hR_pos : (0 : ℝ) < R := by simp only [R]; positivity
  have hD_pos_nat : 0 < D := by omega
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD_pos_nat
  have hprod_ge : R ≤ (J + x 0) * (J + x 1) * (J + x 2) * (J + x 3) := by
    have h0 : J ≤ J + x 0 := Nat.le_add_right _ _
    have h1 : J ≤ J + x 1 := Nat.le_add_right _ _
    have h2 : J ≤ J + x 2 := Nat.le_add_right _ _
    have h3 : J ≤ J + x 3 := Nat.le_add_right _ _
    calc R = J * J * J * J := by simp only [R]; ring
      _ ≤ (J + x 0) * (J + x 1) * (J + x 2) * (J + x 3) := by gcongr
  have hDR : ((D : ℝ) / (R : ℝ)) = (1 + r 0) * (1 + r 1) * (1 + r 2) * (1 + r 3) - 1 := by
    simp only [D, r]
    rw [Nat.cast_sub hprod_ge]
    simp only [R]
    push_cast
    field_simp [hJr.ne']
  have hT_eq : T = (R : ℝ) / (D : ℝ) := by
    simp only [T, ← hDR, inv_div]
  have hT_pos : 0 < T := by rw [hT_eq]; exact div_pos hR_pos hD_pos
  have hξ_eq : ∀ i : Fin 4, ξ i = (Q i : ℝ) / (D : ℝ) := by
    intro i
    simp only [ξ, hT_eq, r, Q, R]
    push_cast
    field_simp [hJr.ne', hD_pos.ne']
  have hQi_lt_D : ∀ i : Fin 4, Q i < D := by
    intro i
    dsimp only [sumQ] at hsumQ_lt
    fin_cases i
    · change Q 0 < D; omega
    · change Q 1 < D; omega
    · change Q 2 < D; omega
    · change Q 3 < D; omega
  have hξ_bounds : ∀ i : Fin 4, 0 < ξ i ∧ ξ i < 1 := by
    intro i
    rw [hξ_eq i]
    have hQi_pos : (0 : ℝ) < Q i := by
      simp only [Q]; have := hx_pos i; positivity
    exact ⟨div_pos hQi_pos hD_pos, (div_lt_one hD_pos).mpr (by exact_mod_cast hQi_lt_D i)⟩
  have hξ5_eq : ξ5 = ((D - sumQ : ℕ) : ℝ) / (D : ℝ) := by
    simp only [ξ5, hξ_eq 0, hξ_eq 1, hξ_eq 2, hξ_eq 3]
    rw [Nat.cast_sub hsumQ_lt.le]
    simp only [sumQ]; push_cast
    field_simp [hD_pos.ne']
  have hξ5_pos : 0 < ξ5 := by
    rw [hξ5_eq]; exact div_pos (by exact_mod_cast (show 0 < D - sumQ by omega)) hD_pos
  have h1mξ : ∀ i : Fin 4, 1 - ξ i = ((D - Q i : ℕ) : ℝ) / (D : ℝ) := by
    intro i
    rw [hξ_eq i, Nat.cast_sub (hQi_lt_D i).le]
    field_simp [hD_pos.ne']
  have hH_pos : (0 : ℝ) < H := by
    simp only [H]
    have h0 : 0 < D - Q 0 := by have := hQi_lt_D 0; omega
    have h1 : 0 < D - Q 1 := by have := hQi_lt_D 1; omega
    have h2 : 0 < D - Q 2 := by have := hQi_lt_D 2; omega
    have h3 : 0 < D - Q 3 := by have := hQi_lt_D 3; omega
    positivity
  have hC_eq : C = ((D + R : ℕ) : ℝ) * (D : ℝ) ^ 3 / (H : ℝ) := by
    simp only [C, hT_eq, h1mξ 0, h1mξ 1, h1mξ 2, h1mξ 3, H]
    push_cast
    field_simp [hD_pos.ne',
      show ((D - Q 0 : ℕ) : ℝ) ≠ 0 by exact_mod_cast (show D - Q 0 ≠ 0 by have := hQi_lt_D 0; omega),
      show ((D - Q 1 : ℕ) : ℝ) ≠ 0 by exact_mod_cast (show D - Q 1 ≠ 0 by have := hQi_lt_D 1; omega),
      show ((D - Q 2 : ℕ) : ℝ) ≠ 0 by exact_mod_cast (show D - Q 2 ≠ 0 by have := hQi_lt_D 2; omega),
      show ((D - Q 3 : ℕ) : ℝ) ≠ 0 by exact_mod_cast (show D - Q 3 ≠ 0 by have := hQi_lt_D 3; omega)]
  have hexp_le : Real.exp d ≤ (E : ℝ) / (S : ℝ) := expUpperInt_sound S c n steps hS hcn
  have hρ_pos : ∀ i : Fin 5, 0 < (p i : ℝ) / (M : ℝ) ^ 4 := fun i =>
    div_pos (by exact_mod_cast hp_pos i) (by positivity)
  have hρ_sum : (∑ i : Fin 5, (p i : ℝ) / (M : ℝ) ^ 4) = 1 := by
    rw [Fin.sum_univ_five, ← add_div, ← add_div, ← add_div, ← add_div]
    have hsum_r : ((p 0 : ℝ) + (p 1 : ℝ) + (p 2 : ℝ) + (p 3 : ℝ) + (p 4 : ℝ)) = (M : ℝ) ^ 4 := by
      exact_mod_cast hp_sum
    rw [hsum_r]
    exact div_self (by positivity)
  refine ⟨⟨hT_pos, hξ5_pos, hξ_bounds⟩, hρ_pos, hρ_sum, ?_, ?_⟩
  · intro i
    have h1 : Real.exp d * ((p i.castSucc : ℝ) / (M : ℝ) ^ 4) ^ 3 ≤
        ((E : ℝ) / (S : ℝ)) * ((p i.castSucc : ℝ) / (M : ℝ) ^ 4) ^ 3 :=
      mul_le_mul_of_nonneg_right hexp_le (by positivity)
    have hnat : ((E : ℝ) * (p i.castSucc : ℝ) ^ 3 * (H : ℝ) * ((R : ℝ) + (Q i : ℝ))) ≤
        (((D : ℝ) + (R : ℝ)) * (M : ℝ) ^ 12 * (S : ℝ)) * (Q i : ℝ) ^ 3 * ((D - Q i : ℕ) : ℝ) := by
      have hi := hcls4 i
      exact_mod_cast hi
    have hRHS_eq : C * (ξ i) ^ 3 * ((1 - ξ i) / (T + ξ i)) =
        (((D : ℝ) + (R : ℝ)) * (Q i : ℝ) ^ 3 * ((D - Q i : ℕ) : ℝ)) /
          ((H : ℝ) * ((R : ℝ) + (Q i : ℝ))) := by
      rw [hC_eq, h1mξ i, hξ_eq i, hT_eq]
      push_cast
      have hRQ_pos : (0 : ℝ) < (R : ℝ) + (Q i : ℝ) := by positivity
      field_simp [hD_pos.ne', hH_pos.ne', hRQ_pos.ne']
    rw [hRHS_eq]
    have h2 : ((E : ℝ) / (S : ℝ)) * ((p i.castSucc : ℝ) / (M : ℝ) ^ 4) ^ 3 ≤
        (((D : ℝ) + (R : ℝ)) * (Q i : ℝ) ^ 3 * ((D - Q i : ℕ) : ℝ)) /
          ((H : ℝ) * ((R : ℝ) + (Q i : ℝ))) := by
      have hRQ_pos : (0 : ℝ) < (R : ℝ) + (Q i : ℝ) := by positivity
      have hL : ((E : ℝ) / (S : ℝ)) * ((p i.castSucc : ℝ) / (M : ℝ) ^ 4) ^ 3 =
          ((E : ℝ) * (p i.castSucc : ℝ) ^ 3) / ((S : ℝ) * (M : ℝ) ^ 12) := by
        field_simp [hSr.ne', hMr.ne']
      rw [hL, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  · have h1 : Real.exp d * ((p 4 : ℝ) / (M : ℝ) ^ 4) ^ 3 ≤
        ((E : ℝ) / (S : ℝ)) * ((p 4 : ℝ) / (M : ℝ) ^ 4) ^ 3 :=
      mul_le_mul_of_nonneg_right hexp_le (by positivity)
    have hnat : (E : ℝ) * (p 4 : ℝ) ^ 3 * (H : ℝ) ≤
        (((D : ℝ) + (R : ℝ)) * (M : ℝ) ^ 12 * (S : ℝ)) * ((D - sumQ : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast hcls5
    have hRHS_eq : C * ξ5 ^ 3 = (((D : ℝ) + (R : ℝ)) * ((D - sumQ : ℕ) : ℝ) ^ 3) / (H : ℝ) := by
      rw [hC_eq, hξ5_eq]
      push_cast
      field_simp [hD_pos.ne', hH_pos.ne']
    rw [hRHS_eq]
    have h2 : ((E : ℝ) / (S : ℝ)) * ((p 4 : ℝ) / (M : ℝ) ^ 4) ^ 3 ≤
        (((D : ℝ) + (R : ℝ)) * ((D - sumQ : ℕ) : ℝ) ^ 3) / (H : ℝ) := by
      have hL : ((E : ℝ) / (S : ℝ)) * ((p 4 : ℝ) / (M : ℝ) ^ 4) ^ 3 =
          ((E : ℝ) * (p 4 : ℝ) ^ 3) / ((S : ℝ) * (M : ℝ) ^ 12) := by
        field_simp [hSr.ne', hMr.ne']
      rw [hL, div_le_div_iff₀ (by positivity) hH_pos]
      linarith
    linarith

/-! ### Section 4: Analytic Boundary Lemmas (`p → 0`, `p → 1`) & Certified Entropy Intervals -/

/-- **Zero-Derivative Boundary Monotonicity (`p → 0`)**:
For `0 ≤ p ≤ δ ≤ 1/3`, `entTerm p ≤ entTerm δ` (since `log (1/3) = -log 3 < -1`). -/
theorem entTerm_le_of_le_third {p δ : ℝ} (hp0 : 0 ≤ p) (hpδ : p ≤ δ) (hδ : δ ≤ 1 / 3) :
    entTerm p ≤ entTerm δ := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · rw [entTerm_zero]; exact entTerm_nonneg (by linarith) (by linarith)
  have hδ_pos : 0 < δ := lt_of_lt_of_le hp_pos hpδ
  rw [entTerm_eq_of_pos hp_pos, entTerm_eq_of_pos hδ_pos]
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    have h := (atanh_series_bounds 2 (t := 1 / 2) (by norm_num) (by norm_num)).1
    have hr : (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = 3 := by norm_num
    rw [hr] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num at h
    linarith
  have hlogδ : Real.log δ ≤ -1 := by
    have h := Real.log_le_log hδ_pos hδ
    rw [one_div, Real.log_inv] at h
    linarith
  -- Elementary 3-line proof: `δ log δ - p log p = (δ - p) log δ + p log (δ / p) ≤ (δ - p)(log δ + 1) ≤ 0`!
  have hdiv := Real.log_le_sub_one_of_pos (div_pos hδ_pos hp_pos)
  have hmul := mul_le_mul_of_nonneg_left hdiv hp_pos.le
  have hrew : p * Real.log (δ / p) = p * Real.log δ - p * Real.log p := by
    rw [Real.log_div hδ_pos.ne' hp_pos.ne']; ring
  have hsimp : p * (δ / p - 1) = δ - p := by field_simp [hp_pos.ne']
  have hstep : δ * Real.log δ - p * Real.log p ≤ (δ - p) * (Real.log δ + 1) := by linarith
  have hneg : (δ - p) * (Real.log δ + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- Near-0 upper bound on `binEnt p` for `0 ≤ p ≤ δ ≤ 1/3`:
`binEnt p ≤ -δ * log δ + δ` (using `-(1 - p) log (1 - p) ≤ p ≤ δ`). -/
theorem binEnt_le_near_zero {p δ : ℝ} (hp0 : 0 ≤ p) (hpδ : p ≤ δ) (hδ : δ ≤ 1 / 3) :
    binEnt p ≤ entTerm δ + δ := by
  unfold binEnt
  have h1 := entTerm_le_of_le_third hp0 hpδ hδ
  have h2 : entTerm (1 - p) ≤ p := by
    have hpos : 0 < 1 - p := by linarith
    rw [entTerm_eq_of_pos hpos]
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have hm := mul_le_mul_of_nonneg_left h hpos.le
    have hs : (1 - p) * (1 - (1 - p)⁻¹) = -p := by field_simp [hpos.ne']; ring
    linarith
  linarith

/-- Near-1 upper bound on `binEnt p` for `2/3 ≤ 1 - δ ≤ p ≤ 1` (by symmetry `binEnt (1 - p) = binEnt p`). -/
theorem binEnt_le_near_one {p δ : ℝ} (hp1 : p ≤ 1) (hpδ : 1 - δ ≤ p) (hδ : δ ≤ 1 / 3) :
    binEnt p ≤ entTerm δ + δ := by
  rw [← binEnt_symm]
  exact binEnt_le_near_zero (by linarith) (by linarith) hδ

/-- Computable certified rational interval `(lo, hi)` for `entTerm p` on `[a, b] ⊆ [0, 1]`. -/
def entTermInterval (K : ℕ) (a b : ℚ) : ℚ × ℚ :=
  if a = 0 then
    if b = 0 then (0, 0)
    else if b ≤ 1 / 3 then
      (0, -b * (logInterval K b).1)
    else
      -- Safe coarse bound on `[0, b]` (`-p log p ≤ 1/e < 37/100`)
      (0, 37 / 100)
  else
    (-a * (logInterval K b).2, -b * (logInterval K a).1)

theorem entTermInterval_sound (K : ℕ) (a b : ℚ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    {p : ℝ} (hp_lo : (a : ℝ) ≤ p) (hp_hi : p ≤ (b : ℝ)) :
    ((entTermInterval K a b).1 : ℝ) ≤ entTerm p ∧
    entTerm p ≤ ((entTermInterval K a b).2 : ℝ) := by
  have hp0 : 0 ≤ p := le_trans (by exact_mod_cast ha0) hp_lo
  have hp1 : p ≤ 1 := le_trans hp_hi (by exact_mod_cast hb1)
  unfold entTermInterval
  split_ifs with ha_zero hb_zero hb_third
  · subst ha_zero hb_zero
    have hpz : p = 0 := le_antisymm (by simpa using hp_hi) (by simpa using hp_lo)
    simp [hpz, entTerm_zero]
  · have hb_pos : 0 < b := lt_of_le_of_ne (by linarith) (Ne.symm hb_zero)
    have hb_thirdR : (b : ℝ) ≤ 1 / 3 := by
      have hq : ((b : ℚ) : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by exact_mod_cast hb_third
      simpa using hq
    have hmono := entTerm_le_of_le_third hp0 hp_hi hb_thirdR
    have hlog := (logInterval_sound K b hb_pos).1
    have hb_posR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    rw [entTerm_eq_of_pos hb_posR] at hmono
    dsimp only; push_cast
    exact ⟨by simpa using entTerm_nonneg hp0 hp1, by nlinarith⟩
  · -- Universal `entTerm p ≤ 1/e < 37/100`: `entTerm p = -p log p = p * log(1/p) ≤ p * (1/(e*p) ...)`
    -- Elementary 2-line proof using `log (1 / (3 * p)) ≤ 1 / (3 * p) - 1` (actually `log (3/e)`):
    -- For `p > 0`, `log (37/100 / p) ≤ 37/100 / p - 1` → `-p log p ≤ 37/100 - p * (1 + log(37/100))`!
    -- Even simpler: `log (1 / (e_approx * p)) ≤ ...` with `e_approx = 100/37` (`log(100/37) < 1`):
    -- `log(100/37) = log((1 + 63/137)/(1 - 63/137)) < 1`!
    dsimp only; push_cast
    refine ⟨by simpa using entTerm_nonneg hp0 hp1, ?_⟩
    by_cases hpz : p = 0
    · simp [hpz, entTerm_zero]; norm_num
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
      rw [entTerm_eq_of_pos hp_pos]
      have hlog_c : Real.log (100 / 37 : ℝ) ≤ 1 := by
        have h := (atanh_series_bounds 4 (t := 63 / 137) (by norm_num) (by norm_num)).2
        have hr : (1 + (63 / 137 : ℝ)) / (1 - (63 / 137 : ℝ)) = 100 / 37 := by norm_num
        rw [hr] at h
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
        norm_num at h
        linarith
      have hstep := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 37 / 100) hp_pos)
      have hmul := mul_le_mul_of_nonneg_left hstep hp_pos.le
      have hrew : p * Real.log ((37 / 100 : ℝ) / p) = -p * Real.log (100 / 37 : ℝ) - p * Real.log p := by
        rw [Real.log_div (by norm_num) hp_pos.ne',
          show (37 / 100 : ℝ) = (100 / 37 : ℝ)⁻¹ by norm_num, Real.log_inv]
        ring
      have hsimp : p * ((37 / 100 : ℝ) / p - 1) = 37 / 100 - p := by field_simp [hp_pos.ne']
      nlinarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have ha_posR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
    have hb_posR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    have hp_pos : 0 < p := lt_of_lt_of_le ha_posR hp_lo
    rw [entTerm_eq_of_pos hp_pos]
    have hlog_a := (logInterval_sound K a ha_pos).1
    have hlog_b := (logInterval_sound K b hb_pos).2
    have hlog_lo : Real.log (a : ℝ) ≤ Real.log p := Real.log_le_log ha_posR hp_lo
    have hlog_hi : Real.log p ≤ Real.log (b : ℝ) := Real.log_le_log hp_pos hp_hi
    have hlog_b_np : Real.log (b : ℝ) ≤ 0 := Real.log_nonpos hb_posR.le (by exact_mod_cast hb1)
    have hlog_p_np : Real.log p ≤ 0 := Real.log_nonpos hp_pos.le hp1
    dsimp only; push_cast
    constructor
    · -- `-a * logHi b ≤ -p * log p`: since `0 < a ≤ p` and `0 ≤ -log b ≤ -log p`
      have h1 : (a : ℝ) * (-(logInterval K b).2 : ℝ) ≤ (a : ℝ) * (-Real.log (b : ℝ)) := by nlinarith
      have h2 : (a : ℝ) * (-Real.log (b : ℝ)) ≤ p * (-Real.log p) := by nlinarith
      linarith
    · -- `-p * log p ≤ -b * logLo a`: since `0 < p ≤ b` and `0 ≤ -log p ≤ -log a ≤ -logLo a`
      have h1 : p * (-Real.log p) ≤ (b : ℝ) * (-Real.log (a : ℝ)) := by nlinarith
      have h2 : (b : ℝ) * (-Real.log (a : ℝ)) ≤ (b : ℝ) * (-(logInterval K a).1 : ℝ) := by nlinarith
      linarith

/-- Computable certified rational interval `(lo, hi)` for `binEnt p` on `[a, b] ⊆ [0, 1]`. -/
def binEntInterval (K : ℕ) (a b : ℚ) : ℚ × ℚ :=
  let (l1, u1) := entTermInterval K a b
  let (l2, u2) := entTermInterval K (1 - b) (1 - a)
  (l1 + l2, u1 + u2)

theorem binEntInterval_sound (K : ℕ) (a b : ℚ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    {p : ℝ} (hp_lo : (a : ℝ) ≤ p) (hp_hi : p ≤ (b : ℝ)) :
    ((binEntInterval K a b).1 : ℝ) ≤ binEnt p ∧
    binEnt p ≤ ((binEntInterval K a b).2 : ℝ) := by
  have h1 := entTermInterval_sound K a b ha0 hab hb1 hp_lo hp_hi
  have h2 := entTermInterval_sound K (1 - b) (1 - a) (by linarith) (by linarith) (by linarith)
    (p := 1 - p) (by push_cast; linarith) (by push_cast; linarith)
  unfold binEntInterval binEnt
  dsimp only; push_cast
  exact ⟨by linarith, by linarith⟩

/-- Computable certified rational interval for `binEnt (p + q - p*q)` on `[pLo, pHi] × [qLo, qHi] ⊆ [0, 1]^2`. -/
def unionBinEntInterval (K : ℕ) (pLo pHi qLo qHi : ℚ) : ℚ × ℚ :=
  let uLo := pLo + qLo - pLo * qLo
  let uHi := pHi + qHi - pHi * qHi
  binEntInterval K uLo uHi

theorem unionBinEntInterval_sound (K : ℕ) (pLo pHi qLo qHi : ℚ)
    (hp0 : 0 ≤ pLo) (hple : pLo ≤ pHi) (hp1 : pHi ≤ 1)
    (hq0 : 0 ≤ qLo) (hqle : qLo ≤ qHi) (hq1 : qHi ≤ 1)
    {p q : ℝ} (hpa : (pLo : ℝ) ≤ p) (hpb : p ≤ (pHi : ℝ))
    (hqa : (qLo : ℝ) ≤ q) (hqb : q ≤ (qHi : ℝ)) :
    ((unionBinEntInterval K pLo pHi qLo qHi).1 : ℝ) ≤ binEnt (p + q - p * q) ∧
    binEnt (p + q - p * q) ≤ ((unionBinEntInterval K pLo pHi qLo qHi).2 : ℝ) := by
  have huLo0 : 0 ≤ pLo + qLo - pLo * qLo := by nlinarith
  have huHi1 : pHi + qHi - pHi * qHi ≤ 1 := by nlinarith
  have hule : pLo + qLo - pLo * qLo ≤ pHi + qHi - pHi * qHi := by nlinarith
  have hpLoR : (0 : ℝ) ≤ pLo := by exact_mod_cast hp0
  have hpHiR : (pHi : ℝ) ≤ 1 := by exact_mod_cast hp1
  have hqLoR : (0 : ℝ) ≤ qLo := by exact_mod_cast hq0
  have hqHiR : (qHi : ℝ) ≤ 1 := by exact_mod_cast hq1
  have h1 : ((pLo + qLo - pLo * qLo : ℚ) : ℝ) ≤ p + q - p * q := by push_cast; nlinarith
  have h2 : p + q - p * q ≤ ((pHi + qHi - pHi * qHi : ℚ) : ℝ) := by push_cast; nlinarith
  exact binEntInterval_sound K _ _ huLo0 hule huHi1 h1 h2

/-! ### Section 5: Reusable Reflective Box-Cover Checker (`decide`, Zero `native_decide`) -/

/-- A closed 2D rational box `[pLo, pHi] × [qLo, qHi] ⊆ [0, 1]^2`. -/
structure RatBox where
  pLo : ℚ
  pHi : ℚ
  qLo : ℚ
  qHi : ℚ
  deriving DecidableEq, Repr

/-- Membership of `(p, q) ∈ ℝ × ℝ` in a `RatBox`. -/
def RatBox.mem (b : RatBox) (p q : ℝ) : Prop :=
  (b.pLo : ℝ) ≤ p ∧ p ≤ (b.pHi : ℝ) ∧ (b.qLo : ℝ) ≤ q ∧ q ≤ (b.qHi : ℝ)

/-- Pure-rational check that on `b ⊆ [0, 1]^2`, the product-weighted union entropy inequality
`κ * ((1 - q) * binEnt p + (1 - p) * binEnt q) ≤ binEnt (p + q - p * q)` holds!
ZERO `Real.log` in computation! -/
def checkWeightedBox (K : ℕ) (κ : ℚ) (b : RatBox) : Bool :=
  let valid := decide (0 ≤ κ ∧ 0 ≤ b.pLo ∧ b.pLo ≤ b.pHi ∧ b.pHi ≤ 1 ∧
    0 ≤ b.qLo ∧ b.qLo ≤ b.qHi ∧ b.qHi ≤ 1)
  if !valid then false
  else
    let hpHi := (binEntInterval K b.pLo b.pHi).2
    let hqHi := (binEntInterval K b.qLo b.qHi).2
    let huLo := (unionBinEntInterval K b.pLo b.pHi b.qLo b.qHi).1
    decide (κ * ((1 - b.qLo) * hpHi + (1 - b.pLo) * hqHi) ≤ huLo)

/-- Reflective checker over a list of `RatBox`es. -/
def checkCover (K : ℕ) (κ : ℚ) (boxes : List RatBox) : Bool :=
  boxes.all (checkWeightedBox K κ)

theorem checkWeightedBox_sound (K : ℕ) (κ : ℚ) (b : RatBox)
    (hok : checkWeightedBox K κ b = true)
    {p q : ℝ} (hmem : b.mem p q) :
    (κ : ℝ) * ((1 - q) * binEnt p + (1 - p) * binEnt q) ≤ binEnt (p + q - p * q) := by
  unfold checkWeightedBox at hok
  dsimp only at hok
  by_cases hval : 0 ≤ κ ∧ 0 ≤ b.pLo ∧ b.pLo ≤ b.pHi ∧ b.pHi ≤ 1 ∧
      0 ≤ b.qLo ∧ b.qLo ≤ b.qHi ∧ b.qHi ≤ 1
  · simp only [decide_eq_true hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq] at hok
    rcases hval with ⟨hκ0, hp0, hple, hp1, hq0, hqle, hq1⟩
    rcases hmem with ⟨hpa, hpb, hqa, hqb⟩
    have hp := (binEntInterval_sound K b.pLo b.pHi hp0 hple hp1 hpa hpb).2
    have hq := (binEntInterval_sound K b.qLo b.qHi hq0 hqle hq1 hqa hqb).2
    have hu := (unionBinEntInterval_sound K b.pLo b.pHi b.qLo b.qHi hp0 hple hp1 hq0 hqle hq1 hpa hpb hqa hqb).1
    have hp_nn : 0 ≤ binEnt p := add_nonneg
      (entTerm_nonneg (le_trans (by exact_mod_cast hp0) hpa) (le_trans hpb (by exact_mod_cast hp1)))
      (entTerm_nonneg (by linarith [show (b.pHi : ℝ) ≤ 1 by exact_mod_cast hp1])
        (by linarith [show (0 : ℝ) ≤ b.pLo by exact_mod_cast hp0]))
    have hq_nn : 0 ≤ binEnt q := add_nonneg
      (entTerm_nonneg (le_trans (by exact_mod_cast hq0) hqa) (le_trans hqb (by exact_mod_cast hq1)))
      (entTerm_nonneg (by linarith [show (b.qHi : ℝ) ≤ 1 by exact_mod_cast hq1])
        (by linarith [show (0 : ℝ) ≤ b.qLo by exact_mod_cast hq0]))
    have h1q : 0 ≤ 1 - q := by linarith [show (b.qHi : ℝ) ≤ 1 by exact_mod_cast hq1]
    have h1p : 0 ≤ 1 - p := by linarith [show (b.pHi : ℝ) ≤ 1 by exact_mod_cast hp1]
    have hokR : (κ : ℝ) * ((1 - (b.qLo : ℝ)) * ((binEntInterval K b.pLo b.pHi).2 : ℝ) +
        (1 - (b.pLo : ℝ)) * ((binEntInterval K b.qLo b.qHi).2 : ℝ)) ≤
        ((unionBinEntInterval K b.pLo b.pHi b.qLo b.qHi).1 : ℝ) := by
      exact_mod_cast hok
    have hκR : (0 : ℝ) ≤ κ := by exact_mod_cast hκ0
    have h1 : (1 - q) * binEnt p ≤ (1 - (b.qLo : ℝ)) * ((binEntInterval K b.pLo b.pHi).2 : ℝ) := by
      nlinarith
    have h2 : (1 - p) * binEnt q ≤ (1 - (b.pLo : ℝ)) * ((binEntInterval K b.qLo b.qHi).2 : ℝ) := by
      nlinarith
    nlinarith
  · simp [hval] at hok

theorem checkCover_sound (K : ℕ) (κ : ℚ) (boxes : List RatBox)
    (hok : checkCover K κ boxes = true)
    {p q : ℝ} (hcov : ∃ b ∈ boxes, b.mem p q) :
    (κ : ℝ) * ((1 - q) * binEnt p + (1 - p) * binEnt q) ≤ binEnt (p + q - p * q) := by
  obtain ⟨b, hb, hmem⟩ := hcov
  unfold checkCover at hok
  rw [List.all_eq_true] at hok
  exact checkWeightedBox_sound K κ b (hok b hb) hmem

/-! ### Section 6: Live Kernel-Verified Smoke Tests (`decide`, Zero `native_decide`) -/

/-- Smoke Test 1: Certified rational multi-box cover for `κ = 1/4` on `[1/10, 3/10]^2`
evaluated purely in `ℚ` with ZERO `Real.log` in the box checker! -/
private def smokeBoxes : List RatBox :=
  [ ⟨1 / 10, 2 / 10, 1 / 10, 2 / 10⟩,
    ⟨1 / 10, 2 / 10, 2 / 10, 3 / 10⟩,
    ⟨2 / 10, 3 / 10, 1 / 10, 2 / 10⟩,
    ⟨2 / 10, 3 / 10, 2 / 10, 3 / 10⟩ ]

private lemma smokeBoxes_ok : checkCover 3 (1 / 4) smokeBoxes = true := by
  norm_num [checkCover, checkWeightedBox, smokeBoxes, binEntInterval, unionBinEntInterval,
    entTermInterval, logInterval, scaleToUnit, scaleUp, scaleDown, logGeOneInterval,
    atanhPoly, atanhSum, atanhErr, log2Lo, log2Hi]

theorem smoke_weighted_box_cover {p q : ℝ}
    (hp1 : (1 / 10 : ℝ) ≤ p) (hp2 : p ≤ 3 / 10)
    (hq1 : (1 / 10 : ℝ) ≤ q) (hq2 : q ≤ 3 / 10) :
    (1 / 4 : ℝ) * ((1 - q) * binEnt p + (1 - p) * binEnt q) ≤ binEnt (p + q - p * q) := by
  have hcov : ∃ b ∈ smokeBoxes, b.mem p q := by
    by_cases hp : p ≤ 2 / 10 <;> by_cases hq : q ≤ 2 / 10
    · refine ⟨⟨1/10, 2/10, 1/10, 2/10⟩, by simp [smokeBoxes], ?_⟩
      simp only [RatBox.mem]; norm_num; exact ⟨hp1, by linarith, hq1, by linarith⟩
    · refine ⟨⟨1/10, 2/10, 2/10, 3/10⟩, by simp [smokeBoxes], ?_⟩
      simp only [RatBox.mem]; norm_num; exact ⟨hp1, by linarith, by linarith, hq2⟩
    · refine ⟨⟨2/10, 3/10, 1/10, 2/10⟩, by simp [smokeBoxes], ?_⟩
      simp only [RatBox.mem]; norm_num; exact ⟨by linarith, hp2, hq1, by linarith⟩
    · refine ⟨⟨2/10, 3/10, 2/10, 3/10⟩, by simp [smokeBoxes], ?_⟩
      simp only [RatBox.mem]; norm_num; exact ⟨by linarith, hp2, by linarith, hq2⟩
  have h := checkCover_sound 3 (1 / 4) smokeBoxes smokeBoxes_ok hcov
  norm_num at h
  exact h

/-- Smoke Test 2: Pure-kernel `decide` verification of `expUpperInt` (`exp(1/2) ≤ 1666 / 1000`)! -/
private lemma smoke_exp_half_check : expUpperInt 100000 1 2048 10 ≤ 166600 := by decide

theorem smoke_exp_half : Real.exp (1 / 2 : ℝ) ≤ 1666 / 1000 := by
  have h := expUpperInt_sound 100000 1 2048 10 (by norm_num) (by norm_num)
  have harg : ((1 : ℕ) : ℝ) * (2 ^ 10 : ℝ) / ((2048 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [harg] at h
  have hle : (expUpperInt 100000 1 2048 10 : ℝ) ≤ 166600 := by exact_mod_cast smoke_exp_half_check
  norm_num at h
  linarith

/-- Smoke Test 3: Pure-kernel `decide` verification of a Yang–Zhang Lemma 3 5-class integer
supporting-plane certificate (`checkYZPairCert`, ZERO `Real.log`, ZERO `Real.exp`)! -/
private def smokeYZP : Fin 5 → ℕ := fun i => if i.val < 4 then 1200 else 5200

private lemma smoke_yz_pair_check :
    checkYZPairCert 10 10000 1 2048 8 2 (fun _ => 1) smokeYZP = true := by
  decide

theorem smoke_yz_pair_cert :
    let r : Fin 4 → ℝ := fun _ => (1 : ℝ) / 2
    let T : ℝ := ((1 + r 0) * (1 + r 1) * (1 + r 2) * (1 + r 3) - 1)⁻¹
    let ξ : Fin 4 → ℝ := fun i => T * r i
    let ξ5 : ℝ := 1 - (ξ 0 + ξ 1 + ξ 2 + ξ 3)
    let C : ℝ := (1 + T) / ((1 - ξ 0) * (1 - ξ 1) * (1 - ξ 2) * (1 - ξ 3))
    Real.exp (1 / 8 : ℝ) * ((5200 : ℝ) / (10 : ℝ) ^ 4) ^ 3 ≤ C * ξ5 ^ 3 := by
  have h := (checkYZPairCert_sound 10 10000 1 2048 8 2 (fun _ => 1)
    smokeYZP smoke_yz_pair_check).2.2.2.2
  have hp4 : smokeYZP 4 = 5200 := rfl
  have hd : ((1 : ℕ) : ℝ) * (2 ^ 8 : ℝ) / ((2048 : ℕ) : ℝ) = 1 / 8 := by norm_num
  dsimp only at h
  rw [hp4, hd] at h
  norm_num at h ⊢
  exact h

end RationalLogCert

end
