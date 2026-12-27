module
-- Adapted from lukeivers/frankl-union-closed-4002-lean4 @ 5a66e6cc (Apache-2.0): imports renamed to Submission.Frankl4003.*.

public import Submission.Frankl4003.FranklEntropy
public import Submission.Frankl4003.YangZhangLemma3
public import Submission.Frankl4003.YangZhangLemma4

/-
Frankl's Union-Closed Sets Conjecture — Lean 4.36.0 Certification Library
Module: `YangZhangCore.lean`
Core probability & information-theoretic foundation for Yang–Zhang (`hexagon:2612.01413v1`):
1. Bridges between `FranklEntropy`, `YangZhangLemma3`, `YangZhangLemma4`, `Fin 4` permutation
   invariance of `W(t, q) + 3 D(q ‖ ρ)`, `W(t, q) ≥ h(∑_{i<4} q_i)`, and Data-Processing Inequality
   (log-sum inequality) for `klDiv`.
2. Explicit conditional i.i.d. 2-draw product construction `condIID2` on finite probability spaces,
   directly deriving marginals, `H(D* | Z, G) = 2 H(X, Y | Z, G)` (Eq. 2.3), `E[J ⟨v^A, v^B⟩] ≥ 0`
   (Eq. 2.2), and Cauchy–Schwarz `(E[J f(A)])^2 / P(J=1) ≤ E[J f(A) f(B)]` (Eq. 4.1).
3. Explicit per-coordinate binary label-word joint law `jointXYG` and complete proof of
   **Yang–Zhang Lemma 2 (`yang_zhang_lemma2`, Eq. 2.1)**.
Zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section

open Finset BigOperators FranklEntropy YangZhangLemma3

namespace YangZhangCore

/-! ### Section 1: Entropy / `yzW` / `yzKL5` Bridges & Data-Processing Inequality -/

lemma entTerm_eq_neg_entG (x : ℝ) : FranklEntropy.entTerm x = -YangZhangLemma3.entG x := by
  unfold FranklEntropy.entTerm YangZhangLemma3.entG
  split_ifs <;> ring

lemma binEnt_eq_yzBinEnt (x : ℝ) : FranklEntropy.binEnt x = YangZhangLemma3.yzBinEnt x := by
  unfold FranklEntropy.binEnt YangZhangLemma3.yzBinEnt
  rw [entTerm_eq_neg_entG, entTerm_eq_neg_entG]
  ring

lemma binEnt_eq_l4BinEnt (x : ℝ) : FranklEntropy.binEnt x = YangZhangLemma4.binEnt x := by
  unfold FranklEntropy.binEnt YangZhangLemma4.binEnt FranklEntropy.entTerm YangZhangLemma4.entG
  split_ifs <;> ring

/-- Extend a permutation of `Fin 4` to `Fin 5` fixing `4`. -/
def perm4To5 (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 5) where
  toFun := Fin.lastCases (Fin.last 4) (fun i => (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last 4) (fun i => (σ.symm i).castSucc)
  left_inv := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · dsimp only; rw [Fin.lastCases_last, Fin.lastCases_last]
    · intro j; dsimp only; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, Equiv.symm_apply_apply]
  right_inv := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · dsimp only; rw [Fin.lastCases_last, Fin.lastCases_last]
    · intro j; dsimp only; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, Equiv.apply_symm_apply]

lemma perm4To5_castSucc (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    perm4To5 σ i.castSucc = (σ i).castSucc := by
  simp [perm4To5]

lemma perm4To5_last (σ : Equiv.Perm (Fin 4)) :
    perm4To5 σ 4 = 4 := by
  have h4 : (4 : Fin 5) = Fin.last 4 := rfl
  rw [h4]
  change Fin.lastCases (Fin.last 4) (fun i => (σ i).castSucc) (Fin.last 4) = Fin.last 4
  exact Fin.lastCases_last

/-- `yzW t q + 3 * yzKL5 q ρ` is invariant under any permutation of the first 4 classes! -/
lemma yzW_add_kl_perm4 (σ : Equiv.Perm (Fin 4)) (t : ℝ) (q ρ : Fin 5 → ℝ) :
    yzW t (q ∘ perm4To5 σ) + 3 * yzKL5 (q ∘ perm4To5 σ) (ρ ∘ perm4To5 σ) =
      yzW t q + 3 * yzKL5 q ρ := by
  have hW : yzW t (q ∘ perm4To5 σ) = yzW t q := by
    unfold yzW
    congr 1
    have h1 : ∀ i : Fin 4,
        (yzBinEnt ((q ∘ perm4To5 σ) i.castSucc) - Lambda t ((q ∘ perm4To5 σ) i.castSucc)) =
        (yzBinEnt (q (σ i).castSucc) - Lambda t (q (σ i).castSucc)) := by
      intro i; simp [perm4To5_castSucc]
    simp_rw [h1]
    exact Equiv.sum_comp σ (fun j : Fin 4 => yzBinEnt (q j.castSucc) - Lambda t (q j.castSucc))
  have hKL : yzKL5 (q ∘ perm4To5 σ) (ρ ∘ perm4To5 σ) = yzKL5 q ρ := by
    unfold yzKL5
    exact Equiv.sum_comp (perm4To5 σ)
      (fun i : Fin 5 => if q i = 0 then 0 else q i * Real.log (q i / ρ i))
  rw [hW, hKL]

/-- Exact single-term algebraic identity: for `0 ≤ z < 1`, `t = z / (1 - z)`, and `0 ≤ x ≤ 1`,
`binEnt (z + (1 - z) * x) = binEnt z + (1 - z) * (binEnt x - Lambda (z / (1 - z)) x)`. -/
lemma binEnt_mix_eq_lambda {z x : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    FranklEntropy.binEnt (z + (1 - z) * x) =
      (1 - z) * (Lambda (z / (1 - z)) 1 + FranklEntropy.binEnt x - Lambda (z / (1 - z)) x) := by
  have h1mz : 0 < 1 - z := by linarith
  set t := z / (1 - z)
  have ht0 : 0 ≤ t := div_nonneg hz0 h1mz.le
  have h1pt : 1 + t = (1 - z)⁻¹ := by simp only [t]; field_simp [h1mz.ne']; ring
  have h1pt_pos : 0 < 1 + t := by positivity
  -- Use `entG (a * b) = a * entG b + b * entG a` for `a ≥ 0, b ≥ 0`:
  have hentG_mul : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      entG (a * b) = a * entG b + b * entG a := by
    intro a b ha hb
    by_cases ha0 : a = 0
    · simp [ha0, entG_zero]
    · by_cases hb0 : b = 0
      · simp [hb0, entG_zero]
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        rw [entG_of_pos (mul_pos hap hbp), entG_of_pos hap, entG_of_pos hbp,
          Real.log_mul hap.ne' hbp.ne']
        ring
  have hzx : z + (1 - z) * x = (1 - z) * (t + x) := by
    simp only [t]; field_simp [h1mz.ne']
  have h1mzx : 1 - (z + (1 - z) * x) = (1 - z) * (1 - x) := by ring
  have h1mz_eq : z = (1 - z) * t := by simp only [t]; field_simp [h1mz.ne']
  rw [binEnt_eq_yzBinEnt, binEnt_eq_yzBinEnt]
  unfold yzBinEnt Lambda
  rw [h1mzx, hzx, hentG_mul (1 - z) (t + x) h1mz.le (by linarith),
    hentG_mul (1 - z) (1 - x) h1mz.le (by linarith)]
  have hL1 : entG (t + 1) = (1 + t) * Real.log (1 + t) := by
    rw [entG_of_pos (by linarith)]; ring
  have hG1mz : entG (1 - z) = -(1 - z) * Real.log (1 + t) := by
    rw [entG_of_pos h1mz, h1pt, Real.log_inv]; ring
  rw [hG1mz]
  have h1pt_eq : (1 - z) * (t + 1) = 1 := by simp only [t]; field_simp [h1mz.ne']; ring
  have hentG_1 : entG 1 = 0 := entG_one
  rw [hentG_1, hL1]
  have hcancel : (1 - z) * ((1 + t) * Real.log (1 + t)) = Real.log (1 + t) := by
    calc (1 - z) * ((1 + t) * Real.log (1 + t))
        = ((1 - z) * (t + 1)) * Real.log (1 + t) := by ring
      _ = Real.log (1 + t) := by rw [h1pt_eq, one_mul]
  have htx1 : ((t + x) + (1 - x)) * (-(1 - z) * Real.log (1 + t)) = -Real.log (1 + t) := by
    calc ((t + x) + (1 - x)) * (-(1 - z) * Real.log (1 + t))
        = -(((1 - z) * (t + 1)) * Real.log (1 + t)) := by ring
      _ = -Real.log (1 + t) := by rw [h1pt_eq, one_mul]
  linear_combination hcancel + htx1

/-- Exact 4-output-bit identity (Yang–Zhang p. 4):
For `0 ≤ z < 1` and `q : Fin 5 → ℝ` with `q ≥ 0` and `∑ q = 1`:
`∑_{i : Fin 4} h(z + (1 - z) q_i) = 3 h(z) + (1 - z) W(z / (1 - z), q)`. -/
lemma sum_four_binEnt_mix {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (q : Fin 5 → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin 5, q i = 1) :
    ∑ i : Fin 4, FranklEntropy.binEnt (z + (1 - z) * q i.castSucc) =
      3 * FranklEntropy.binEnt z + (1 - z) * yzW (z / (1 - z)) q := by
  have h1mz : 0 < 1 - z := by linarith
  have hq_le : ∀ i : Fin 4, q i.castSucc ≤ 1 := by
    intro i; rw [← hq_sum]
    exact Finset.single_le_sum (fun j _ => hq0 j) (Finset.mem_univ i.castSucc)
  have hhz : FranklEntropy.binEnt z = (1 - z) * Lambda (z / (1 - z)) 1 := by
    have h0 := binEnt_mix_eq_lambda hz0 hz1 (x := 0) le_rfl (by norm_num)
    simp only [mul_zero, add_zero, binEnt_zero] at h0
    have hL0 : Lambda (z / (1 - z)) 0 = 0 := by
      unfold Lambda; rw [add_zero, entG_zero]; ring
    rw [hL0] at h0; linarith
  have hsum : ∑ i : Fin 4, FranklEntropy.binEnt (z + (1 - z) * q i.castSucc) =
      ∑ i : Fin 4, (1 - z) * (Lambda (z / (1 - z)) 1 + FranklEntropy.binEnt (q i.castSucc) -
        Lambda (z / (1 - z)) (q i.castSucc)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact binEnt_mix_eq_lambda hz0 hz1 (hq0 i.castSucc) (hq_le i)
  rw [hsum, ← Finset.mul_sum]
  simp only [yzW, ← binEnt_eq_yzBinEnt]
  rw [hhz]
  have h4 : ∑ i : Fin 4, (Lambda (z / (1 - z)) 1 + FranklEntropy.binEnt (q i.castSucc) -
        Lambda (z / (1 - z)) (q i.castSucc)) =
      4 * Lambda (z / (1 - z)) 1 +
        ∑ i : Fin 4, (FranklEntropy.binEnt (q i.castSucc) -
          Lambda (z / (1 - z)) (q i.castSucc)) := by
    have hsplit : ∀ i : Fin 4,
        Lambda (z / (1 - z)) 1 + FranklEntropy.binEnt (q i.castSucc) -
          Lambda (z / (1 - z)) (q i.castSucc) =
        Lambda (z / (1 - z)) 1 +
          (FranklEntropy.binEnt (q i.castSucc) - Lambda (z / (1 - z)) (q i.castSucc)) := by
      intro i; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [h4]; ring

/-- Concavity of `FranklEntropy.binEnt` on `[0, 1]`: for `0 ≤ a ≤ 1`, `0 ≤ b ≤ 1`, `0 ≤ θ ≤ 1`,
`θ * binEnt a + (1 - θ) * binEnt b ≤ binEnt (θ * a + (1 - θ) * b)`. -/
lemma binEnt_concave {a b θ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * FranklEntropy.binEnt a + (1 - θ) * FranklEntropy.binEnt b ≤
      FranklEntropy.binEnt (θ * a + (1 - θ) * b) := by
  -- Direct 1-line proof via `gibbs_ineq` on `Bool` (or `log_le_sub_one_of_pos`)!
  set c := θ * a + (1 - θ) * b
  have hc0 : 0 ≤ c := by nlinarith
  have hc1 : c ≤ 1 := by nlinarith
  have hterm : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      θ * x + (1 - θ) * y = c →
      θ * FranklEntropy.entTerm x + (1 - θ) * FranklEntropy.entTerm y ≤
        FranklEntropy.entTerm c := by
    intro x y hx0 hx1 hy0 hy1 hxy
    by_cases hc_zero : c = 0
    · have hθx : θ * x = 0 := by nlinarith
      have h1y : (1 - θ) * y = 0 := by nlinarith
      have h1 : θ * FranklEntropy.entTerm x = 0 := by
        rcases mul_eq_zero.mp hθx with h | h <;> simp [h, entTerm_zero]
      have h2 : (1 - θ) * FranklEntropy.entTerm y = 0 := by
        rcases mul_eq_zero.mp h1y with h | h <;> simp [h, entTerm_zero]
      rw [h1, h2, hc_zero, entTerm_zero]; norm_num
    · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
      have hpart : ∀ u : ℝ, 0 ≤ u → FranklEntropy.entTerm u ≤ -u * Real.log c + (c - u) := by
        intro u hu0
        by_cases hu : u = 0
        · simp [hu, entTerm_zero]; linarith
        · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
          rw [entTerm_eq_of_pos hup]
          have hlog := Real.log_le_sub_one_of_pos (div_pos hc_pos hup)
          rw [Real.log_div hc_pos.ne' hup.ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hup.le
          have hcancel : u * (c / u - 1) = c - u := by field_simp [hup.ne']
          rw [hcancel] at hmul
          linarith
      have hx_le := hpart x hx0
      have hy_le := hpart y hy0
      rw [entTerm_eq_of_pos hc_pos]
      have h1 : θ * FranklEntropy.entTerm x ≤ θ * (-x * Real.log c + (c - x)) :=
        mul_le_mul_of_nonneg_left hx_le hθ0
      have h2 : (1 - θ) * FranklEntropy.entTerm y ≤ (1 - θ) * (-y * Real.log c + (c - y)) :=
        mul_le_mul_of_nonneg_left hy_le (by linarith)
      have hcomb : θ * (-x * Real.log c + (c - x)) + (1 - θ) * (-y * Real.log c + (c - y)) =
          -c * Real.log c := by
        calc θ * (-x * Real.log c + (c - x)) + (1 - θ) * (-y * Real.log c + (c - y))
            = -(θ * x + (1 - θ) * y) * Real.log c + (c - (θ * x + (1 - θ) * y)) := by ring
          _ = -c * Real.log c := by rw [hxy]; ring
      linarith
  have hterm1 : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      θ * x + (1 - θ) * y = 1 - c →
      θ * FranklEntropy.entTerm x + (1 - θ) * FranklEntropy.entTerm y ≤
        FranklEntropy.entTerm (1 - c) := by
    intro x y hx0 hx1 hy0 hy1 hxy
    by_cases h1c : 1 - c = 0
    · have hθx : θ * x = 0 := by nlinarith
      have h1y : (1 - θ) * y = 0 := by nlinarith
      have h1 : θ * FranklEntropy.entTerm x = 0 := by
        rcases mul_eq_zero.mp hθx with h | h <;> simp [h, entTerm_zero]
      have h2 : (1 - θ) * FranklEntropy.entTerm y = 0 := by
        rcases mul_eq_zero.mp h1y with h | h <;> simp [h, entTerm_zero]
      rw [h1, h2, h1c, entTerm_zero]; norm_num
    · have h1c_pos : 0 < 1 - c := lt_of_le_of_ne (by linarith) (Ne.symm h1c)
      have hpart : ∀ u : ℝ, 0 ≤ u → FranklEntropy.entTerm u ≤ -u * Real.log (1 - c) + ((1 - c) - u) := by
        intro u hu0
        by_cases hu : u = 0
        · simp [hu, entTerm_zero]; linarith
        · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
          rw [entTerm_eq_of_pos hup]
          have hlog := Real.log_le_sub_one_of_pos (div_pos h1c_pos hup)
          rw [Real.log_div h1c_pos.ne' hup.ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hup.le
          have hcancel : u * ((1 - c) / u - 1) = (1 - c) - u := by field_simp [hup.ne']
          rw [hcancel] at hmul
          linarith
      have hx_le := hpart x hx0
      have hy_le := hpart y hy0
      rw [entTerm_eq_of_pos h1c_pos]
      have h1 : θ * FranklEntropy.entTerm x ≤ θ * (-x * Real.log (1 - c) + ((1 - c) - x)) :=
        mul_le_mul_of_nonneg_left hx_le hθ0
      have h2 : (1 - θ) * FranklEntropy.entTerm y ≤ (1 - θ) * (-y * Real.log (1 - c) + ((1 - c) - y)) :=
        mul_le_mul_of_nonneg_left hy_le (by linarith)
      have hcomb : θ * (-x * Real.log (1 - c) + ((1 - c) - x)) +
          (1 - θ) * (-y * Real.log (1 - c) + ((1 - c) - y)) = -(1 - c) * Real.log (1 - c) := by
        calc θ * (-x * Real.log (1 - c) + ((1 - c) - x)) +
              (1 - θ) * (-y * Real.log (1 - c) + ((1 - c) - y))
            = -(θ * x + (1 - θ) * y) * Real.log (1 - c) + ((1 - c) - (θ * x + (1 - θ) * y)) := by ring
          _ = -(1 - c) * Real.log (1 - c) := by rw [hxy]; ring
      linarith
  unfold FranklEntropy.binEnt
  have hA := hterm a b ha0 ha1 hb0 hb1 rfl
  have hB := hterm1 (1 - a) (1 - b) (by linarith) (by linarith) (by linarith) (by linarith) (by simp only [c]; ring)
  linarith

/-- Subadditivity of `binEnt` shifted by `z`: for `z ≥ 0, u ≥ 0, v ≥ 0, z + u + v ≤ 1`,
`binEnt z + binEnt (z + u + v) ≤ binEnt (z + u) + binEnt (z + v)`. -/
lemma binEnt_shift_add_le {z u v : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : z + u + v ≤ 1) :
    FranklEntropy.binEnt z + FranklEntropy.binEnt (z + u + v) ≤
      FranklEntropy.binEnt (z + u) + FranklEntropy.binEnt (z + v) := by
  by_cases huv : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0]
  · have huv_pos : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm huv)
    set θ := u / (u + v)
    have hθ0 : 0 ≤ θ := div_nonneg hu huv_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one huv_pos).mpr (by linarith)
    have h1mθ : 1 - θ = v / (u + v) := by simp only [θ]; field_simp [huv_pos.ne']; ring
    have h1c := binEnt_concave hz (by linarith) (by linarith) h1 hθ0 hθ1
    have h2c := binEnt_concave hz (by linarith) (by linarith) h1 (by linarith : 0 ≤ 1 - θ) (by linarith : 1 - θ ≤ 1)
    have hp1 : θ * z + (1 - θ) * (z + u + v) = z + v := by
      rw [h1mθ]; simp only [θ]; field_simp [huv_pos.ne']; ring
    have hp2 : (1 - θ) * z + (1 - (1 - θ)) * (z + u + v) = z + u := by
      rw [h1mθ]; field_simp [huv_pos.ne']; ring
    rw [hp1] at h1c
    rw [hp2] at h2c
    linarith

/-- **Yang–Zhang Lemma 4 Lower Bound on `W(t, q)`**:
For `t ≥ 0` and any probability vector `q` on `Fin 5` with `w = q 0 + q 1 + q 2 + q 3`:
`binEnt w ≤ yzW t q`. -/
theorem yzW_ge_binEnt_sum4 {t : ℝ} (ht : 0 ≤ t)
    (q : Fin 5 → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin 5, q i = 1) :
    FranklEntropy.binEnt (q 0 + q 1 + q 2 + q 3) ≤ yzW t q := by
  set z := t / (1 + t)
  have h1pt : 0 < 1 + t := by linarith
  have hz0 : 0 ≤ z := div_nonneg ht h1pt.le
  have hz1 : z < 1 := (div_lt_one h1pt).mpr (by linarith)
  have h1mz : 0 < 1 - z := by linarith
  have ht_eq : z / (1 - z) = t := by simp only [z]; field_simp [h1pt.ne', h1mz.ne']; ring
  set w := q 0 + q 1 + q 2 + q 3
  have hw0 : 0 ≤ w := by have := hq0 0; have := hq0 1; have := hq0 2; have := hq0 3; linarith
  have hw1 : w ≤ 1 := by
    have h5 : w + q 4 = 1 := by simpa [w, Fin.sum_univ_five] using hq_sum
    have := hq0 4; linarith
  have hsum4 := sum_four_binEnt_mix hz0 hz1 q hq0 hq_sum
  rw [ht_eq] at hsum4
  rw [Fin.sum_univ_four] at hsum4
  -- Apply `binEnt_shift_add_le` three times:
  have hs1 := binEnt_shift_add_le hz0 (mul_nonneg h1mz.le (hq0 0)) (mul_nonneg h1mz.le (hq0 1))
    (by have := hq0 2; have := hq0 3; nlinarith)
  have hs2 := binEnt_shift_add_le hz0
    (add_nonneg (mul_nonneg h1mz.le (hq0 0)) (mul_nonneg h1mz.le (hq0 1)))
    (mul_nonneg h1mz.le (hq0 2)) (by have := hq0 3; nlinarith)
  have hs3 := binEnt_shift_add_le hz0
    (add_nonneg (add_nonneg (mul_nonneg h1mz.le (hq0 0)) (mul_nonneg h1mz.le (hq0 1)))
      (mul_nonneg h1mz.le (hq0 2)))
    (mul_nonneg h1mz.le (hq0 3)) (by nlinarith)
  have hcomb : 3 * FranklEntropy.binEnt z + FranklEntropy.binEnt (z + (1 - z) * w) ≤
      FranklEntropy.binEnt (z + (1 - z) * q 0) + FranklEntropy.binEnt (z + (1 - z) * q 1) +
      FranklEntropy.binEnt (z + (1 - z) * q 2) + FranklEntropy.binEnt (z + (1 - z) * q 3) := by
    have heq : z + ((1 - z) * q 0 + (1 - z) * q 1 + (1 - z) * q 2) + (1 - z) * q 3 =
        z + (1 - z) * w := by simp only [w]; ring
    rw [heq] at hs3
    have h1a : z + (1 - z) * q 0 + (1 - z) * q 1 = z + ((1 - z) * q 0 + (1 - z) * q 1) := by ring
    have h2a : z + ((1 - z) * q 0 + (1 - z) * q 1) + (1 - z) * q 2 =
        z + ((1 - z) * q 0 + (1 - z) * q 1 + (1 - z) * q 2) := by ring
    rw [h1a] at hs1
    rw [h2a] at hs2
    linarith
  have hconc := binEnt_concave (a := 1) (b := w) (θ := z) (by norm_num) le_rfl hw0 hw1 hz0 hz1.le
  rw [binEnt_one, mul_zero, zero_add, mul_one] at hconc
  have hcs0 : q (Fin.castSucc (0 : Fin 4)) = q 0 := rfl
  have hcs1 : q (Fin.castSucc (1 : Fin 4)) = q 1 := rfl
  have hcs2 : q (Fin.castSucc (2 : Fin 4)) = q 2 := rfl
  have hcs3 : q (Fin.castSucc (3 : Fin 4)) = q 3 := rfl
  rw [hcs0, hcs1, hcs2, hcs3] at hsum4
  have hbound : (1 - z) * FranklEntropy.binEnt w ≤ (1 - z) * yzW t q := by linarith
  exact le_of_mul_le_mul_left hbound h1mz

/-- **Data-Processing Inequality (Log-Sum Inequality) for `klDiv`**:
For any map `f : α → β` with `s.image f ⊆ t`, `p ≥ 0, q ≥ 0`, and `p ≪ q` on `s`:
`klDiv t (pushforward s p f) (pushforward s q f) ≤ klDiv s p q`. -/
theorem klDiv_pushforward_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hmaps : ∀ a ∈ s, f a ∈ t)
    (p q : α → ℝ) (hp0 : ∀ a ∈ s, 0 ≤ p a) (hq0 : ∀ a ∈ s, 0 ≤ q a)
    (habs : ∀ a ∈ s, 0 < p a → 0 < q a) :
    klDiv t (pushforward s p f) (pushforward s q f) ≤ klDiv s p q := by
  unfold klDiv
  -- Partition `s` into fibers over `b ∈ t`
  have hfib : ∑ a ∈ s, (if p a = 0 then 0 else p a * Real.log (p a / q a)) =
      ∑ b ∈ t, ∑ a ∈ s.filter (fun a => f a = b),
        (if p a = 0 then 0 else p a * Real.log (p a / q a)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [hfib]
  apply Finset.sum_le_sum
  intro b _
  set sb := s.filter (fun a => f a = b)
  set P := pushforward s p f b
  set Q := pushforward s q f b
  have hP_eq : P = ∑ a ∈ sb, p a := rfl
  have hQ_eq : Q = ∑ a ∈ sb, q a := rfl
  have hP_nn : 0 ≤ P := Finset.sum_nonneg (fun a ha => hp0 a (Finset.mem_filter.mp ha).1)
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg (fun a ha => hq0 a (Finset.mem_filter.mp ha).1)
  by_cases hP0 : P = 0
  · simp only [hP0, ↓reduceIte]
    have hall0 : ∀ a ∈ sb, p a = 0 := by
      intro a ha
      have hle : p a ≤ ∑ x ∈ sb, p x := Finset.single_le_sum
        (fun x hx => hp0 x (Finset.mem_filter.mp hx).1) ha
      have hge := hp0 a (Finset.mem_filter.mp ha).1
      linarith [hP_eq]
    rw [Finset.sum_eq_zero (fun a ha => by simp [hall0 a ha])]
  · have hP_pos : 0 < P := lt_of_le_of_ne hP_nn (Ne.symm hP0)
    have hQ_pos : 0 < Q := by
      have hex : ∃ a ∈ sb, 0 < p a := by
        by_contra hno
        have hz : ∑ a ∈ sb, p a = 0 := Finset.sum_eq_zero (fun a ha =>
          le_antisymm (not_lt.mp (fun h => hno ⟨a, ha, h⟩)) (hp0 a (Finset.mem_filter.mp ha).1))
        linarith [hP_eq]
      obtain ⟨a₀, ha₀, hp_a0⟩ := hex
      have hq_a0 := habs a₀ (Finset.mem_filter.mp ha₀).1 hp_a0
      have hle : q a₀ ≤ ∑ x ∈ sb, q x := Finset.single_le_sum
        (fun x hx => hq0 x (Finset.mem_filter.mp hx).1) ha₀
      linarith [hQ_eq]
    simp only [hP0, ↓reduceIte]
    -- Show `P * log (P / Q) ≤ ∑_{a ∈ sb} (if p a = 0 then 0 else p a * log (p a / q a))`
    have hstep : ∀ a ∈ sb,
        p a * Real.log (P / Q) + (p a - (P / Q) * q a) ≤
          (if p a = 0 then 0 else p a * Real.log (p a / q a)) := by
      intro a ha
      have has : a ∈ s := (Finset.mem_filter.mp ha).1
      by_cases hpa0 : p a = 0
      · simp only [hpa0, ↓reduceIte, zero_mul, zero_add, zero_sub]
        have : 0 ≤ (P / Q) * q a := mul_nonneg (div_nonneg hP_pos.le hQ_pos.le) (hq0 a has)
        linarith
      · have hpa_pos : 0 < p a := lt_of_le_of_ne (hp0 a has) (Ne.symm hpa0)
        have hqa_pos : 0 < q a := habs a has hpa_pos
        simp only [hpa0, ↓reduceIte]
        have hratio_pos : 0 < (P / Q) * (q a / p a) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        have hmul := mul_le_mul_of_nonneg_left hlog hpa_pos.le
        have hlog_eq : Real.log ((P / Q) * (q a / p a)) =
            Real.log (P / Q) - Real.log (p a / q a) := by
          rw [Real.log_mul (div_pos hP_pos hQ_pos).ne' (div_pos hqa_pos hpa_pos).ne',
            Real.log_div hqa_pos.ne' hpa_pos.ne', Real.log_div hpa_pos.ne' hqa_pos.ne']
          ring
        have hcancel : p a * ((P / Q) * (q a / p a) - 1) = (P / Q) * q a - p a := by
          field_simp [hpa_pos.ne', hQ_pos.ne']
        rw [hlog_eq, hcancel] at hmul
        linarith
    have hsum_le := Finset.sum_le_sum hstep
    have hLHS : ∑ a ∈ sb, (p a * Real.log (P / Q) + (p a - (P / Q) * q a)) =
        P * Real.log (P / Q) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [← hP_eq, ← hQ_eq]
      have hPQ : P / Q * Q = P := div_mul_cancel₀ P hQ_pos.ne'
      linarith
    linarith

lemma yzKL5_eq_klDiv (q ρ : Fin 5 → ℝ) :
    yzKL5 q ρ = klDiv Finset.univ q ρ := rfl

/-- Grouping the first 4 classes of `yzKL5` gives binary KL divergence `d(w ‖ a) ≤ yzKL5 q ρ`! -/
lemma binKL_le_yzKL5 (q ρ : Fin 5 → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin 5, q i = 1)
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ_sum : ∑ i : Fin 5, ρ i = 1)
    (habs : ∀ i, 0 < q i → 0 < ρ i) :
    let w := q 0 + q 1 + q 2 + q 3
    let a := ρ 0 + ρ 1 + ρ 2 + ρ 3
    (if w = 0 then 0 else w * Real.log (w / a)) +
      (if 1 - w = 0 then 0 else (1 - w) * Real.log ((1 - w) / (1 - a))) ≤ yzKL5 q ρ := by
  intro w a
  let f : Fin 5 → Bool := fun i => decide (i ≠ 4)
  have hdp := klDiv_pushforward_le (Finset.univ : Finset (Fin 5)) ({true, false} : Finset Bool) f
    (fun i _ => by cases f i <;> simp) q ρ (fun i _ => hq0 i) (fun i _ => hρ0 i)
    (fun i _ h => habs i h)
  rw [← yzKL5_eq_klDiv] at hdp
  have hp_true : pushforward Finset.univ q f true = w := by
    unfold pushforward
    have hfilt : (Finset.univ : Finset (Fin 5)).filter (fun i => f i = true) =
        {0, 1, 2, 3} := by decide
    rw [hfilt]
    simp [w, add_assoc]
  have hp_false : pushforward Finset.univ q f false = 1 - w := by
    unfold pushforward
    have hfilt : (Finset.univ : Finset (Fin 5)).filter (fun i => f i = false) = {4} := by decide
    rw [hfilt, Finset.sum_singleton]
    have h5 : w + q 4 = 1 := by simpa [w, Fin.sum_univ_five] using hq_sum
    linarith
  have hq_true : pushforward Finset.univ ρ f true = a := by
    unfold pushforward
    have hfilt : (Finset.univ : Finset (Fin 5)).filter (fun i => f i = true) =
        {0, 1, 2, 3} := by decide
    rw [hfilt]
    simp [a, add_assoc]
  have hq_false : pushforward Finset.univ ρ f false = 1 - a := by
    unfold pushforward
    have hfilt : (Finset.univ : Finset (Fin 5)).filter (fun i => f i = false) = {4} := by decide
    rw [hfilt, Finset.sum_singleton]
    have h5 : a + ρ 4 = 1 := by simpa [a, Fin.sum_univ_five] using hρ_sum
    linarith
  unfold klDiv at hdp
  rw [Finset.sum_pair (by decide : true ≠ false), hp_true, hp_false, hq_true, hq_false] at hdp
  exact hdp

/-! ### Section 2: Explicit Conditional i.i.d. 2-Draw Construction (`condIID2`) -/

/-- Explicit conditional i.i.d. 2-draw distribution on `s ×ˢ s` given `Z : Ω → γ`:
`P(a, b) = w(a) * w(b) / P(Z = Z a)` when `Z a = Z b` and `P(Z = Z a) ≠ 0`, else `0`. -/
noncomputable def condIID2 {Ω γ : Type*} [DecidableEq γ]
    (s : Finset Ω) (w : Ω → ℝ) (Z : Ω → γ) (p : Ω × Ω) : ℝ :=
  if Z p.1 = Z p.2 ∧ pushforward s w Z (Z p.1) ≠ 0 then
    w p.1 * w p.2 / pushforward s w Z (Z p.1)
  else 0

lemma condIID2_nonneg {Ω γ : Type*} [DecidableEq γ]
    (s : Finset Ω) (w : Ω → ℝ) (Z : Ω → γ) (hw : ∀ a ∈ s, 0 ≤ w a) :
    ∀ p ∈ s ×ˢ s, 0 ≤ condIID2 s w Z p := by
  intro p hp
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
  unfold condIID2
  split_ifs with h
  · exact div_nonneg (mul_nonneg (hw p.1 h1) (hw p.2 h2)) (pushforward_nonneg hw Z (Z p.1))
  · exact le_rfl

lemma condIID2_sum_snd {Ω γ : Type*} [DecidableEq γ]
    (s : Finset Ω) (w : Ω → ℝ) (Z : Ω → γ) (hw : ∀ a ∈ s, 0 ≤ w a) (a : Ω) (ha : a ∈ s) :
    ∑ b ∈ s, condIID2 s w Z (a, b) = w a := by
  set pz := pushforward s w Z (Z a)
  by_cases hpz : pz = 0
  · have hwa : w a = 0 := by
      have hle : w a ≤ ∑ x ∈ s.filter (fun x => Z x = Z a), w x :=
        Finset.single_le_sum (fun x hx => hw x (Finset.mem_filter.mp hx).1)
          (Finset.mem_filter.mpr ⟨ha, rfl⟩)
      have hge := hw a ha
      linarith [show pz = ∑ x ∈ s.filter (fun x => Z x = Z a), w x from rfl]
    rw [hwa]
    apply Finset.sum_eq_zero
    intro b _
    simp [condIID2, pz, hpz]
  · calc ∑ b ∈ s, condIID2 s w Z (a, b)
        = ∑ b ∈ s.filter (fun b => Z b = Z a), (w a * w b / pz) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro b _
          unfold condIID2
          by_cases hZ : Z b = Z a
          · simp [hZ, pz, hpz]
          · have hZ' : Z a ≠ Z b := Ne.symm hZ
            simp [hZ, hZ']
      _ = (w a * ∑ b ∈ s.filter (fun b => Z b = Z a), w b) / pz := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
      _ = w a * pz / pz := rfl
      _ = w a := mul_div_cancel_right₀ (w a) hpz

lemma condIID2_symm {Ω γ : Type*} [DecidableEq γ]
    (s : Finset Ω) (w : Ω → ℝ) (Z : Ω → γ) (a b : Ω) :
    condIID2 s w Z (a, b) = condIID2 s w Z (b, a) := by
  unfold condIID2
  by_cases hZ : Z a = Z b
  · simp [hZ, mul_comm]
  · have hZ' : Z b ≠ Z a := Ne.symm hZ
    simp [hZ, hZ']

lemma condIID2_sum_fst {Ω γ : Type*} [DecidableEq γ]
    (s : Finset Ω) (w : Ω → ℝ) (Z : Ω → γ) (hw : ∀ a ∈ s, 0 ≤ w a) (b : Ω) (hb : b ∈ s) :
    ∑ a ∈ s, condIID2 s w Z (a, b) = w b := by
  simp_rw [condIID2_symm s w Z _ b]
  exact condIID2_sum_snd s w Z hw b hb

theorem isProbDist_condIID2 {Ω γ : Type*} [DecidableEq γ]
    (s : Finset Ω) (w : Ω → ℝ) (Z : Ω → γ) (hw : IsProbDist s w) :
    IsProbDist (s ×ˢ s) (condIID2 s w Z) := by
  refine ⟨condIID2_nonneg s w Z hw.1, ?_⟩
  rw [Finset.sum_product]
  calc ∑ a ∈ s, ∑ b ∈ s, condIID2 s w Z (a, b)
      = ∑ a ∈ s, w a := Finset.sum_congr rfl (fun a ha => condIID2_sum_snd s w Z hw.1 a ha)
    _ = 1 := hw.2

lemma condIID2_fst_marginal {Ω γ : Type*} [DecidableEq Ω] [DecidableEq γ]
    (s : Finset Ω) (w : Ω → ℝ) (Z : Ω → γ) (hw : ∀ a ∈ s, 0 ≤ w a) (a : Ω) (ha : a ∈ s) :
    pushforward (s ×ˢ s) (condIID2 s w Z) Prod.fst a = w a := by
  unfold pushforward
  have hf : (s ×ˢ s).filter (fun p => p.1 = a) = ({a} : Finset Ω) ×ˢ s := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hy⟩, rfl⟩; exact ⟨rfl, hy⟩
    · rintro ⟨rfl, hy⟩; exact ⟨⟨ha, hy⟩, rfl⟩
  rw [hf, Finset.sum_product, Finset.sum_singleton]
  exact condIID2_sum_snd s w Z hw a ha

lemma condIID2_snd_marginal {Ω γ : Type*} [DecidableEq Ω] [DecidableEq γ]
    (s : Finset Ω) (w : Ω → ℝ) (Z : Ω → γ) (hw : ∀ a ∈ s, 0 ≤ w a) (b : Ω) (hb : b ∈ s) :
    pushforward (s ×ˢ s) (condIID2 s w Z) Prod.snd b = w b := by
  unfold pushforward
  have hf : (s ×ˢ s).filter (fun p => p.2 = b) = s ×ˢ ({b} : Finset Ω) := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨hx, rfl⟩
    · rintro ⟨hx, rfl⟩; exact ⟨⟨hx, hb⟩, rfl⟩
  rw [hf, Finset.sum_product_right, Finset.sum_singleton]
  exact condIID2_sum_fst s w Z hw b hb

lemma condIID2_Z_marginal {Ω γ : Type*} [DecidableEq γ]
    (s : Finset Ω) (w : Ω → ℝ) (Z : Ω → γ) (hw : ∀ a ∈ s, 0 ≤ w a) (z : γ) :
    pushforward (s ×ˢ s) (condIID2 s w Z) (fun p => Z p.1) z = pushforward s w Z z := by
  unfold pushforward
  have hf : (s ×ˢ s).filter (fun p => Z p.1 = z) = (s.filter (fun a => Z a = z)) ×ˢ s := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product]; tauto
  rw [hf, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a ha
  exact condIID2_sum_snd s w Z hw a (Finset.mem_filter.mp ha).1

lemma condIID2_Z_eq_of_ne_zero {Ω γ : Type*} [DecidableEq γ]
    {s : Finset Ω} {w : Ω → ℝ} {Z : Ω → γ} {p : Ω × Ω}
    (hp : condIID2 s w Z p ≠ 0) : Z p.1 = Z p.2 := by
  unfold condIID2 at hp
  split_ifs at hp with h
  · exact h.1
  · exact absurd rfl hp

/-- **Exact Conditional Entropy Doubling for `condIID2`** (derives `hcond_k` for `K = 2` directly
from the explicit conditional i.i.d. product construction, answering Check-In #46!):
`H((A, B) | Z(A)) = 2 * H(A | Z(A))`. -/
theorem condIID2_condEntropy_eq_two_mul {Ω γ : Type*} [DecidableEq Ω] [DecidableEq γ]
    (s : Finset Ω) (w : Ω → ℝ) (Z : Ω → γ) (hw : IsProbDist s w) :
    condEntropy (s ×ˢ s) (condIID2 s w Z) id (fun p => Z p.1) =
      2 * condEntropy s w id Z := by
  have hprod_img : (s ×ˢ s).image (fun p => Z p.1) ⊆ s.image Z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    exact Finset.mem_image_of_mem Z (Finset.mem_product.mp hab).1
  have himg_eq : ∀ z ∈ s.image Z, z ∉ (s ×ˢ s).image (fun p => Z p.1) →
      pushforward s w Z z = 0 := by
    intro z hz hnot
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    exfalso
    exact hnot (Finset.mem_image.mpr ⟨(a, a), Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩)
  have hZimg : (s ×ˢ s).image (fun p => Z p.1) = s.image Z := by
    ext z
    constructor
    · exact fun h => hprod_img h
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
      exact Finset.mem_image.mpr ⟨(a, a), Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩
  unfold condEntropy
  rw [hZimg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [condIID2_Z_marginal s w Z hw.1 z]
  set pz := pushforward s w Z z
  by_cases hpz : pz = 0
  · simp [hpz]
  · simp only [hpz, ↓reduceIte]
    have hpz_pos : 0 < pz := lt_of_le_of_ne (pushforward_nonneg hw.1 Z z) (Ne.symm hpz)
    set sz := s.filter (fun a => Z a = z)
    have hpd_sz : IsProbDist sz (fun a => w a / pz) := by
      refine ⟨fun a ha => div_nonneg (hw.1 a (Finset.mem_filter.mp ha).1) hpz_pos.le, ?_⟩
      rw [← Finset.sum_div]; exact div_self hpz
    have hprod_ent := entropy_prod_eq_add sz sz (fun a => w a / pz) (fun a => w a / pz)
      hpd_sz hpd_sz
    -- Match LHS inner sum to `entropy (sz ×ˢ sz) (fun p => (w p.1 / pz) * (w p.2 / pz))`
    have hLHS_inner : ∑ p ∈ (s ×ˢ s).image id,
        entTerm (pushforward (s ×ˢ s) (condIID2 s w Z) (fun p => (id p, Z p.1)) (p, z) / pz) =
        entropy (sz ×ˢ sz) (fun p => (w p.1 / pz) * (w p.2 / pz)) := by
      rw [Finset.image_id]
      unfold entropy
      have hsub : sz ×ˢ sz ⊆ s ×ˢ s :=
        Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        have hZa : Z p.1 = z := (Finset.mem_filter.mp h1).2
        have hZb : Z p.2 = z := (Finset.mem_filter.mp h2).2
        have hpf : pushforward (s ×ˢ s) (condIID2 s w Z) (fun x => (id x, Z x.1)) (p, z) =
            condIID2 s w Z p := by
          unfold pushforward
          have hf : (s ×ˢ s).filter (fun x => (id x, Z x.1) = (p, z)) = {p} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, id_eq]
            constructor
            · rintro ⟨_, rfl, _⟩; rfl
            · rintro rfl; exact ⟨hsub hp, rfl, hZa⟩
          rw [hf, Finset.sum_singleton]
        rw [hpf]
        congr 1
        unfold condIID2
        have hcond : Z p.1 = Z p.2 ∧ pushforward s w Z (Z p.1) ≠ 0 :=
          ⟨by rw [hZa, hZb], by rw [hZa]; exact hpz⟩
        rw [ite_eq_left hcond, hZa]
        change w p.1 * w p.2 / pz / pz = w p.1 / pz * (w p.2 / pz)
        ring
      · intro p hp hnot
        have hpf0 : pushforward (s ×ˢ s) (condIID2 s w Z) (fun x => (id x, Z x.1)) (p, z) = 0 := by
          unfold pushforward
          apply Finset.sum_eq_zero
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxs, hxeq⟩
          simp only [Prod.mk.injEq, id_eq] at hxeq
          rcases hxeq with ⟨rfl, hZx⟩
          unfold condIID2
          split_ifs with hc
          · exfalso
            apply hnot
            rcases Finset.mem_product.mp hxs with ⟨h1, h2⟩
            exact Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨h1, hZx⟩, Finset.mem_filter.mpr ⟨h2, hc.1.symm.trans hZx⟩⟩
          · rfl
        rw [hpf0, zero_div, entTerm_zero]
    -- Match RHS inner sum to `entropy sz (fun a => w a / pz)`
    have hRHS_inner : ∑ a ∈ s.image id,
        entTerm (pushforward s w (fun a => (id a, Z a)) (a, z) / pz) =
        entropy sz (fun a => w a / pz) := by
      rw [Finset.image_id]
      unfold entropy
      rw [← Finset.sum_subset (Finset.filter_subset (fun a => Z a = z) s)]
      · apply Finset.sum_congr rfl
        intro a ha
        have hZa : Z a = z := (Finset.mem_filter.mp ha).2
        have hpf : pushforward s w (fun x => (id x, Z x)) (a, z) = w a := by
          unfold pushforward
          have hf : s.filter (fun x => (id x, Z x) = (a, z)) = {a} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, id_eq]
            constructor
            · rintro ⟨_, rfl, _⟩; rfl
            · rintro rfl; exact ⟨(Finset.mem_filter.mp ha).1, rfl, hZa⟩
          rw [hf, Finset.sum_singleton]
        rw [hpf]
      · intro a ha hnot
        have hZa : Z a ≠ z := fun h => hnot (Finset.mem_filter.mpr ⟨ha, h⟩)
        have hpf0 : pushforward s w (fun x => (id x, Z x)) (a, z) = 0 := by
          unfold pushforward
          have hf : s.filter (fun x => (id x, Z x) = (a, z)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x _ hxeq
            simp only [Prod.mk.injEq, id_eq] at hxeq
            exact hZa (hxeq.1 ▸ hxeq.2)
          rw [hf, Finset.sum_empty]
        rw [hpf0, zero_div, entTerm_zero]
    rw [hLHS_inner, hRHS_inner, hprod_ent]
    ring

/-- **Yang–Zhang Eq. (2.2) — Conditional Inner Product Non-Negativity**:
For ANY `d : ℕ`, ANY vector function `v : Ω → Fin d → ℝ`, and ANY nonnegative `Z`-measurable
weight `J : γ → ℝ`, `E_{condIID2}[J(Z) * ⟨v(A), v(B)⟩] ≥ 0`! -/
theorem condIID2_inner_nonneg {Ω γ : Type*} [DecidableEq γ] {d : ℕ}
    (s : Finset Ω) (w : Ω → ℝ) (Z : Ω → γ) (hw : ∀ a ∈ s, 0 ≤ w a)
    (J : γ → ℝ) (hJ : ∀ z, 0 ≤ J z) (v : Ω → Fin d → ℝ) :
    0 ≤ ∑ p ∈ s ×ˢ s, condIID2 s w Z p * J (Z p.1) * ∑ r : Fin d, v p.1 r * v p.2 r := by
  -- Group by `z ∈ s.image Z`: each fiber is `J z / pz * ∑ r, (∑_{a : Z a = z} w a * v a r)^2 ≥ 0`!
  have hpart : ∑ p ∈ s ×ˢ s, condIID2 s w Z p * J (Z p.1) * ∑ r : Fin d, v p.1 r * v p.2 r =
      ∑ z ∈ s.image Z,
        if pushforward s w Z z = 0 then 0
        else (J z / pushforward s w Z z) *
          ∑ r : Fin d, (∑ a ∈ s.filter (fun a => Z a = z), w a * v a r) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Ω × Ω => Z p.1) (t := s.image Z)
      (fun p hp => Finset.mem_image_of_mem Z (Finset.mem_product.mp hp).1)]
    apply Finset.sum_congr rfl
    intro z _
    set pz := pushforward s w Z z
    set sz := s.filter (fun a => Z a = z)
    by_cases hpz : pz = 0
    · simp only [hpz, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro p hp
      have hZa : Z p.1 = z := (Finset.mem_filter.mp hp).2
      have h0 : condIID2 s w Z p = 0 := by simp [condIID2, hZa, pz, hpz]
      simp [h0]
    · simp only [hpz, ↓reduceIte]
      have hsub : sz ×ˢ sz ⊆ (s ×ˢ s).filter (fun p => Z p.1 = z) := by
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩,
           (Finset.mem_filter.mp h1).2⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_product]
        have hstep : ∀ a ∈ sz, ∀ b ∈ sz,
            condIID2 s w Z (a, b) * J (Z a) * ∑ r : Fin d, v a r * v b r =
            (J z / pz) * ∑ r : Fin d, (w a * v a r) * (w b * v b r) := by
          intro a ha b hb
          have hZa : Z a = z := (Finset.mem_filter.mp ha).2
          have hZb : Z b = z := (Finset.mem_filter.mp hb).2
          have hc : condIID2 s w Z (a, b) = w a * w b / pz := by
            unfold condIID2
            have hcond : Z a = Z b ∧ pushforward s w Z (Z a) ≠ 0 :=
              ⟨by rw [hZa, hZb], by rw [hZa]; exact hpz⟩
            rw [ite_eq_left hcond, hZa]
          rw [hc, hZa, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _; ring
        calc ∑ a ∈ sz, ∑ b ∈ sz, condIID2 s w Z (a, b) * J (Z a) * ∑ r : Fin d, v a r * v b r
            = ∑ a ∈ sz, ∑ b ∈ sz, (J z / pz) * ∑ r : Fin d, (w a * v a r) * (w b * v b r) :=
              Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hstep a ha b hb))
          _ = (J z / pz) * ∑ a ∈ sz, ∑ b ∈ sz, ∑ r : Fin d, (w a * v a r) * (w b * v b r) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum]
          _ = (J z / pz) * ∑ r : Fin d, ∑ a ∈ sz, ∑ b ∈ sz, (w a * v a r) * (w b * v b r) := by
              congr 1
              calc ∑ a ∈ sz, ∑ b ∈ sz, ∑ r : Fin d, (w a * v a r) * (w b * v b r)
                  = ∑ a ∈ sz, ∑ r : Fin d, ∑ b ∈ sz, (w a * v a r) * (w b * v b r) :=
                    Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
                _ = ∑ r : Fin d, ∑ a ∈ sz, ∑ b ∈ sz, (w a * v a r) * (w b * v b r) :=
                    Finset.sum_comm
          _ = (J z / pz) * ∑ r : Fin d, (∑ a ∈ sz, w a * v a r) ^ 2 := by
              congr 1; apply Finset.sum_congr rfl; intro r _
              rw [sq, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum]
      · intro p hp hnot
        have hZa : Z p.1 = z := (Finset.mem_filter.mp hp).2
        have h0 : condIID2 s w Z p = 0 := by
          unfold condIID2
          split_ifs with hc
          · exfalso; apply hnot
            rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨h1, h2⟩
            exact Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨h1, hZa⟩, Finset.mem_filter.mpr ⟨h2, hc.1.symm.trans hZa⟩⟩
          · rfl
        simp [h0]
  rw [hpart]
  apply Finset.sum_nonneg
  intro z _
  split_ifs with hpz
  · exact le_rfl
  · exact mul_nonneg (div_nonneg (hJ z) (pushforward_nonneg hw Z z))
      (Finset.sum_nonneg (fun r _ => sq_nonneg _))

/-- **Cauchy–Schwarz for `condIID2` (Yang–Zhang Lemma 4 Eq. 4.1)**:
For any `f : Ω → ℝ` and `J : γ → Bool`, with `PJ := ∑ a ∈ s, (if J (Z a) then w a else 0) > 0`:
`(∑ a ∈ s, if J (Z a) then w a * f a else 0) ^ 2 / PJ ≤
  ∑ p ∈ s ×ˢ s, condIID2 s w Z p * (if J (Z p.1) then f p.1 * f p.2 else 0)`. -/
theorem condIID2_scalar_sq_ge {Ω γ : Type*} [DecidableEq γ]
    (s : Finset Ω) (w : Ω → ℝ) (Z : Ω → γ) (hw : ∀ a ∈ s, 0 ≤ w a)
    (J : γ → Bool) (f : Ω → ℝ)
    (hPJ : 0 < ∑ a ∈ s, if J (Z a) then w a else 0) :
    (∑ a ∈ s, if J (Z a) then w a * f a else 0) ^ 2 /
        (∑ a ∈ s, if J (Z a) then w a else 0) ≤
      ∑ p ∈ s ×ˢ s, condIID2 s w Z p * (if J (Z p.1) then f p.1 * f p.2 else 0) := by
  set PJ := ∑ a ∈ s, if J (Z a) then w a else 0
  set MF := ∑ a ∈ s, if J (Z a) then w a * f a else 0
  set c := MF / PJ
  -- Apply `condIID2_inner_nonneg` to the centered 1D vector `v(a) = f(a) - c`!
  have hnn := condIID2_inner_nonneg (d := 1) s w Z hw
    (fun z => if J z then (1 : ℝ) else 0)
    (fun z => by split_ifs <;> norm_num)
    (fun a _ => f a - c)
  simp only [Fin.sum_univ_one] at hnn
  have hexp : ∑ p ∈ s ×ˢ s, condIID2 s w Z p * (if J (Z p.1) then (1 : ℝ) else 0) *
        ((f p.1 - c) * (f p.2 - c)) =
      (∑ p ∈ s ×ˢ s, condIID2 s w Z p * (if J (Z p.1) then f p.1 * f p.2 else 0)) -
      2 * c * MF + c ^ 2 * PJ := by
    have hsplit : ∀ p : Ω × Ω,
        condIID2 s w Z p * (if J (Z p.1) then (1 : ℝ) else 0) * ((f p.1 - c) * (f p.2 - c)) =
        condIID2 s w Z p * (if J (Z p.1) then f p.1 * f p.2 else 0) -
        c * (condIID2 s w Z p * (if J (Z p.1) then f p.1 else 0)) -
        c * (condIID2 s w Z p * (if J (Z p.1) then f p.2 else 0)) +
        c ^ 2 * (condIID2 s w Z p * (if J (Z p.1) then (1 : ℝ) else 0)) := by
      intro p; by_cases h : J (Z p.1) <;> simp [h] <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ p ∈ s ×ˢ s, condIID2 s w Z p * (if J (Z p.1) then f p.1 else 0) = MF := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro a ha
      dsimp only
      by_cases h : J (Z a) = true
      · simp only [h, ↓reduceIte]
        rw [← Finset.sum_mul, condIID2_sum_snd s w Z hw a ha]
      · simp [h]
    have h2 : ∑ p ∈ s ×ˢ s, condIID2 s w Z p * (if J (Z p.1) then f p.2 else 0) = MF := by
      rw [Finset.sum_product_right]
      apply Finset.sum_congr rfl; intro b hb
      dsimp only
      have hZswap : ∀ a ∈ s,
          condIID2 s w Z (a, b) * (if J (Z a) then f b else 0) =
          condIID2 s w Z (a, b) * (if J (Z b) then f b else 0) := by
        intro a _
        by_cases hc : condIID2 s w Z (a, b) = 0
        · simp [hc]
        · rw [condIID2_Z_eq_of_ne_zero hc]
      rw [Finset.sum_congr rfl hZswap]
      by_cases h : J (Z b) = true
      · simp only [h, ↓reduceIte]
        rw [← Finset.sum_mul, condIID2_sum_fst s w Z hw b hb]
      · simp [h]
    have h3 : ∑ p ∈ s ×ˢ s, condIID2 s w Z p * (if J (Z p.1) then (1 : ℝ) else 0) = PJ := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro a ha
      dsimp only
      by_cases h : J (Z a) = true
      · simp only [h, ↓reduceIte, mul_one, condIID2_sum_snd s w Z hw a ha]
      · simp [h]
    rw [h1, h2, h3]; ring
  rw [hexp] at hnn
  have hval : 2 * c * MF - c ^ 2 * PJ = MF ^ 2 / PJ := by
    simp only [c]; field_simp [hPJ.ne']; ring
  linarith

/-! ### Section 3: Iterated Coordinate Chain Rule for Tuples of `Finset (Fin n)` -/

/-- A 5-tuple of subsets of `Fin n`, representing `(A₁, A₂, B₁, B₂, G)`. -/
abbrev Tuple5 (n : ℕ) :=
  Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × Finset (Fin n)

local instance instDecEqTuple5 {n : ℕ} : DecidableEq (Tuple5 n) := inferInstance

/-- Prefix of all 5 subsets strictly before coordinate `k`. -/
def tuple5Prefix {n : ℕ} (k : ℕ) (x : Tuple5 n) : Tuple5 n :=
  (finPrefix k x.1, finPrefix k x.2.1, finPrefix k x.2.2.1, finPrefix k x.2.2.2.1,
    finPrefix k x.2.2.2.2)

/-- Bit 5-tuple at coordinate `k` of `(A₁, A₂, B₁, B₂, G)`. -/
def tuple5Bit {n : ℕ} (k : Fin n) (x : Tuple5 n) : Bool × Bool × Bool × Bool × Bool :=
  (decide (k ∈ x.1), decide (k ∈ x.2.1), decide (k ∈ x.2.2.1), decide (k ∈ x.2.2.2.1),
    decide (k ∈ x.2.2.2.2))

lemma finPrefix_succ_eq {n : ℕ} {k : Fin n} (A : Finset (Fin n)) :
    finPrefix (k.val + 1) A =
      if decide (k ∈ A) then insert k (finPrefix k.val A) else finPrefix k.val A := by
  ext j
  by_cases hj : j = k
  · subst hj
    by_cases hmem : j ∈ A <;> simp [finPrefix, hmem]
  · have hlt : j.val < k.val + 1 ↔ j.val < k.val := by
      have hne : j.val ≠ k.val := fun h => hj (Fin.ext h)
      omega
    by_cases hmem : k ∈ A <;>
      simp only [finPrefix, Finset.mem_filter, Finset.mem_insert, hj, false_or, hlt, hmem,
        decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- **Iterated Chain Rule for 5-Tuples of `Finset (Fin n)`**:
`H(A₁, A₂, B₁, B₂, G) = ∑ k : Fin n, H(tuple5Bit k | tuple5Prefix k)`. -/
theorem rvEntropy_tuple5_eq_sum_condEntropy {n : ℕ} {Ω : Type*}
    (s : Finset Ω) (w : Ω → ℝ) (hw : IsProbDist s w) (X : Ω → Tuple5 n) :
    rvEntropy s w X =
      ∑ k : Fin n, condEntropy s w (fun ω => tuple5Bit k (X ω)) (fun ω => tuple5Prefix k.val (X ω)) := by
  have hind : ∀ m : ℕ, m ≤ n →
      rvEntropy s w (fun ω => tuple5Prefix m (X ω)) =
        ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j.val < m),
          condEntropy s w (fun ω => tuple5Bit k (X ω)) (fun ω => tuple5Prefix k.val (X ω)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hfilt : (Finset.univ : Finset (Fin n)).filter (fun j => j.val < 0) = ∅ := by
        ext j; simp
      rw [hfilt, Finset.sum_empty]
      have hconst : ∀ ω, tuple5Prefix 0 (X ω) = (∅, ∅, ∅, ∅, ∅) := by
        intro ω
        have h0 : ∀ A : Finset (Fin n), finPrefix 0 A = ∅ := fun A => by ext j; simp [finPrefix]
        simp [tuple5Prefix, h0]
      have hsub : s.image (fun ω => tuple5Prefix 0 (X ω)) ⊆ {(∅, ∅, ∅, ∅, ∅)} := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨ω, _, rfl⟩
        simp [hconst]
      rw [rvEntropy_eq_of_subset s {(∅, ∅, ∅, ∅, ∅)} w _ hsub]
      unfold entropy
      rw [Finset.sum_singleton]
      have hpf : pushforward s w (fun ω => tuple5Prefix 0 (X ω)) (∅, ∅, ∅, ∅, ∅) = 1 := by
        unfold pushforward
        have hf : s.filter (fun ω => tuple5Prefix 0 (X ω) = (∅, ∅, ∅, ∅, ∅)) = s := by
          ext ω; simp [hconst]
        rw [hf, hw.2]
      rw [hpf, entTerm_one]
    | succ m ih =>
      intro hm
      let km : Fin n := ⟨m, hm⟩
      have hfilt : (Finset.univ : Finset (Fin n)).filter (fun j => j.val < m + 1) =
          insert km ((Finset.univ : Finset (Fin n)).filter (fun j => j.val < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, km]; omega
      have hnotmem : km ∉ (Finset.univ : Finset (Fin n)).filter (fun j => j.val < m) := by
        simp [km]
      rw [hfilt, Finset.sum_insert hnotmem, ← ih (Nat.le_of_succ_le hm)]
      have hpair := rvEntropy_pair_eq_add_condEntropy s w (fun ω => tuple5Bit km (X ω))
        (fun ω => tuple5Prefix km.val (X ω)) hw
      have hkm : (fun ω => tuple5Prefix km.val (X ω)) = (fun ω => tuple5Prefix m (X ω)) := rfl
      rw [hkm] at hpair ⊢
      rw [add_comm (condEntropy s w _ _), ← hpair]
      change rvEntropy s w (fun ω => tuple5Prefix (m + 1) (X ω)) =
        rvEntropy s w (fun ω => (tuple5Bit km (X ω), tuple5Prefix m (X ω)))
      -- Bijection between `(tuple5Bit km x, tuple5Prefix m x)` and `tuple5Prefix (m+1) x`!
      let rec5 : (Bool × Bool × Bool × Bool × Bool) × Tuple5 n → Tuple5 n := fun ⟨b, p⟩ =>
        (if b.1 then insert km p.1 else p.1,
         if b.2.1 then insert km p.2.1 else p.2.1,
         if b.2.2.1 then insert km p.2.2.1 else p.2.2.1,
         if b.2.2.2.1 then insert km p.2.2.2.1 else p.2.2.2.1,
         if b.2.2.2.2 then insert km p.2.2.2.2 else p.2.2.2.2)
      let dec5 : Tuple5 n → (Bool × Bool × Bool × Bool × Bool) × Tuple5 n := fun x =>
        (tuple5Bit km x, tuple5Prefix m x)
      have hcomp : (fun ω => tuple5Prefix (m + 1) (X ω)) =
          rec5 ∘ (fun ω => (tuple5Bit km (X ω), tuple5Prefix km.val (X ω))) := by
        funext ω
        simp only [Function.comp_apply, rec5, tuple5Prefix, tuple5Bit, km]
        refine Prod.ext (finPrefix_succ_eq (k := km) _) (Prod.ext (finPrefix_succ_eq (k := km) _)
          (Prod.ext (finPrefix_succ_eq (k := km) _) (Prod.ext (finPrefix_succ_eq (k := km) _)
            (finPrefix_succ_eq (k := km) _))))
      have hdec_rec : ∀ ω, dec5 (tuple5Prefix (m + 1) (X ω)) =
          (tuple5Bit km (X ω), tuple5Prefix km.val (X ω)) := by
        intro ω
        have hbit : ∀ A : Finset (Fin n), decide (km ∈ finPrefix (m + 1) A) = decide (km ∈ A) := by
          intro A; simp [finPrefix, km]
        have hpref : ∀ A : Finset (Fin n), finPrefix m (finPrefix (m + 1) A) = finPrefix m A := by
          intro A; ext j; simp only [finPrefix, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hA, _⟩, hjm⟩; exact ⟨hA, hjm⟩
          · rintro ⟨hA, hjm⟩; exact ⟨⟨hA, by omega⟩, hjm⟩
        simp only [dec5, tuple5Bit, tuple5Prefix, km, hbit, hpref]
      -- `rvEntropy` is equal because `rec5` is injective on the image (left inverse `dec5`)!
      have hcongr : rvEntropy s w (fun ω => (tuple5Bit km (X ω), tuple5Prefix km.val (X ω))) =
          rvEntropy s w (dec5 ∘ (fun ω => tuple5Prefix (m + 1) (X ω))) := by
        congr 1; funext ω; exact (hdec_rec ω).symm
      rw [hcongr]
      -- Direct equality of pushforwards via `hdec_rec` and `hcomp`
      unfold rvEntropy entropy
      rw [← Finset.image_image]
      have hinj_on : Set.InjOn dec5 ↑(s.image (fun ω => tuple5Prefix (m + 1) (X ω))) := by
        intro y₁ hy₁ y₂ hy₂ hEq
        rcases Finset.mem_image.mp hy₁ with ⟨ω₁, _, rfl⟩
        rcases Finset.mem_image.mp hy₂ with ⟨ω₂, _, rfl⟩
        have h1 := congrArg rec5 hEq
        rw [hdec_rec ω₁, hdec_rec ω₂] at h1
        have hc1 := congrFun hcomp ω₁
        have hc2 := congrFun hcomp ω₂
        simp only [Function.comp_apply] at hc1 hc2
        rw [hc1, hc2, h1]
      rw [Finset.sum_image hinj_on]
      apply Finset.sum_congr rfl
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨ω₀, _, rfl⟩
      congr 1
      unfold pushforward
      congr 1
      ext ω
      simp only [Finset.mem_filter, Function.comp_apply]
      constructor
      · rintro ⟨hω, hEq⟩
        exact ⟨hω, congrArg dec5 hEq⟩
      · rintro ⟨hω, hEq⟩
        exact ⟨hω, hinj_on (Finset.mem_image_of_mem _ hω) hy hEq⟩
  have hn := hind n le_rfl
  have hall : (Finset.univ : Finset (Fin n)).filter (fun j => j.val < n) = Finset.univ := by
    ext j; simp
  rw [hall] at hn
  have hfull : (fun ω => tuple5Prefix n (X ω)) = X := by
    funext ω
    have hfin : ∀ A : Finset (Fin n), finPrefix n A = A := fun A => by
      ext j; simp [finPrefix]
    rcases X ω with ⟨a, b, c, d, e⟩
    simp [tuple5Prefix, hfin]
  rw [hfull] at hn
  exact hn

/-! ### Section 4: Per-Coordinate Label-Word Space & Yang–Zhang Lemma 2 (Eq. 2.1) -/

/-- State of two sets `(X, Y)` at coordinate `k` when `k ∈ X ∪ Y`:
- `0`: `k ∉ X, k ∈ Y` (Yang–Zhang state 1: absence bits `(1, 0)`)
- `1`: `k ∈ X, k ∉ Y` (Yang–Zhang state 2: absence bits `(0, 1)`)
- `2`: `k ∈ X, k ∈ Y` (Yang–Zhang state 3: absence bits `(0, 0)`)
(When `k ∉ X ∪ Y`, dummy value `2` — never evaluated under `k ∈ X ∪ Y`.) -/
def pairState {n : ℕ} (k : Fin n) (X Y : Finset (Fin n)) : Fin 3 :=
  if k ∉ X then 0 else if k ∉ Y then 1 else 2

/-- Map a pair of states `(a, b) ∈ Fin 3 × Fin 3` to Yang–Zhang's 5 output classes:
`0:(0,0), 1:(0,1), 2:(1,0), 3:(1,1), 4:(any state = 2)`. -/
def stateClass (a b : Fin 3) : Fin 5 :=
  if a = 0 ∧ b = 0 then 0
  else if a = 0 ∧ b = 1 then 1
  else if a = 1 ∧ b = 0 then 2
  else if a = 1 ∧ b = 1 then 3
  else 4

/-- A valid Yang–Zhang label rule on `Fin n` with per-coordinate binary label weights `lam k g`
and history-dependent reference distributions `R k g h₁ h₂ : Fin 3 → ℝ`. -/
structure LabelRule (n : ℕ) where
  lam : Fin n → Bool → ℝ
  hlam_pos : ∀ k g, 0 < lam k g
  hlam_sum : ∀ k, lam k false + lam k true = 1
  R : Fin n → Bool → Finset (Fin n) → Finset (Fin n) → Fin 3 → ℝ
  hR_nn : ∀ k g h₁ h₂ d, 0 ≤ R k g h₁ h₂ d
  hR_sum : ∀ k g h₁ h₂, ∑ d : Fin 3, R k g h₁ h₂ d = 1

/-- Mixture reference distribution `R_mix(k, h₁, h₂, d) = ∑_g lam(k, g) * R(k, g, h₁, h₂, d)`. -/
noncomputable def LabelRule.Rmix {n : ℕ} (L : LabelRule n)
    (k : Fin n) (h₁ h₂ : Finset (Fin n)) (d : Fin 3) : ℝ :=
  L.lam k false * L.R k false h₁ h₂ d + L.lam k true * L.R k true h₁ h₂ d

lemma LabelRule.Rmix_nn {n : ℕ} (L : LabelRule n) (k : Fin n) (h₁ h₂ : Finset (Fin n)) (d : Fin 3) :
    0 ≤ L.Rmix k h₁ h₂ d :=
  add_nonneg (mul_nonneg (L.hlam_pos k false).le (L.hR_nn k false h₁ h₂ d))
    (mul_nonneg (L.hlam_pos k true).le (L.hR_nn k true h₁ h₂ d))

/-- Reference 5-class law `ρ` for two pair histories `(hA₁, hA₂)` and `(hB₁, hB₂)` at coordinate `k`. -/
noncomputable def LabelRule.rho5 {n : ℕ} (L : LabelRule n) (k : Fin n)
    (hA₁ hA₂ hB₁ hB₂ : Finset (Fin n)) : Fin 5 → ℝ :=
  fun c =>
    match c with
    | ⟨0, _⟩ => L.lam k false * L.R k false hA₁ hA₂ 0 * L.R k false hB₁ hB₂ 0 +
                L.lam k true  * L.R k true  hA₁ hA₂ 0 * L.R k true  hB₁ hB₂ 0
    | ⟨1, _⟩ => L.lam k false * L.R k false hA₁ hA₂ 0 * L.R k false hB₁ hB₂ 1 +
                L.lam k true  * L.R k true  hA₁ hA₂ 0 * L.R k true  hB₁ hB₂ 1
    | ⟨2, _⟩ => L.lam k false * L.R k false hA₁ hA₂ 1 * L.R k false hB₁ hB₂ 0 +
                L.lam k true  * L.R k true  hA₁ hA₂ 1 * L.R k true  hB₁ hB₂ 0
    | ⟨3, _⟩ => L.lam k false * L.R k false hA₁ hA₂ 1 * L.R k false hB₁ hB₂ 1 +
                L.lam k true  * L.R k true  hA₁ hA₂ 1 * L.R k true  hB₁ hB₂ 1
    | ⟨4, _⟩ => 1 - (
                (L.lam k false * L.R k false hA₁ hA₂ 0 * L.R k false hB₁ hB₂ 0 +
                 L.lam k true  * L.R k true  hA₁ hA₂ 0 * L.R k true  hB₁ hB₂ 0) +
                (L.lam k false * L.R k false hA₁ hA₂ 0 * L.R k false hB₁ hB₂ 1 +
                 L.lam k true  * L.R k true  hA₁ hA₂ 0 * L.R k true  hB₁ hB₂ 1) +
                (L.lam k false * L.R k false hA₁ hA₂ 1 * L.R k false hB₁ hB₂ 0 +
                 L.lam k true  * L.R k true  hA₁ hA₂ 1 * L.R k true  hB₁ hB₂ 0) +
                (L.lam k false * L.R k false hA₁ hA₂ 1 * L.R k false hB₁ hB₂ 1 +
                 L.lam k true  * L.R k true  hA₁ hA₂ 1 * L.R k true  hB₁ hB₂ 1))

/-- Reference joint distribution `ν₀(a, b, g) = lam(k, g) * R(k, g, hA, a) * R(k, g, hB, b)`. -/
noncomputable def LabelRule.nu0 {n : ℕ} (L : LabelRule n) (k : Fin n)
    (hA₁ hA₂ hB₁ hB₂ : Finset (Fin n)) (x : Fin 3 × Fin 3 × Bool) : ℝ :=
  L.lam k x.2.2 * L.R k x.2.2 hA₁ hA₂ x.1 * L.R k x.2.2 hB₁ hB₂ x.2.1

lemma LabelRule.nu0_nn {n : ℕ} (L : LabelRule n) (k : Fin n)
    (hA₁ hA₂ hB₁ hB₂ : Finset (Fin n)) (x : Fin 3 × Fin 3 × Bool) :
    0 ≤ L.nu0 k hA₁ hA₂ hB₁ hB₂ x :=
  mul_nonneg (mul_nonneg (L.hlam_pos k x.2.2).le (L.hR_nn k x.2.2 hA₁ hA₂ x.1))
    (L.hR_nn k x.2.2 hB₁ hB₂ x.2.1)

lemma LabelRule.pushforward_nu0_eq_rho5 {n : ℕ} (L : LabelRule n) (k : Fin n)
    (hA₁ hA₂ hB₁ hB₂ : Finset (Fin n)) (c : Fin 5) :
    pushforward (Finset.univ : Finset (Fin 3 × Fin 3 × Bool))
      (L.nu0 k hA₁ hA₂ hB₁ hB₂) (fun x => stateClass x.1 x.2.1) c =
    L.rho5 k hA₁ hA₂ hB₁ hB₂ c := by
  have hsum_all : ∑ x : Fin 3 × Fin 3 × Bool, L.nu0 k hA₁ hA₂ hB₁ hB₂ x = 1 := by
    unfold LabelRule.nu0
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin 3, ∑ b : Fin 3, ∑ g : Bool,
        L.lam k g * L.R k g hA₁ hA₂ a * L.R k g hB₁ hB₂ b =
        ∑ g : Bool, L.lam k g * L.R k g hA₁ hA₂ a := by
      intro a
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro g _
      rw [← Finset.mul_sum, L.hR_sum k g hB₁ hB₂, mul_one]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have h2 : ∑ g : Bool, ∑ a : Fin 3, L.lam k g * L.R k g hA₁ hA₂ a =
        ∑ g : Bool, L.lam k g := by
      apply Finset.sum_congr rfl; intro g _
      rw [← Finset.mul_sum, L.hR_sum k g hA₁ hA₂, mul_one]
    rw [h2, Fintype.sum_bool, add_comm, L.hlam_sum k]
  -- Evaluate each of the 5 classes explicitly
  have h0 : pushforward Finset.univ (L.nu0 k hA₁ hA₂ hB₁ hB₂) (fun x => stateClass x.1 x.2.1) 0 =
      L.rho5 k hA₁ hA₂ hB₁ hB₂ 0 := by
    unfold pushforward
    have hf : (Finset.univ : Finset (Fin 3 × Fin 3 × Bool)).filter
        (fun x => stateClass x.1 x.2.1 = 0) = {(0, 0, false), (0, 0, true)} := by decide
    rw [hf, Finset.sum_pair (by decide)]; rfl
  have h1 : pushforward Finset.univ (L.nu0 k hA₁ hA₂ hB₁ hB₂) (fun x => stateClass x.1 x.2.1) 1 =
      L.rho5 k hA₁ hA₂ hB₁ hB₂ 1 := by
    unfold pushforward
    have hf : (Finset.univ : Finset (Fin 3 × Fin 3 × Bool)).filter
        (fun x => stateClass x.1 x.2.1 = 1) = {(0, 1, false), (0, 1, true)} := by decide
    rw [hf, Finset.sum_pair (by decide)]; rfl
  have h2 : pushforward Finset.univ (L.nu0 k hA₁ hA₂ hB₁ hB₂) (fun x => stateClass x.1 x.2.1) 2 =
      L.rho5 k hA₁ hA₂ hB₁ hB₂ 2 := by
    unfold pushforward
    have hf : (Finset.univ : Finset (Fin 3 × Fin 3 × Bool)).filter
        (fun x => stateClass x.1 x.2.1 = 2) = {(1, 0, false), (1, 0, true)} := by decide
    rw [hf, Finset.sum_pair (by decide)]; rfl
  have h3 : pushforward Finset.univ (L.nu0 k hA₁ hA₂ hB₁ hB₂) (fun x => stateClass x.1 x.2.1) 3 =
      L.rho5 k hA₁ hA₂ hB₁ hB₂ 3 := by
    unfold pushforward
    have hf : (Finset.univ : Finset (Fin 3 × Fin 3 × Bool)).filter
        (fun x => stateClass x.1 x.2.1 = 3) = {(1, 1, false), (1, 1, true)} := by decide
    rw [hf, Finset.sum_pair (by decide)]; rfl
  have hsum5 : ∑ j : Fin 5, pushforward Finset.univ (L.nu0 k hA₁ hA₂ hB₁ hB₂)
      (fun x => stateClass x.1 x.2.1) j = 1 := by
    have hpd := sum_pushforward_mul (Finset.univ : Finset (Fin 3 × Fin 3 × Bool))
      (Finset.univ : Finset (Fin 5)) (L.nu0 k hA₁ hA₂ hB₁ hB₂)
      (fun x => stateClass x.1 x.2.1) (fun _ => 1) (fun _ _ _ => Finset.mem_univ _)
    simpa [mul_one, hsum_all] using hpd
  fin_cases c
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · rw [Fin.sum_univ_five, h0, h1, h2, h3] at hsum5
    change pushforward Finset.univ (L.nu0 k hA₁ hA₂ hB₁ hB₂) (fun x => stateClass x.1 x.2.1) 4 =
      1 - (L.rho5 k hA₁ hA₂ hB₁ hB₂ 0 + L.rho5 k hA₁ hA₂ hB₁ hB₂ 1 +
           L.rho5 k hA₁ hA₂ hB₁ hB₂ 2 + L.rho5 k hA₁ hA₂ hB₁ hB₂ 3)
    linarith

/-- Per-coordinate conditional probability of label bit `g` given `(X, Y)`:
- If `k ∉ X ∪ Y`, dummy label `false` with probability `1`.
- If `k ∈ X ∪ Y` with state `d = pairState k X Y`, `lam(k, g) * R(k, g, X_{<k}, Y_{<k}, d) / Rmix(...)`
  (falling back to `lam(k, g)` if `Rmix = 0`, which never happens on support under admissibility). -/
noncomputable def LabelRule.bitProb {n : ℕ} (L : LabelRule n) (k : Fin n)
    (X Y : Finset (Fin n)) (g : Bool) : ℝ :=
  if k ∈ X ∪ Y then
    let d := pairState k X Y
    let rm := L.Rmix k (finPrefix k.val X) (finPrefix k.val Y) d
    if rm = 0 then L.lam k g
    else L.lam k g * L.R k g (finPrefix k.val X) (finPrefix k.val Y) d / rm
  else
    if g = false then 1 else 0

lemma LabelRule.bitProb_nn {n : ℕ} (L : LabelRule n) (k : Fin n) (X Y : Finset (Fin n)) (g : Bool) :
    0 ≤ L.bitProb k X Y g := by
  unfold LabelRule.bitProb
  by_cases hmem : k ∈ X ∪ Y
  · simp only [hmem, ↓reduceIte]
    split_ifs
    · exact (L.hlam_pos k g).le
    · exact div_nonneg (mul_nonneg (L.hlam_pos k g).le (L.hR_nn k g _ _ _)) (L.Rmix_nn k _ _ _)
  · simp only [hmem, ↓reduceIte]
    split_ifs <;> norm_num

lemma LabelRule.bitProb_sum {n : ℕ} (L : LabelRule n) (k : Fin n) (X Y : Finset (Fin n)) :
    L.bitProb k X Y false + L.bitProb k X Y true = 1 := by
  unfold LabelRule.bitProb
  by_cases hmem : k ∈ X ∪ Y
  · simp only [hmem, ↓reduceIte]
    by_cases hrm : L.Rmix k (finPrefix k.val X) (finPrefix k.val Y) (pairState k X Y) = 0
    · simp only [hrm, ↓reduceIte]; exact L.hlam_sum k
    · simp only [hrm, ↓reduceIte]; rw [← add_div]; exact div_self hrm
  · simp [hmem]

/-- Product over all `k : Fin n` of `L.bitProb k X Y (decide (k ∈ G))`:
conditional distribution of label word `G : Finset (Fin n)` given `(X, Y)`. -/
noncomputable def LabelRule.wordProb {n : ℕ} (L : LabelRule n) (X Y G : Finset (Fin n)) : ℝ :=
  ∏ k : Fin n, L.bitProb k X Y (decide (k ∈ G))

lemma LabelRule.wordProb_nn {n : ℕ} (L : LabelRule n) (X Y G : Finset (Fin n)) :
    0 ≤ L.wordProb X Y G :=
  Finset.prod_nonneg (fun k _ => L.bitProb_nn k X Y _)

/-- Summing `wordProb X Y G` over all `G : Finset (Fin n)` equals `1`! -/
lemma LabelRule.wordProb_sum {n : ℕ} (L : LabelRule n) (X Y : Finset (Fin n)) :
    ∑ G : Finset (Fin n), L.wordProb X Y G = 1 := by
  -- Biject `Finset (Fin n)` with `Fin n → Bool` via indicator
  let e : Finset (Fin n) ≃ (Fin n → Bool) :=
    { toFun := fun G k => decide (k ∈ G)
      invFun := fun f => Finset.univ.filter (fun k => f k = true)
      left_inv := fun G => by ext k; simp
      right_inv := fun f => by funext k; cases h : f k <;> simp [h] }
  calc ∑ G : Finset (Fin n), L.wordProb X Y G
      = ∑ f : Fin n → Bool, ∏ k : Fin n, L.bitProb k X Y (f k) := by
        exact Fintype.sum_equiv e _ _ (fun G => rfl)
    _ = ∏ k : Fin n, ∑ g : Bool, L.bitProb k X Y g := (Fintype.prod_sum _).symm
    _ = ∏ k : Fin n, (1 : ℝ) := by
        apply Finset.prod_congr rfl; intro k _
        rw [Fintype.sum_bool, add_comm, L.bitProb_sum]
    _ = 1 := Finset.prod_const_one

/-- Product marginal identity: summing `wordProb X Y G` over all `G` with fixed `k`-th bit `g`
equals `L.bitProb k X Y g`! -/
lemma LabelRule.wordProb_sum_bit {n : ℕ} (L : LabelRule n) (X Y : Finset (Fin n))
    (k : Fin n) (g : Bool) :
    ∑ G ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun G => decide (k ∈ G) = g),
      L.wordProb X Y G = L.bitProb k X Y g := by
  let e : Finset (Fin n) ≃ (Fin n → Bool) :=
    { toFun := fun G j => decide (j ∈ G)
      invFun := fun f => Finset.univ.filter (fun j => f j = true)
      left_inv := fun G => by ext j; simp
      right_inv := fun f => by funext j; cases h : f j <;> simp [h] }
  let S : Finset (Fin n → Bool) := Finset.univ.filter (fun f => f k = g)
  have h1 : ∑ G ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun G => decide (k ∈ G) = g),
        L.wordProb X Y G = ∑ f ∈ S, ∏ j : Fin n, L.bitProb j X Y (f j) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Fintype.sum_equiv e _ _ (fun G => by simp [e, LabelRule.wordProb])
  rw [h1]
  -- Factor `j = k` out of `∏ j` and sum over all remaining coordinates `j ≠ k`
  have h2 : ∑ f ∈ S, ∏ j : Fin n, L.bitProb j X Y (f j) =
      L.bitProb k X Y g * ∑ f ∈ S, ∏ j ∈ Finset.univ.erase k, L.bitProb j X Y (f j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f hf
    have hfk : f k = g := (Finset.mem_filter.mp hf).2
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hfk]
  -- Replace the sum over `S` by the full product over `j ≠ k` of `∑ b, bitProb j X Y b = 1`
  have h3 : ∑ f ∈ S, ∏ j ∈ Finset.univ.erase k, L.bitProb j X Y (f j) = 1 := by
    let F : Fin n → Bool → ℝ := fun j b =>
      if j = k then (if b = g then 1 else 0) else L.bitProb j X Y b
    have hF : ∑ f : Fin n → Bool, ∏ j : Fin n, F j (f j) =
        ∑ f ∈ S, ∏ j ∈ Finset.univ.erase k, L.bitProb j X Y (f j) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro f _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [F, ↓reduceIte]
      split_ifs with hfk
      · rw [one_mul]
        apply Finset.prod_congr rfl; intro j hj
        simp [Finset.ne_of_mem_erase hj]
      · simp
    rw [← hF, ← Fintype.prod_sum]
    apply Finset.prod_eq_one
    intro j _
    by_cases hjk : j = k
    · subst hjk; simp [F]
    · simp only [F, hjk, ↓reduceIte, Fintype.sum_bool, add_comm, L.bitProb_sum]
  rw [h2, h3, mul_one]

/-- Joint space `Ω_XYG = (F ×ˢ F) ×ˢ Finset.univ` (all `(X, Y, G)` with `X, Y ∈ F`). -/
abbrev SpaceXYG (n : ℕ) := Finset (Fin n) × Finset (Fin n) × Finset (Fin n)

local instance instDecEqSpaceXYG {n : ℕ} : DecidableEq (SpaceXYG n) := inferInstance

/-- Support finset for `(X, Y, G)` with `X, Y ∈ F` and arbitrary `G : Finset (Fin n)`. -/
def suppXYG {n : ℕ} (F : Finset (Finset (Fin n))) : Finset (SpaceXYG n) :=
  F ×ˢ (F ×ˢ (Finset.univ : Finset (Finset (Fin n))))

/-- Joint probability distribution `μ(X, Y, G) = P(X) * P(Y) * wordProb X Y G`. -/
noncomputable def jointXYG {n : ℕ} (P : Finset (Fin n) → ℝ) (L : LabelRule n)
    (ω : SpaceXYG n) : ℝ :=
  P ω.1 * P ω.2.1 * L.wordProb ω.1 ω.2.1 ω.2.2

theorem isProbDist_jointXYG {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (L : LabelRule n) :
    IsProbDist (suppXYG F) (jointXYG P L) := by
  refine ⟨fun ω hω => ?_, ?_⟩
  · rcases Finset.mem_product.mp hω with ⟨hX, hYG⟩
    rcases Finset.mem_product.mp hYG with ⟨hY, _⟩
    exact mul_nonneg (mul_nonneg (hP.1 ω.1 hX) (hP.1 ω.2.1 hY)) (L.wordProb_nn _ _ _)
  · unfold suppXYG jointXYG
    rw [Finset.sum_product]
    have h1 : ∀ X ∈ F, ∑ p ∈ F ×ˢ (Finset.univ : Finset (Finset (Fin n))),
        P X * P p.1 * L.wordProb X p.1 p.2 = P X := by
      intro X _
      rw [Finset.sum_product]
      calc ∑ Y ∈ F, ∑ G : Finset (Fin n), P X * P Y * L.wordProb X Y G
          = ∑ Y ∈ F, (P X * P Y) * ∑ G : Finset (Fin n), L.wordProb X Y G := by
            apply Finset.sum_congr rfl; intro Y _; rw [← Finset.mul_sum]
        _ = ∑ Y ∈ F, P X * P Y := by
            apply Finset.sum_congr rfl; intro Y _; rw [L.wordProb_sum, mul_one]
        _ = P X * ∑ Y ∈ F, P Y := (Finset.mul_sum F P (P X)).symm
        _ = P X := by rw [hP.2, mul_one]
    rw [Finset.sum_congr rfl h1, hP.2]

/-- Conditioning map `ZG(X, Y, G) = (X ∪ Y, G)`. -/
def mapZG {n : ℕ} (ω : SpaceXYG n) : Finset (Fin n) × Finset (Fin n) :=
  (ω.1 ∪ ω.2.1, ω.2.2)

/-- Resampled 4-set + label-word space `Ω_res = suppXYG F ×ˢ suppXYG F` with `condIID2`! -/
noncomputable def resampledDist {n : ℕ} (F : Finset (Finset (Fin n)))
    (P : Finset (Fin n) → ℝ) (L : LabelRule n) :
    SpaceXYG n × SpaceXYG n → ℝ :=
  condIID2 (suppXYG F) (jointXYG P L) mapZG

lemma isProbDist_resampledDist {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (L : LabelRule n) :
    IsProbDist (suppXYG F ×ˢ suppXYG F) (resampledDist F P L) :=
  isProbDist_condIID2 (suppXYG F) (jointXYG P L) mapZG (isProbDist_jointXYG F P hP L)

/-- Extract the 5-tuple `(A₁, A₂, B₁, B₂, G)` from a resampled pair `(ωA, ωB)`. -/
def toTuple5 {n : ℕ} (p : SpaceXYG n × SpaceXYG n) : Tuple5 n :=
  (p.1.1, p.1.2.1, p.2.1, p.2.2.1, p.1.2.2)

/-- Admissibility of a label rule `L` with respect to `(F, P)`: whenever `(X, Y)` has positive
probability and `k ∈ X ∪ Y`, `Rmix(k, X_{<k}, Y_{<k}, pairState k X Y) > 0`! -/
def LabelRule.Admissible {n : ℕ} (L : LabelRule n)
    (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ F, 0 < P X → 0 < P Y → ∀ k : Fin n, k ∈ X ∪ Y →
    0 < L.Rmix k (finPrefix k.val X) (finPrefix k.val Y) (pairState k X Y)

/-- Exact conditional entropy `H(G | X, Y)` under `jointXYG`:
`H(G | X, Y) = ∑ k : Fin n, ∑ ω ∈ suppXYG F, jointXYG P L ω * (if k ∈ ω.1 ∪ ω.2.1 then -log(bitProb k ω.1 ω.2.1 (k ∈ ω.2.2)) else 0)`. -/
lemma condEntropy_G_given_XY {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (_hP : IsProbDist F P) (L : LabelRule n) :
    condEntropy (suppXYG F) (jointXYG P L) (fun ω => ω.2.2) (fun ω => (ω.1, ω.2.1)) =
      ∑ k : Fin n, ∑ X ∈ F, ∑ Y ∈ F, P X * P Y *
        (∑ g : Bool, entTerm (L.bitProb k X Y g)) := by
  -- Compute directly fiber-by-fiber over `(X, Y)`!
  have hXY_img : (suppXYG F).image (fun ω => (ω.1, ω.2.1)) = F ×ˢ F := by
    ext ⟨X, Y⟩
    simp only [Finset.mem_image, suppXYG, Finset.mem_product, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨a, b, c⟩, ⟨ha, hb⟩, hEq⟩
      simp only [Prod.mk.injEq] at hEq
      exact ⟨hEq.1 ▸ ha, hEq.2 ▸ hb⟩
    · rintro ⟨hX, hY⟩
      exact ⟨(X, Y, ∅), ⟨hX, hY⟩, rfl⟩
  have hXY_pf : ∀ X ∈ F, ∀ Y ∈ F,
      pushforward (suppXYG F) (jointXYG P L) (fun ω => (ω.1, ω.2.1)) (X, Y) = P X * P Y := by
    intro X hX Y hY
    unfold pushforward
    have hf : (suppXYG F).filter (fun ω => (ω.1, ω.2.1) = (X, Y)) =
        ({X} : Finset _) ×ˢ (({Y} : Finset _) ×ˢ (Finset.univ : Finset (Finset (Fin n)))) := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, suppXYG, Finset.mem_product, Finset.mem_univ,
        Finset.mem_singleton, Prod.mk.injEq, and_true]
      constructor
      · rintro ⟨_, rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨hX, hY⟩, rfl, rfl⟩
    rw [hf, Finset.sum_product, Finset.sum_singleton, Finset.sum_product, Finset.sum_singleton]
    unfold jointXYG
    dsimp only
    rw [← Finset.mul_sum, L.wordProb_sum, mul_one]
  -- Entropy of product distribution `wordProb X Y` on `Finset (Fin n)` equals `∑ k, ∑ g, entTerm (bitProb k X Y g)`!
  have hword_ent : ∀ X Y : Finset (Fin n),
      entropy (Finset.univ : Finset (Finset (Fin n))) (L.wordProb X Y) =
        ∑ k : Fin n, ∑ g : Bool, entTerm (L.bitProb k X Y g) := by
    intro X Y
    unfold entropy
    have hsplit : ∀ G : Finset (Fin n),
        entTerm (L.wordProb X Y G) =
          ∑ k : Fin n,
            if L.wordProb X Y G = 0 then 0
            else -L.wordProb X Y G * Real.log (L.bitProb k X Y (decide (k ∈ G))) := by
      intro G
      by_cases h0 : L.wordProb X Y G = 0
      · simp [h0, entTerm_zero]
      · have hpos : 0 < L.wordProb X Y G := lt_of_le_of_ne (L.wordProb_nn X Y G) (Ne.symm h0)
        have hbit_ne : ∀ k : Fin n, L.bitProb k X Y (decide (k ∈ G)) ≠ 0 := by
          intro k hk
          apply h0
          unfold LabelRule.wordProb
          exact Finset.prod_eq_zero (Finset.mem_univ k) hk
        rw [entTerm_eq_of_pos hpos]
        simp only [h0, ↓reduceIte, ← Finset.mul_sum]
        congr 1
        unfold LabelRule.wordProb
        rw [Real.log_prod (fun k _ => hbit_ne k)]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    -- Group `G` by `g = decide (k ∈ G)`
    have hpart : ∑ G : Finset (Fin n),
        (if L.wordProb X Y G = 0 then 0
         else -L.wordProb X Y G * Real.log (L.bitProb k X Y (decide (k ∈ G)))) =
        ∑ g : Bool, ∑ G ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun G => decide (k ∈ G) = g),
          (if L.wordProb X Y G = 0 then 0
           else -L.wordProb X Y G * Real.log (L.bitProb k X Y g)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun G : Finset (Fin n) => decide (k ∈ G))
        (t := (Finset.univ : Finset Bool)) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro g _
      apply Finset.sum_congr rfl; intro G hG
      rw [(Finset.mem_filter.mp hG).2]
    rw [hpart]
    apply Finset.sum_congr rfl; intro g _
    by_cases hbg : L.bitProb k X Y g = 0
    · rw [hbg, entTerm_zero]
      apply Finset.sum_eq_zero; intro G hG
      have hw0 : L.wordProb X Y G = 0 := by
        unfold LabelRule.wordProb
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [(Finset.mem_filter.mp hG).2, hbg])
      simp [hw0]
    · have hbg_pos : 0 < L.bitProb k X Y g := lt_of_le_of_ne (L.bitProb_nn k X Y g) (Ne.symm hbg)
      have hite : ∀ G ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun G => decide (k ∈ G) = g),
          (if L.wordProb X Y G = 0 then 0 else -L.wordProb X Y G * Real.log (L.bitProb k X Y g)) =
          L.wordProb X Y G * (-Real.log (L.bitProb k X Y g)) := by
        intro G _
        by_cases hw0 : L.wordProb X Y G = 0
        · simp [hw0]
        · simp only [hw0, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl hite, ← Finset.sum_mul, L.wordProb_sum_bit, entTerm_eq_of_pos hbg_pos]
      ring
  unfold condEntropy
  rw [hXY_img, Finset.sum_product]
  have hRHS_swap : ∑ k : Fin n, ∑ X ∈ F, ∑ Y ∈ F, P X * P Y *
        (∑ g : Bool, entTerm (L.bitProb k X Y g)) =
      ∑ X ∈ F, ∑ Y ∈ F, P X * P Y *
        (∑ k : Fin n, ∑ g : Bool, entTerm (L.bitProb k X Y g)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro X _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro Y _
    rw [← Finset.mul_sum]
  rw [hRHS_swap]
  apply Finset.sum_congr rfl; intro X hX
  apply Finset.sum_congr rfl; intro Y hY
  rw [hXY_pf X hX Y hY]
  by_cases hPXY : P X * P Y = 0
  · simp [hPXY]
  · simp only [hPXY, ↓reduceIte]
    rw [← hword_ent X Y]
    congr 1
    have hG_img : (suppXYG F).image (fun ω => ω.2.2) = Finset.univ := by
      ext G
      simp only [Finset.mem_image, suppXYG, Finset.mem_product, Finset.mem_univ, iff_true, and_true]
      exact ⟨(X, Y, G), ⟨hX, hY⟩, rfl⟩
    rw [hG_img]
    unfold entropy
    apply Finset.sum_congr rfl; intro G _
    congr 1
    have hpfG : pushforward (suppXYG F) (jointXYG P L)
        (fun ω => (ω.2.2, (ω.1, ω.2.1))) (G, (X, Y)) = P X * P Y * L.wordProb X Y G := by
      unfold pushforward
      have hf : (suppXYG F).filter (fun ω => (ω.2.2, (ω.1, ω.2.1)) = (G, (X, Y))) =
          {(X, Y, G)} := by
        ext ⟨a, b, c⟩
        simp only [Finset.mem_filter, suppXYG, Finset.mem_product, Finset.mem_univ,
          Finset.mem_singleton, Prod.mk.injEq, and_true]
        constructor
        · rintro ⟨_, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl⟩; exact ⟨⟨hX, hY⟩, rfl, rfl, rfl⟩
      rw [hf, Finset.sum_singleton]; rfl
    rw [hpfG, mul_div_cancel_left₀ _ hPXY]

/-- **Upper bound on `H(G | Z)`** (Yang–Zhang p. 4):
Comparing `P(G | Z)` against independent labels `Q_Z(G) = ∏_k (if k ∈ Z then lam(k, k ∈ G) else 1_{k ∉ G})`
via `gibbs_ineq` gives:
`H(G | Z) ≤ ∑ k : Fin n, ∑ ω ∈ suppXYG F, jointXYG P L ω * (if k ∈ ω.1 ∪ ω.2.1 then -Real.log (L.lam k (decide (k ∈ ω.2.2))) else 0)`. -/
lemma condEntropy_G_given_Z_le {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (L : LabelRule n) :
    condEntropy (suppXYG F) (jointXYG P L) (fun ω => ω.2.2) (fun ω => ω.1 ∪ ω.2.1) ≤
      ∑ k : Fin n, ∑ ω ∈ suppXYG F,
        jointXYG P L ω *
          (if k ∈ ω.1 ∪ ω.2.1 then -Real.log (L.lam k (decide (k ∈ ω.2.2))) else 0) := by
  have hμ := isProbDist_jointXYG F P hP L
  -- Define product reference law `qZ Z G` on `Finset (Fin n)`
  let qBit : Finset (Fin n) → Fin n → Bool → ℝ := fun Z k g =>
    if k ∈ Z then L.lam k g else if g = false then 1 else 0
  let qZ : Finset (Fin n) → Finset (Fin n) → ℝ := fun Z G =>
    ∏ k : Fin n, qBit Z k (decide (k ∈ G))
  have hqZ_nn : ∀ Z G, 0 ≤ qZ Z G := fun Z G =>
    Finset.prod_nonneg (fun k _ => by
      dsimp only [qBit]; split_ifs
      · exact (L.hlam_pos k _).le
      · norm_num
      · norm_num)
  have hqZ_sum : ∀ Z, ∑ G : Finset (Fin n), qZ Z G = 1 := by
    intro Z
    let e : Finset (Fin n) ≃ (Fin n → Bool) :=
      { toFun := fun G k => decide (k ∈ G)
        invFun := fun f => Finset.univ.filter (fun k => f k = true)
        left_inv := fun G => by ext k; simp
        right_inv := fun f => by funext k; cases h : f k <;> simp [h] }
    calc ∑ G : Finset (Fin n), qZ Z G
        = ∑ f : Fin n → Bool, ∏ k : Fin n, qBit Z k (f k) := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∏ k : Fin n, ∑ g : Bool, qBit Z k g := (Fintype.prod_sum _).symm
      _ = ∏ k : Fin n, (1 : ℝ) := by
          apply Finset.prod_congr rfl; intro k _
          rw [Fintype.sum_bool]
          by_cases hkZ : k ∈ Z
          · simp only [qBit, hkZ, ↓reduceIte, add_comm, L.hlam_sum k]
          · simp [qBit, hkZ]
      _ = 1 := Finset.prod_const_one
  have hqZ_pos_of_sub : ∀ Z G, G ⊆ Z → 0 < qZ Z G := by
    intro Z G hGZ
    apply Finset.prod_pos; intro k _
    dsimp only [qBit]
    by_cases hkZ : k ∈ Z
    · simp only [hkZ, ↓reduceIte]; exact L.hlam_pos k _
    · have hkG : k ∉ G := fun h => hkZ (hGZ h)
      simp [hkZ, hkG]
  have hword_zero_of_not_sub : ∀ X Y G, ¬(G ⊆ X ∪ Y) → L.wordProb X Y G = 0 := by
    intro X Y G hnot
    rw [Finset.not_subset] at hnot
    obtain ⟨k, hkG, hkU⟩ := hnot
    unfold LabelRule.wordProb
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp [LabelRule.bitProb, hkU, hkG]
  -- Apply `gibbs_ineq` on each Z-fiber!
  have hRHS_part : ∑ k : Fin n, ∑ ω ∈ suppXYG F,
        jointXYG P L ω * (if k ∈ ω.1 ∪ ω.2.1 then -Real.log (L.lam k (decide (k ∈ ω.2.2))) else 0) =
      ∑ Z ∈ (suppXYG F).image (fun ω => ω.1 ∪ ω.2.1),
        ∑ G : Finset (Fin n),
          if pushforward (suppXYG F) (jointXYG P L) (fun ω => (ω.2.2, ω.1 ∪ ω.2.1)) (G, Z) = 0 then 0
          else -(pushforward (suppXYG F) (jointXYG P L) (fun ω => (ω.2.2, ω.1 ∪ ω.2.1)) (G, Z)) *
            Real.log (qZ Z G) := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : SpaceXYG n => ω.1 ∪ ω.2.1)
      (t := (suppXYG F).image (fun ω => ω.1 ∪ ω.2.1)) (fun ω hω => Finset.mem_image_of_mem _ hω)]
    apply Finset.sum_congr rfl; intro Z _
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : SpaceXYG n => ω.2.2)
      (t := (Finset.univ : Finset (Finset (Fin n)))) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro G _
    set pGZ := pushforward (suppXYG F) (jointXYG P L) (fun ω => (ω.2.2, ω.1 ∪ ω.2.1)) (G, Z)
    have hfib_eq : ((suppXYG F).filter (fun ω => ω.1 ∪ ω.2.1 = Z)).filter (fun ω => ω.2.2 = G) =
        (suppXYG F).filter (fun ω => (ω.2.2, ω.1 ∪ ω.2.1) = (G, Z)) := by
      ext ω; simp only [Finset.mem_filter, Prod.mk.injEq, and_assoc]; tauto
    rw [hfib_eq]
    by_cases hpGZ : pGZ = 0
    · simp only [hpGZ, ↓reduceIte]
      have hall0 : ∀ ω ∈ (suppXYG F).filter (fun ω => (ω.2.2, ω.1 ∪ ω.2.1) = (G, Z)),
          jointXYG P L ω = 0 := by
        intro ω hω
        have hle : jointXYG P L ω ≤ pGZ :=
          Finset.single_le_sum (fun x hx => hμ.1 x (Finset.mem_filter.mp hx).1) hω
        have hge := hμ.1 ω (Finset.mem_filter.mp hω).1
        linarith
      apply Finset.sum_eq_zero; intro ω hω
      simp [hall0 ω hω]
    · simp only [hpGZ, ↓reduceIte]
      have hGZ_sub : G ⊆ Z := by
        by_contra hnot
        apply hpGZ
        unfold pGZ pushforward
        apply Finset.sum_eq_zero; intro ω hω
        rcases Finset.mem_filter.mp hω with ⟨_, hEq⟩
        simp only [Prod.mk.injEq] at hEq
        unfold jointXYG
        rw [hword_zero_of_not_sub ω.1 ω.2.1 ω.2.2 (by rw [hEq.1, hEq.2]; exact hnot), mul_zero]
      have hlog_qZ : -Real.log (qZ Z G) =
          ∑ k : Fin n, if k ∈ Z then -Real.log (L.lam k (decide (k ∈ G))) else 0 := by
        dsimp only [qZ]
        rw [Real.log_prod]
        · rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro k _
          dsimp only [qBit]
          by_cases hkZ : k ∈ Z
          · simp [hkZ]
          · have hkG : k ∉ G := fun h => hkZ (hGZ_sub h)
            simp [hkZ, hkG]
        · intro k _
          dsimp only [qBit]
          by_cases hkZ : k ∈ Z
          · simp only [hkZ, ↓reduceIte]; exact (L.hlam_pos k _).ne'
          · have hkG : k ∉ G := fun h => hkZ (hGZ_sub h)
            simp [hkZ, hkG]
      have hterm : ∀ ω ∈ (suppXYG F).filter (fun ω => (ω.2.2, ω.1 ∪ ω.2.1) = (G, Z)),
          (∑ k : Fin n, jointXYG P L ω *
            (if k ∈ ω.1 ∪ ω.2.1 then -Real.log (L.lam k (decide (k ∈ ω.2.2))) else 0)) =
          jointXYG P L ω * (-Real.log (qZ Z G)) := by
        intro ω hω
        have hEq := (Finset.mem_filter.mp hω).2
        simp only [Prod.mk.injEq] at hEq
        rw [hEq.1, hEq.2, ← Finset.mul_sum, hlog_qZ]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      change pGZ * -Real.log (qZ Z G) = -pGZ * Real.log (qZ Z G)
      ring
  rw [hRHS_part]
  unfold condEntropy
  apply Finset.sum_le_sum; intro Z hZ
  set pZ := pushforward (suppXYG F) (jointXYG P L) (fun ω => ω.1 ∪ ω.2.1) Z
  by_cases hpZ : pZ = 0
  · simp only [hpZ, ↓reduceIte]
    apply Finset.sum_nonneg; intro G _
    set pGZ := pushforward (suppXYG F) (jointXYG P L) (fun ω => (ω.2.2, ω.1 ∪ ω.2.1)) (G, Z)
    have hpGZ0 : pGZ = 0 := by
      have hle : pGZ ≤ pZ := by
        unfold pGZ pZ pushforward
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro ω hω; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hω).1,
            (Prod.mk.inj (Finset.mem_filter.mp hω).2).2⟩
        · intro ω hω _; exact hμ.1 ω (Finset.mem_filter.mp hω).1
      have hge : 0 ≤ pGZ := pushforward_nonneg hμ.1 _ _
      linarith
    simp [hpGZ0]
  · simp only [hpZ, ↓reduceIte]
    have hpZ_pos : 0 < pZ := lt_of_le_of_ne (pushforward_nonneg hμ.1 _ Z) (Ne.symm hpZ)
    let condG : Finset (Fin n) → ℝ := fun G =>
      pushforward (suppXYG F) (jointXYG P L) (fun ω => (ω.2.2, ω.1 ∪ ω.2.1)) (G, Z) / pZ
    have hpd_condG : IsProbDist (Finset.univ : Finset (Finset (Fin n))) condG := by
      refine ⟨fun G _ => div_nonneg (pushforward_nonneg hμ.1 _ _) hpZ_pos.le, ?_⟩
      unfold condG
      rw [← Finset.sum_div]
      have hsumG : ∑ G : Finset (Fin n),
          pushforward (suppXYG F) (jointXYG P L) (fun ω => (ω.2.2, ω.1 ∪ ω.2.1)) (G, Z) = pZ := by
        unfold pZ pushforward
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : SpaceXYG n => ω.2.2)
          (t := (Finset.univ : Finset (Finset (Fin n)))) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro G _
        congr 1; ext ω; simp only [Finset.mem_filter, Prod.mk.injEq, and_assoc]; tauto
      rw [hsumG, div_self hpZ]
    have habs_G : ∀ G ∈ (Finset.univ : Finset (Finset (Fin n))), 0 < condG G → 0 < qZ Z G := by
      intro G _ hpos
      apply hqZ_pos_of_sub
      by_contra hnot
      have h0 : pushforward (suppXYG F) (jointXYG P L) (fun ω => (ω.2.2, ω.1 ∪ ω.2.1)) (G, Z) = 0 := by
        unfold pushforward
        apply Finset.sum_eq_zero; intro ω hω
        have hEq := (Finset.mem_filter.mp hω).2
        simp only [Prod.mk.injEq] at hEq
        unfold jointXYG
        rw [hword_zero_of_not_sub ω.1 ω.2.1 ω.2.2 (by rw [hEq.1, hEq.2]; exact hnot), mul_zero]
      simp [condG, h0] at hpos
    have hgibbs := gibbs_ineq (Finset.univ : Finset (Finset (Fin n))) condG (qZ Z)
      hpd_condG (fun G _ => hqZ_nn Z G) (hqZ_sum Z).le habs_G
    have hsubG : (suppXYG F).image (fun ω => ω.2.2) ⊆ Finset.univ := Finset.subset_univ _
    have hLHS_eq : ∑ G ∈ (suppXYG F).image (fun ω => ω.2.2), entTerm (condG G) =
        entropy (Finset.univ : Finset (Finset (Fin n))) condG := by
      unfold entropy
      apply Finset.sum_subset hsubG
      intro G _ hnot
      have h0 : pushforward (suppXYG F) (jointXYG P L) (fun ω => (ω.2.2, ω.1 ∪ ω.2.1)) (G, Z) = 0 := by
        unfold pushforward
        apply Finset.sum_eq_zero; intro ω hω
        exfalso
        exact hnot (Finset.mem_image.mpr ⟨ω, (Finset.mem_filter.mp hω).1,
          (Prod.mk.inj (Finset.mem_filter.mp hω).2).1⟩)
      simp [condG, h0, entTerm_zero]
    have hmul := mul_le_mul_of_nonneg_left hgibbs hpZ_pos.le
    rw [hLHS_eq]
    calc pZ * entropy Finset.univ condG
        ≤ pZ * ∑ G : Finset (Fin n), (if condG G = 0 then 0 else -condG G * Real.log (qZ Z G)) := hmul
      _ = ∑ G : Finset (Fin n),
            if pushforward (suppXYG F) (jointXYG P L) (fun ω => (ω.2.2, ω.1 ∪ ω.2.1)) (G, Z) = 0 then 0
            else -(pushforward (suppXYG F) (jointXYG P L) (fun ω => (ω.2.2, ω.1 ∪ ω.2.1)) (G, Z)) *
              Real.log (qZ Z G) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro G _
          dsimp only [condG]
          by_cases h0 : pushforward (suppXYG F) (jointXYG P L) (fun ω => (ω.2.2, ω.1 ∪ ω.2.1)) (G, Z) = 0
          · simp [h0]
          · have hdiv0 : pushforward (suppXYG F) (jointXYG P L) (fun ω => (ω.2.2, ω.1 ∪ ω.2.1)) (G, Z) / pZ ≠ 0 :=
              div_ne_zero h0 hpZ
            simp only [h0, hdiv0, ↓reduceIte]
            field_simp [hpZ]

/-- Conditional absence probability `Q_k(h) = P(k ∉ X | X_{<k} = h)` for a prefix `h`. -/
noncomputable def condAbsentProb {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (k : Fin n) (h : Finset (Fin n)) : ℝ :=
  pushforward F P (fun A => (decide (k ∈ A), finPrefix k.val A)) (false, h) /
    pushforward F P (finPrefix k.val) h

/-- Expected log-reference term `E[∑_{d=1}^3 P_d log R_d]` at coordinate `k` (expressed directly
as `∑ X, Y ∈ F, P X * P Y * (if k ∈ X ∪ Y then log (Rmix k X_{<k} Y_{<k} (pairState k X Y)) else 0)`). -/
noncomputable def expectedLogR {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (L : LabelRule n) (k : Fin n) : ℝ :=
  ∑ X ∈ F, ∑ Y ∈ F, P X * P Y *
    (if k ∈ X ∪ Y then
      Real.log (L.Rmix k (finPrefix k.val X) (finPrefix k.val Y) (pairState k X Y))
     else 0)

/-- Equivalent prefix-level formula for `expectedLogR` in terms of `Q_k(h₁), Q_k(h₂)`! -/
lemma expectedLogR_eq_prefix_sum {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (L : LabelRule n) (k : Fin n) :
    expectedLogR F P L k =
      ∑ h₁ ∈ F.image (finPrefix k.val), ∑ h₂ ∈ F.image (finPrefix k.val),
        pushforward F P (finPrefix k.val) h₁ * pushforward F P (finPrefix k.val) h₂ *
        let x := condAbsentProb F P k h₁
        let y := condAbsentProb F P k h₂
        (x * (1 - y) * Real.log (L.Rmix k h₁ h₂ 0) +
         (1 - x) * y * Real.log (L.Rmix k h₁ h₂ 1) +
         (1 - x) * (1 - y) * Real.log (L.Rmix k h₁ h₂ 2)) := by
  unfold expectedLogR
  -- Partition `X` by `h₁ = finPrefix k X` and `Y` by `h₂ = finPrefix k Y`
  rw [← Finset.sum_fiberwise_of_maps_to (g := finPrefix k.val) (t := F.image (finPrefix k.val))
    (fun A hA => Finset.mem_image_of_mem _ hA)]
  apply Finset.sum_congr rfl; intro h₁ _
  rw [Finset.sum_comm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := finPrefix k.val) (t := F.image (finPrefix k.val))
    (fun A hA => Finset.mem_image_of_mem _ hA)]
  apply Finset.sum_congr rfl; intro h₂ _
  rw [Finset.sum_comm]
  set p1 := pushforward F P (finPrefix k.val) h₁
  set p2 := pushforward F P (finPrefix k.val) h₂
  set F1 := F.filter (fun A => finPrefix k.val A = h₁)
  set F2 := F.filter (fun A => finPrefix k.val A = h₂)
  set p1f := pushforward F P (fun A => (decide (k ∈ A), finPrefix k.val A)) (false, h₁)
  set p2f := pushforward F P (fun A => (decide (k ∈ A), finPrefix k.val A)) (false, h₂)
  set p1t := pushforward F P (fun A => (decide (k ∈ A), finPrefix k.val A)) (true, h₁)
  set p2t := pushforward F P (fun A => (decide (k ∈ A), finPrefix k.val A)) (true, h₂)
  have hsplit1 : p1f + p1t = p1 := by
    unfold p1f p1t p1 pushforward
    have hdisj : Disjoint
        (F.filter (fun A => (decide (k ∈ A), finPrefix k.val A) = (false, h₁)))
        (F.filter (fun A => (decide (k ∈ A), finPrefix k.val A) = (true, h₁))) := by
      rw [Finset.disjoint_left]; intro A hA hB
      have h1 := (Prod.mk.inj (Finset.mem_filter.mp hA).2).1
      have h2 := (Prod.mk.inj (Finset.mem_filter.mp hB).2).1
      simp [h1] at h2
    rw [← Finset.sum_union hdisj]
    congr 1; ext A; simp only [Finset.mem_union, Finset.mem_filter, Prod.mk.injEq]
    cases decide (k ∈ A) <;> tauto
  have hsplit2 : p2f + p2t = p2 := by
    unfold p2f p2t p2 pushforward
    have hdisj : Disjoint
        (F.filter (fun A => (decide (k ∈ A), finPrefix k.val A) = (false, h₂)))
        (F.filter (fun A => (decide (k ∈ A), finPrefix k.val A) = (true, h₂))) := by
      rw [Finset.disjoint_left]; intro A hA hB
      have h1 := (Prod.mk.inj (Finset.mem_filter.mp hA).2).1
      have h2 := (Prod.mk.inj (Finset.mem_filter.mp hB).2).1
      simp [h1] at h2
    rw [← Finset.sum_union hdisj]
    congr 1; ext A; simp only [Finset.mem_union, Finset.mem_filter, Prod.mk.injEq]
    cases decide (k ∈ A) <;> tauto
  have hLHS_fact : ∑ X ∈ F1, ∑ Y ∈ F2, P X * P Y *
        (if k ∈ X ∪ Y then Real.log (L.Rmix k (finPrefix k.val X) (finPrefix k.val Y) (pairState k X Y)) else 0) =
      p1f * p2t * Real.log (L.Rmix k h₁ h₂ 0) +
      p1t * p2f * Real.log (L.Rmix k h₁ h₂ 1) +
      p1t * p2t * Real.log (L.Rmix k h₁ h₂ 2) := by
    have hterm : ∀ X ∈ F1, ∀ Y ∈ F2,
        P X * P Y * (if k ∈ X ∪ Y then Real.log (L.Rmix k (finPrefix k.val X) (finPrefix k.val Y) (pairState k X Y)) else 0) =
        (if k ∉ X then P X else 0) * (if k ∈ Y then P Y else 0) * Real.log (L.Rmix k h₁ h₂ 0) +
        (if k ∈ X then P X else 0) * (if k ∉ Y then P Y else 0) * Real.log (L.Rmix k h₁ h₂ 1) +
        (if k ∈ X then P X else 0) * (if k ∈ Y then P Y else 0) * Real.log (L.Rmix k h₁ h₂ 2) := by
      intro X hX Y hY
      rw [(Finset.mem_filter.mp hX).2, (Finset.mem_filter.mp hY).2]
      by_cases hXk : k ∈ X <;> by_cases hYk : k ∈ Y <;>
        simp [Finset.mem_union, pairState, hXk, hYk]
    calc ∑ X ∈ F1, ∑ Y ∈ F2, P X * P Y *
          (if k ∈ X ∪ Y then Real.log (L.Rmix k (finPrefix k.val X) (finPrefix k.val Y) (pairState k X Y)) else 0)
        = ∑ X ∈ F1, ∑ Y ∈ F2,
            ((if k ∉ X then P X else 0) * (if k ∈ Y then P Y else 0) * Real.log (L.Rmix k h₁ h₂ 0) +
             (if k ∈ X then P X else 0) * (if k ∉ Y then P Y else 0) * Real.log (L.Rmix k h₁ h₂ 1) +
             (if k ∈ X then P X else 0) * (if k ∈ Y then P Y else 0) * Real.log (L.Rmix k h₁ h₂ 2)) :=
          Finset.sum_congr rfl (fun X hX => Finset.sum_congr rfl (fun Y hY => hterm X hX Y hY))
      _ = (∑ X ∈ F1, if k ∉ X then P X else 0) * (∑ Y ∈ F2, if k ∈ Y then P Y else 0) * Real.log (L.Rmix k h₁ h₂ 0) +
          (∑ X ∈ F1, if k ∈ X then P X else 0) * (∑ Y ∈ F2, if k ∉ Y then P Y else 0) * Real.log (L.Rmix k h₁ h₂ 1) +
          (∑ X ∈ F1, if k ∈ X then P X else 0) * (∑ Y ∈ F2, if k ∈ Y then P Y else 0) * Real.log (L.Rmix k h₁ h₂ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = p1f * p2t * Real.log (L.Rmix k h₁ h₂ 0) +
          p1t * p2f * Real.log (L.Rmix k h₁ h₂ 1) +
          p1t * p2t * Real.log (L.Rmix k h₁ h₂ 2) := by
          have ha : ∑ X ∈ F1, (if k ∉ X then P X else 0) = p1f := by
            rw [← Finset.sum_filter]; unfold p1f pushforward
            congr 1; ext A; simp only [F1, Finset.mem_filter, Prod.mk.injEq, decide_eq_false_iff_not]; tauto
          have hb : ∑ X ∈ F1, (if k ∈ X then P X else 0) = p1t := by
            rw [← Finset.sum_filter]; unfold p1t pushforward
            congr 1; ext A; simp only [F1, Finset.mem_filter, Prod.mk.injEq, decide_eq_true_eq]; tauto
          have hc : ∑ Y ∈ F2, (if k ∉ Y then P Y else 0) = p2f := by
            rw [← Finset.sum_filter]; unfold p2f pushforward
            congr 1; ext A; simp only [F2, Finset.mem_filter, Prod.mk.injEq, decide_eq_false_iff_not]; tauto
          have hd : ∑ Y ∈ F2, (if k ∈ Y then P Y else 0) = p2t := by
            rw [← Finset.sum_filter]; unfold p2t pushforward
            congr 1; ext A; simp only [F2, Finset.mem_filter, Prod.mk.injEq, decide_eq_true_eq]; tauto
          rw [ha, hb, hc, hd]
  rw [hLHS_fact]
  dsimp only [condAbsentProb]
  by_cases hp1 : p1 = 0
  · have hp1f : p1f = 0 := by
      have h1 : 0 ≤ p1f := pushforward_nonneg hP.1 _ _
      have h2 : 0 ≤ p1t := pushforward_nonneg hP.1 _ _
      linarith
    have hp1t : p1t = 0 := by linarith
    simp [hp1, hp1f, hp1t]
  · by_cases hp2 : p2 = 0
    · have hp2f : p2f = 0 := by
        have h1 : 0 ≤ p2f := pushforward_nonneg hP.1 _ _
        have h2 : 0 ≤ p2t := pushforward_nonneg hP.1 _ _
        linarith
      have hp2t : p2t = 0 := by linarith
      simp [hp2, hp2f, hp2t]
    · have h1m1 : 1 - p1f / p1 = p1t / p1 := by field_simp [hp1]; linarith
      have h1m2 : 1 - p2f / p2 = p2t / p2 := by field_simp [hp2]; linarith
      change p1f * p2t * Real.log (L.Rmix k h₁ h₂ 0) +
          p1t * p2f * Real.log (L.Rmix k h₁ h₂ 1) +
          p1t * p2t * Real.log (L.Rmix k h₁ h₂ 2) =
        p1 * p2 * (p1f / p1 * (1 - p2f / p2) * Real.log (L.Rmix k h₁ h₂ 0) +
          (1 - p1f / p1) * (p2f / p2) * Real.log (L.Rmix k h₁ h₂ 1) +
          (1 - p1f / p1) * (1 - p2f / p2) * Real.log (L.Rmix k h₁ h₂ 2))
      rw [h1m1, h1m2]
      field_simp [hp1, hp2]

/-- Per-coordinate Yang–Zhang term `Δ_k` (Eq. 2.1):
`Δ_k = 5 e_k + 6 E[∑_d P_d log R_d] + E[J_k * (W(t_k, q_k) + 3 D(q_k ‖ ρ_k))]`!
Here the last expectation is written cleanly over all full-past histories `h : Tuple5 n` with `P(h) > 0`
and `z(h) = P(k ∉ Z | h) < 1`. -/
noncomputable def deltaCoord {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (L : LabelRule n) (k : Fin n) : ℝ :=
  let μ := resampledDist F P L
  let S := suppXYG F ×ˢ suppXYG F
  let fullPast : SpaceXYG n × SpaceXYG n → Tuple5 n := fun p => tuple5Prefix k.val (toTuple5 p)
  5 * condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) +
  6 * expectedLogR F P L k +
  ∑ h ∈ S.image fullPast,
    let pJ1 := pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p)) (true, h)
    let pJ0 := pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p)) (false, h)
    if pJ1 = 0 then 0
    else
      let t := pJ0 / pJ1
      let q : Fin 5 → ℝ := fun c =>
        pushforward S μ
          (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
            stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1),
            fullPast p))
          (true, c, h) / pJ1
      pJ1 * (yzW t q + 3 * yzKL5 q (L.rho5 k h.1 h.2.1 h.2.2.1 h.2.2.2.1))

private def encBit : Option (Fin 3 × Fin 3 × Bool) → Bool × Bool × Bool × Bool × Bool
  | none => (false, false, false, false, false)
  | some (a, b, g) => (decide (a ≠ 0), decide (a ≠ 1), decide (b ≠ 0), decide (b ≠ 1), g)

private lemma encBit_inj : Function.Injective encBit := by
  decide

private def boolPairState (x y : Bool) : Fin 3 :=
  if !x then 0 else if !y then 1 else 2

private lemma pairState_eq_boolPairState {n : ℕ} (k : Fin n) (X Y : Finset (Fin n)) :
    pairState k X Y = boolPairState (decide (k ∈ X)) (decide (k ∈ Y)) := by
  by_cases hX : k ∈ X <;> by_cases hY : k ∈ Y <;> simp [pairState, boolPairState, hX, hY]

private lemma yz_char_bool (a1 a2 b1 b2 : Bool) (h : (a1 || a2) = (b1 || b2)) :
    ((!(a1 || b1)) = true ↔ (!(a1 || a2) = true ∨ ((a1 || a2) = true ∧ stateClass (boolPairState a1 a2) (boolPairState b1 b2) = (0 : Fin 4).castSucc))) ∧
    ((!(a1 || b2)) = true ↔ (!(a1 || a2) = true ∨ ((a1 || a2) = true ∧ stateClass (boolPairState a1 a2) (boolPairState b1 b2) = (1 : Fin 4).castSucc))) ∧
    ((!(a2 || b1)) = true ↔ (!(a1 || a2) = true ∨ ((a1 || a2) = true ∧ stateClass (boolPairState a1 a2) (boolPairState b1 b2) = (2 : Fin 4).castSucc))) ∧
    ((!(a2 || b2)) = true ↔ (!(a1 || a2) = true ∨ ((a1 || a2) = true ∧ stateClass (boolPairState a1 a2) (boolPairState b1 b2) = (3 : Fin 4).castSucc))) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all [boolPairState, stateClass]

private lemma yz_enc_bool (a1 a2 b1 b2 g : Bool) (h : (a1 || a2) = (b1 || b2)) (ht : (a1 || a2) = true) :
    (a1, a2, b1, b2, g) = encBit (some (boolPairState a1 a2, boolPairState b1 b2, g)) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases g <;> simp_all [boolPairState, encBit]

private lemma yz_local_coord {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (L : LabelRule n) (hadm : L.Admissible F P) (k : Fin n) :
    let S := suppXYG F ×ˢ suppXYG F
    let μ := resampledDist F P L
    condEntropy S μ (fun p => decide (k ∈ p.1.1 ∪ p.2.1)) (fun p => tuple5Prefix k.val (toTuple5 p)) +
    condEntropy S μ (fun p => decide (k ∈ p.1.1 ∪ p.2.2.1)) (fun p => tuple5Prefix k.val (toTuple5 p)) +
    condEntropy S μ (fun p => decide (k ∈ p.1.2.1 ∪ p.2.1)) (fun p => tuple5Prefix k.val (toTuple5 p)) +
    condEntropy S μ (fun p => decide (k ∈ p.1.2.1 ∪ p.2.2.1)) (fun p => tuple5Prefix k.val (toTuple5 p)) -
    3 * condEntropy S μ (fun p => tuple5Bit k (toTuple5 p)) (fun p => tuple5Prefix k.val (toTuple5 p)) +
    3 * ∑ p ∈ S, μ p *
      (if k ∈ p.1.1 ∪ p.1.2.1 then
        -Real.log (L.nu0 k (finPrefix k.val p.1.1) (finPrefix k.val p.1.2.1)
          (finPrefix k.val p.2.1) (finPrefix k.val p.2.2.1)
          (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)))
       else 0) ≥
    ∑ h ∈ S.image (fun p => tuple5Prefix k.val (toTuple5 p)),
      let pJ1 := pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), tuple5Prefix k.val (toTuple5 p))) (true, h)
      let pJ0 := pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), tuple5Prefix k.val (toTuple5 p))) (false, h)
      if pJ1 = 0 then 0
      else
        let t := pJ0 / pJ1
        let q : Fin 5 → ℝ := fun c =>
          pushforward S μ
            (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
              stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1),
              tuple5Prefix k.val (toTuple5 p)))
            (true, c, h) / pJ1
        pJ1 * (yzW t q + 3 * yzKL5 q (L.rho5 k h.1 h.2.1 h.2.2.1 h.2.2.2.1)) := by
  intro S μ
  have hμ := isProbDist_resampledDist F P hP L
  let fullPast : SpaceXYG n × SpaceXYG n → Tuple5 n := fun p => tuple5Prefix k.val (toTuple5 p)
  -- Rewrite the `-log ν₀` sum fiberwise over `h ∈ S.image fullPast`
  have hlog_fib : ∑ p ∈ S, μ p *
      (if k ∈ p.1.1 ∪ p.1.2.1 then
        -Real.log (L.nu0 k (finPrefix k.val p.1.1) (finPrefix k.val p.1.2.1)
          (finPrefix k.val p.2.1) (finPrefix k.val p.2.2.1)
          (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)))
       else 0) =
      ∑ h ∈ S.image fullPast,
        ∑ x : Fin 3 × Fin 3 × Bool,
          pushforward S μ
            (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
              (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)),
              fullPast p))
            (true, x, h) *
            (-Real.log (L.nu0 k h.1 h.2.1 h.2.2.1 h.2.2.2.1 x)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fullPast) (t := S.image fullPast)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    apply Finset.sum_congr rfl; intro h _
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : SpaceXYG n × SpaceXYG n =>
        (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)))
      (t := (Finset.univ : Finset (Fin 3 × Fin 3 × Bool))) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro x _
    unfold pushforward
    have hfilt : S.filter (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
          (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)),
          fullPast p) = (true, x, h)) =
        ((S.filter (fun p => fullPast p = h)).filter
          (fun p => (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)) = x)).filter
          (fun p => k ∈ p.1.1 ∪ p.1.2.1) := by
      ext p; simp only [Finset.mem_filter, Prod.mk.injEq, decide_eq_true_eq]; tauto
    conv_rhs => rw [hfilt, Finset.sum_filter, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro p hp
    have hp_h : fullPast p = h := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hp_x : (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)) = x :=
      (Finset.mem_filter.mp hp).2
    have h1 : finPrefix k.val p.1.1 = h.1 := by rw [← hp_h]; rfl
    have h2 : finPrefix k.val p.1.2.1 = h.2.1 := by rw [← hp_h]; rfl
    have h3 : finPrefix k.val p.2.1 = h.2.2.1 := by rw [← hp_h]; rfl
    have h4 : finPrefix k.val p.2.2.1 = h.2.2.2.1 := by rw [← hp_h]; rfl
    by_cases hk : k ∈ p.1.1 ∪ p.1.2.1
    · simp only [hk, ↓reduceIte, h1, h2, h3, h4, hp_x]
    · simp [hk]
  -- Expand all 5 `condEntropy` terms as sums over `h ∈ S.image fullPast`, then prove fiberwise!
  rw [hlog_fib]
  unfold condEntropy
  rw [Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro h _
  set ph := pushforward S μ fullPast h
  set pJ1 := pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p)) (true, h)
  set pJ0 := pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p)) (false, h)
  have hpJ_sum : pJ0 + pJ1 = ph := by
    unfold pJ0 pJ1 ph pushforward
    have hdisj : Disjoint
        (S.filter (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p) = (false, h)))
        (S.filter (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p) = (true, h))) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have h1 := (Prod.mk.inj (Finset.mem_filter.mp hp1).2).1
      have h2 := (Prod.mk.inj (Finset.mem_filter.mp hp2).2).1
      rw [h1] at h2
      exact Bool.false_ne_true h2
    rw [← Finset.sum_union hdisj]
    congr 1; ext p
    constructor
    · intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, (Prod.mk.inj (Finset.mem_filter.mp h1).2).2⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1, (Prod.mk.inj (Finset.mem_filter.mp h2).2).2⟩
    · intro hmem
      rcases Finset.mem_filter.mp hmem with ⟨hpS, hfp⟩
      by_cases hk : k ∈ p.1.1 ∪ p.1.2.1
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hpS, by simp [hk, hfp]⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hpS, by simp [hk, hfp]⟩))
  have hpJ0_nn : 0 ≤ pJ0 := pushforward_nonneg hμ.1 _ _
  have hpJ1_nn : 0 ≤ pJ1 := pushforward_nonneg hμ.1 _ _
  -- Handle `pJ1 = 0` (when `J_k = 0` a.s. given `h`: all 4 bits and `tuple5Bit` are deterministic `(false,...,false)`!)
  by_cases hpJ1 : pJ1 = 0
  · simp only [hpJ1, ↓reduceIte]
    have hJ1_zero : ∀ p ∈ S, fullPast p = h → k ∈ p.1.1 ∪ p.1.2.1 → μ p = 0 := by
      intro p hp hfp hk
      have hle : μ p ≤ pJ1 := Finset.single_le_sum
        (fun x hx => hμ.1 x (Finset.mem_filter.mp hx).1)
        (Finset.mem_filter.mpr ⟨hp, by simp [hk, hfp]⟩)
      have hge := hμ.1 p hp
      linarith
    -- Therefore every `x` pushforward with `true` is `0`, and `tuple5Bit` is deterministic `(false,false,false,false,false)` on support!
    have hlog0 : ∑ x : Fin 3 × Fin 3 × Bool,
        pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
          (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)),
          fullPast p)) (true, x, h) * (-Real.log (L.nu0 k h.1 h.2.1 h.2.2.1 h.2.2.2.1 x)) = 0 := by
      apply Finset.sum_eq_zero; intro x _
      have hpf0 : pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
          (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)),
          fullPast p)) (true, x, h) = 0 := by
        unfold pushforward
        apply Finset.sum_eq_zero; intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hEq⟩
        simp only [Prod.mk.injEq, decide_eq_true_eq] at hEq
        exact hJ1_zero p hpS hEq.2.2 hEq.1
      rw [hpf0, zero_mul]
    rw [hlog0, mul_zero, add_zero]
    -- Each of the 4 U-bit conditional entropies is `≥ 0`, and `tuple5Bit` conditional entropy is `0`!
    have hT5_zero : (if ph = 0 then 0 else ph * ∑ b ∈ S.image (fun p => tuple5Bit k (toTuple5 p)),
        entTerm (pushforward S μ (fun p => (tuple5Bit k (toTuple5 p), fullPast p)) (b, h) / ph)) = 0 := by
      by_cases hph : ph = 0
      · simp [hph]
      · simp only [hph, ↓reduceIte]
        have hzero_bit : ∀ b, b ≠ (false, false, false, false, false) →
            pushforward S μ (fun p => (tuple5Bit k (toTuple5 p), fullPast p)) (b, h) = 0 := by
          intro b hb
          unfold pushforward
          apply Finset.sum_eq_zero; intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpS, hEq⟩
          simp only [Prod.mk.injEq] at hEq
          by_contra hnz
          have hZG := condIID2_Z_eq_of_ne_zero hnz
          simp only [mapZG, Prod.mk.injEq] at hZG
          have hk1 : k ∉ p.1.1 ∪ p.1.2.1 := fun hk => hnz (hJ1_zero p hpS hEq.2 hk)
          have hk2 : k ∉ p.2.1 ∪ p.2.2.1 := by rwa [← hZG.1]
          have hkg : k ∉ p.1.2.2 := by
            intro hkg
            -- If `k ∉ p.1.1 ∪ p.1.2.1` and `k ∈ p.1.2.2`, then `wordProb = 0` so `μ p = 0`!
            have hμ1 : jointXYG P L p.1 = 0 := by
              unfold jointXYG LabelRule.wordProb
              rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [LabelRule.bitProb, hk1, hkg]), mul_zero]
            unfold μ resampledDist condIID2 at hnz
            split_ifs at hnz <;> simp [hμ1] at hnz
          apply hb
          rw [← hEq.1]
          simp only [tuple5Bit, toTuple5, Finset.mem_union, not_or] at hk1 hk2 ⊢
          simp [hk1.1, hk1.2, hk2.1, hk2.2, hkg]
        have hsum_all : ∑ b ∈ S.image (fun p => tuple5Bit k (toTuple5 p)),
            entTerm (pushforward S μ (fun p => (tuple5Bit k (toTuple5 p), fullPast p)) (b, h) / ph) = 0 := by
          apply Finset.sum_eq_zero; intro b _
          by_cases hb : b = (false, false, false, false, false)
          · subst hb
            -- Its pushforward equals `ph`, so `ph / ph = 1`, `entTerm 1 = 0`!
            have hpf_eq' : pushforward S μ (fun p => (tuple5Bit k (toTuple5 p), fullPast p))
                ((false, false, false, false, false), h) = ph := by
              have htot : ∑ x ∈ S.image (fun p => tuple5Bit k (toTuple5 p)),
                  pushforward S μ (fun p => (tuple5Bit k (toTuple5 p), fullPast p)) (x, h) = ph := by
                unfold ph pushforward
                rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => tuple5Bit k (toTuple5 p))
                  (t := S.image (fun p => tuple5Bit k (toTuple5 p)))
                  (fun p hp => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1)]
                apply Finset.sum_congr rfl; intro x _
                congr 1; ext p; simp only [Finset.mem_filter, Prod.mk.injEq, and_assoc]; tauto
              have hmem0 : (false, false, false, false, false) ∈ S.image (fun p => tuple5Bit k (toTuple5 p)) := by
                by_contra hnot
                have hz : ph = 0 := by
                  rw [← htot]
                  apply Finset.sum_eq_zero; intro x hx
                  exact hzero_bit x (fun heq => hnot (heq ▸ hx))
                exact hph hz
              rw [← htot, Finset.sum_eq_single (false, false, false, false, false)
                (fun x _ hne => hzero_bit x hne) (fun hn => absurd hmem0 hn)]
            rw [hpf_eq', div_self hph, entTerm_one]
          · rw [hzero_bit b hb, zero_div, entTerm_zero]
        rw [hsum_all, mul_zero]
    have hU_nn : ∀ U : SpaceXYG n × SpaceXYG n → Finset (Fin n),
        0 ≤ (if ph = 0 then 0 else ph * ∑ b ∈ S.image (fun p => decide (k ∈ U p)),
          entTerm (pushforward S μ (fun p => (decide (k ∈ U p), fullPast p)) (b, h) / ph)) := by
      intro U
      by_cases hph : ph = 0
      · simp [hph]
      · simp only [hph, ↓reduceIte]
        have hph_pos : 0 < ph := lt_of_le_of_ne (pushforward_nonneg hμ.1 _ h) (Ne.symm hph)
        apply mul_nonneg hph_pos.le
        apply Finset.sum_nonneg; intro b _
        apply entTerm_nonneg (div_nonneg (pushforward_nonneg hμ.1 _ _) hph_pos.le)
        rw [div_le_one hph_pos]
        unfold ph pushforward
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
            (Prod.mk.inj (Finset.mem_filter.mp hp).2).2⟩
        · intro p hp _; exact hμ.1 p (Finset.mem_filter.mp hp).1
    rw [hT5_zero]
    linarith [hU_nn (fun p => p.1.1 ∪ p.2.1), hU_nn (fun p => p.1.1 ∪ p.2.2.1),
      hU_nn (fun p => p.1.2.1 ∪ p.2.1), hU_nn (fun p => p.1.2.1 ∪ p.2.2.1)]
  -- Main case: `pJ1 > 0` (hence `ph > 0`, `z = pJ0 / ph < 1`, `1 - z = pJ1 / ph > 0`, `t = pJ0 / pJ1`)!
  · simp only [hpJ1, ↓reduceIte]
    have hpJ1_pos : 0 < pJ1 := lt_of_le_of_ne hpJ1_nn (Ne.symm hpJ1)
    have hph_pos : 0 < ph := by linarith
    have hph : ph ≠ 0 := hph_pos.ne'
    simp only [hph, ↓reduceIte]
    set z := pJ0 / ph
    have hz0 : 0 ≤ z := div_nonneg hpJ0_nn hph_pos.le
    have hz1 : z < 1 := (div_lt_one hph_pos).mpr (by linarith)
    have h1mz : 1 - z = pJ1 / ph := by simp only [z]; field_simp [hph]; linarith
    have ht_eq : z / (1 - z) = pJ0 / pJ1 := by rw [h1mz]; simp only [z]; field_simp [hph, hpJ1]
    -- Conditional law `ν` on `Fin 3 × Fin 3 × Bool` given `(J = 1, h)`
    let ν : Fin 3 × Fin 3 × Bool → ℝ := fun x =>
      pushforward S μ
        (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
          (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)),
          fullPast p))
        (true, x, h) / pJ1
    let q : Fin 5 → ℝ := fun c =>
      pushforward S μ
        (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
          stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1),
          fullPast p))
        (true, c, h) / pJ1
    have hν_nn : ∀ x, 0 ≤ ν x := fun x => div_nonneg (pushforward_nonneg hμ.1 _ _) hpJ1_pos.le
    have hν_sum : ∑ x : Fin 3 × Fin 3 × Bool, ν x = 1 := by
      dsimp only [ν]
      rw [← Finset.sum_div]
      have htot : ∑ x : Fin 3 × Fin 3 × Bool,
          pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
            (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)),
            fullPast p)) (true, x, h) = pJ1 := by
        unfold pJ1 pushforward
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun p : SpaceXYG n × SpaceXYG n =>
            (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)))
          (t := (Finset.univ : Finset (Fin 3 × Fin 3 × Bool))) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro x _
        congr 1; ext p; simp only [Finset.mem_filter, Prod.mk.injEq]; tauto
      rw [htot, div_self hpJ1]
    have hq_eq_pf : ∀ c : Fin 5,
        q c = pushforward Finset.univ ν (fun x => stateClass x.1 x.2.1) c := by
      intro c
      dsimp only [q, ν]; unfold pushforward
      rw [← Finset.sum_div]; congr 1
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun p : SpaceXYG n × SpaceXYG n =>
          (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)))
        (t := Finset.univ.filter (fun x : Fin 3 × Fin 3 × Bool => stateClass x.1 x.2.1 = c))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Prod.mk.inj (Prod.mk.inj (Finset.mem_filter.mp hp).2).2).1⟩)]
      apply Finset.sum_congr rfl; intro x hx
      congr 1; ext p; simp only [Finset.mem_filter, Prod.mk.injEq]
      have hxc : stateClass x.1 x.2.1 = c := (Finset.mem_filter.mp hx).2
      constructor
      · rintro ⟨⟨hpS, h1, _, h3⟩, h2⟩; exact ⟨hpS, h1, h2, h3⟩
      · rintro ⟨hpS, h1, h2, h3⟩; exact ⟨⟨hpS, h1, by rw [← h2] at hxc; exact hxc, h3⟩, h2⟩
    have hq_nn : ∀ c, 0 ≤ q c := fun c => div_nonneg (pushforward_nonneg hμ.1 _ _) hpJ1_pos.le
    have hq_sum : ∑ c : Fin 5, q c = 1 := by
      simp_rw [hq_eq_pf]
      have hpd := sum_pushforward_mul (Finset.univ : Finset (Fin 3 × Fin 3 × Bool))
        (Finset.univ : Finset (Fin 5)) ν (fun x => stateClass x.1 x.2.1) (fun _ => 1)
        (fun _ _ _ => Finset.mem_univ _)
      simpa [mul_one, hν_sum] using hpd
    -- Step 4a: Evaluate the 4 output-bit entropies `ph * h(z + (1 - z) q_i)`!
    have hU_bit : ∀ (U : SpaceXYG n × SpaceXYG n → Finset (Fin n)) (c : Fin 4)
        (hchar : ∀ p ∈ S, μ p ≠ 0 →
          (k ∉ U p ↔ (k ∉ p.1.1 ∪ p.1.2.1 ∨
            (k ∈ p.1.1 ∪ p.1.2.1 ∧ stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1) = c.castSucc)))),
        ∑ b ∈ S.image (fun p => decide (k ∈ U p)),
          entTerm (pushforward S μ (fun p => (decide (k ∈ U p), fullPast p)) (b, h) / ph) =
        FranklEntropy.binEnt (z + (1 - z) * q c.castSucc) := by
      intro U c hchar
      -- Embed into `{false, true}`
      have hsub : S.image (fun p => decide (k ∈ U p)) ⊆ ({false, true} : Finset Bool) := by
        intro b _; cases b <;> simp
      rw [Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by decide : false ≠ true)]
        set pf0 := pushforward S μ (fun p => (decide (k ∈ U p), fullPast p)) (false, h)
        set pf1 := pushforward S μ (fun p => (decide (k ∈ U p), fullPast p)) (true, h)
        have hpf_sum : pf0 + pf1 = ph := by
          unfold pf0 pf1 ph pushforward
          have hdisj : Disjoint
              (S.filter (fun p => (decide (k ∈ U p), fullPast p) = (false, h)))
              (S.filter (fun p => (decide (k ∈ U p), fullPast p) = (true, h))) := by
            rw [Finset.disjoint_left]; intro p hp1 hp2
            have h1 := (Prod.mk.inj (Finset.mem_filter.mp hp1).2).1
            have h2 := (Prod.mk.inj (Finset.mem_filter.mp hp2).2).1
            simp [h1] at h2
          rw [← Finset.sum_union hdisj]
          congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter, Prod.mk.injEq]
          cases decide (k ∈ U p) <;> tauto
        have hpf0_eq : pf0 = pJ0 + pJ1 * q c.castSucc := by
          have hq_cancel : pJ1 * q c.castSucc =
              pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
                stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1),
                fullPast p)) (true, c.castSucc, h) :=
            mul_div_cancel₀ _ hpJ1
          rw [hq_cancel]
          unfold pf0 pJ0 pushforward
          rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro p hp
          by_cases hμ0 : μ p = 0
          · simp [hμ0]
          · by_cases hfp : fullPast p = h
            · have hc_iff := hchar p hp hμ0
              by_cases hkU : k ∈ p.1.1 ∪ p.1.2.1
              · by_cases hsc : stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1) = c.castSucc
                · have hnotU : k ∉ U p := hc_iff.mpr (Or.inr ⟨hkU, hsc⟩)
                  simp [hfp, hkU, hsc, hnotU]
                · have hinU : k ∈ U p := by
                    by_contra hnot; rcases hc_iff.mp hnot with h | ⟨_, h⟩
                    · exact h hkU
                    · exact hsc h
                  simp [hfp, hkU, hsc, hinU]
              · have hnotU : k ∉ U p := hc_iff.mpr (Or.inl hkU)
                simp [hfp, hkU, hnotU]
            · simp [hfp]
        have hdiv0 : pf0 / ph = z + (1 - z) * q c.castSucc := by
          rw [hpf0_eq, h1mz]; simp only [z]; field_simp [hph]
        have hdiv1 : pf1 / ph = 1 - (z + (1 - z) * q c.castSucc) := by
          rw [← hdiv0]; field_simp [hph]; linarith
        rw [hdiv0, hdiv1]; rfl
      · intro b _ hnot
        have hpf0 : pushforward S μ (fun p => (decide (k ∈ U p), fullPast p)) (b, h) = 0 := by
          unfold pushforward
          apply Finset.sum_eq_zero; intro p hp
          exfalso; exact hnot (Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1,
            (Prod.mk.inj (Finset.mem_filter.mp hp).2).1⟩)
        rw [hpf0, zero_div, entTerm_zero]
    have hchar_all : ∀ p ∈ S, μ p ≠ 0 →
        (k ∉ p.1.1 ∪ p.2.1 ↔ (k ∉ p.1.1 ∪ p.1.2.1 ∨
          (k ∈ p.1.1 ∪ p.1.2.1 ∧ stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1) = (0 : Fin 4).castSucc))) ∧
        (k ∉ p.1.1 ∪ p.2.2.1 ↔ (k ∉ p.1.1 ∪ p.1.2.1 ∨
          (k ∈ p.1.1 ∪ p.1.2.1 ∧ stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1) = (1 : Fin 4).castSucc))) ∧
        (k ∉ p.1.2.1 ∪ p.2.1 ↔ (k ∉ p.1.1 ∪ p.1.2.1 ∨
          (k ∈ p.1.1 ∪ p.1.2.1 ∧ stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1) = (2 : Fin 4).castSucc))) ∧
        (k ∉ p.1.2.1 ∪ p.2.2.1 ↔ (k ∉ p.1.1 ∪ p.1.2.1 ∨
          (k ∈ p.1.1 ∪ p.1.2.1 ∧ stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1) = (3 : Fin 4).castSucc))) := by
      intro p _ hμ0
      have hUeq : p.1.1 ∪ p.1.2.1 = p.2.1 ∪ p.2.2.1 := (Prod.mk.inj (condIID2_Z_eq_of_ne_zero (Z := mapZG) hμ0)).1
      have hbool_eq : (decide (k ∈ p.1.1) || decide (k ∈ p.1.2.1)) =
          (decide (k ∈ p.2.1) || decide (k ∈ p.2.2.1)) := by
        have hdec_or : ∀ A B : Finset (Fin n),
            (decide (k ∈ A) || decide (k ∈ B)) = decide (k ∈ A ∪ B) := by
          intro A B; by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [Finset.mem_union, hA, hB]
        rw [hdec_or, hdec_or, hUeq]
      have hcb := yz_char_bool (decide (k ∈ p.1.1)) (decide (k ∈ p.1.2.1))
        (decide (k ∈ p.2.1)) (decide (k ∈ p.2.2.1)) hbool_eq
      rw [pairState_eq_boolPairState, pairState_eq_boolPairState]
      have hmem_or : ∀ A B : Finset (Fin n),
          (k ∈ A ∪ B ↔ (decide (k ∈ A) || decide (k ∈ B)) = true) ∧
          (k ∉ A ∪ B ↔ (!(decide (k ∈ A) || decide (k ∈ B))) = true) := by
        intro A B; by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [Finset.mem_union, hA, hB]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [(hmem_or _ _).2, (hmem_or p.1.1 p.1.2.1).2, (hmem_or p.1.1 p.1.2.1).1]; exact hcb.1
      · rw [(hmem_or _ _).2, (hmem_or p.1.1 p.1.2.1).2, (hmem_or p.1.1 p.1.2.1).1]; exact hcb.2.1
      · rw [(hmem_or _ _).2, (hmem_or p.1.1 p.1.2.1).2, (hmem_or p.1.1 p.1.2.1).1]; exact hcb.2.2.1
      · rw [(hmem_or _ _).2, (hmem_or p.1.1 p.1.2.1).2, (hmem_or p.1.1 p.1.2.1).1]; exact hcb.2.2.2
    rw [hU_bit _ 0 (fun p hp h => (hchar_all p hp h).1),
        hU_bit _ 1 (fun p hp h => (hchar_all p hp h).2.1),
        hU_bit _ 2 (fun p hp h => (hchar_all p hp h).2.2.1),
        hU_bit _ 3 (fun p hp h => (hchar_all p hp h).2.2.2)]
    -- Step 4b: Evaluate `H(tuple5Bit k | fullPast = h) = binEnt z + (1 - z) * entropy univ ν`!
    have hT5_bit :
        ∑ b ∈ S.image (fun p => tuple5Bit k (toTuple5 p)),
          entTerm (pushforward S μ (fun p => (tuple5Bit k (toTuple5 p), fullPast p)) (b, h) / ph) =
        FranklEntropy.binEnt z + (1 - z) * entropy Finset.univ ν := by
      let enc := encBit
      have henc_inj : Function.Injective enc := encBit_inj
      have hpf_supp : ∀ p ∈ S, μ p ≠ 0 →
          tuple5Bit k (toTuple5 p) =
            if k ∈ p.1.1 ∪ p.1.2.1 then
              enc (some (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)))
            else enc none := by
        intro p _ hμ0
        have hZG := condIID2_Z_eq_of_ne_zero (Z := mapZG) hμ0
        simp only [mapZG, Prod.mk.injEq] at hZG
        by_cases hk : k ∈ p.1.1 ∪ p.1.2.1
        · simp only [hk, ↓reduceIte, tuple5Bit, toTuple5, enc]
          rw [pairState_eq_boolPairState, pairState_eq_boolPairState]
          have hdec_or : ∀ A B : Finset (Fin n),
              (decide (k ∈ A) || decide (k ∈ B)) = decide (k ∈ A ∪ B) := by
            intro A B; by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [Finset.mem_union, hA, hB]
          have hbool_eq : (decide (k ∈ p.1.1) || decide (k ∈ p.1.2.1)) =
              (decide (k ∈ p.2.1) || decide (k ∈ p.2.2.1)) := by
            rw [hdec_or, hdec_or, hZG.1]
          have hbt : (decide (k ∈ p.1.1) || decide (k ∈ p.1.2.1)) = true := by
            rw [hdec_or]; simp [hk]
          exact yz_enc_bool _ _ _ _ _ hbool_eq hbt
        · have hk2 : k ∉ p.2.1 ∪ p.2.2.1 := by rwa [← hZG.1]
          have hkg : k ∉ p.1.2.2 := by
            intro hkg
            have hμ1 : jointXYG P L p.1 = 0 := by
              unfold jointXYG LabelRule.wordProb
              rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [LabelRule.bitProb, hk, hkg]), mul_zero]
            unfold μ resampledDist condIID2 at hμ0
            split_ifs at hμ0 <;> simp [hμ1] at hμ0
          simp only [Finset.mem_union, not_or] at hk hk2
          simp [hk, hk2.1, hk2.2, hkg, tuple5Bit, toTuple5, enc, encBit]
      have hpf_none : pushforward S μ (fun p => (tuple5Bit k (toTuple5 p), fullPast p)) (enc none, h) = pJ0 := by
        unfold pJ0 pushforward
        rw [Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro p hp
        by_cases hμ0 : μ p = 0
        · simp [hμ0]
        · dsimp only
          simp only [hpf_supp p hp hμ0]
          by_cases hk : k ∈ p.1.1 ∪ p.1.2.1
          · have hne : enc (some (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2))) ≠ enc none :=
              fun hEq => by cases henc_inj hEq
            simp [hk, hne]
          · simp [hk]
      have hpf_some : ∀ x : Fin 3 × Fin 3 × Bool,
          pushforward S μ (fun p => (tuple5Bit k (toTuple5 p), fullPast p)) (enc (some x), h) =
            pJ1 * ν x := by
        intro x
        rw [mul_div_cancel₀ _ hpJ1]
        unfold pushforward
        rw [Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro p hp
        by_cases hμ0 : μ p = 0
        · simp [hμ0]
        · dsimp only
          simp only [hpf_supp p hp hμ0]
          by_cases hk : k ∈ p.1.1 ∪ p.1.2.1
          · simp only [hk, ↓reduceIte, Prod.mk.injEq, decide_true, true_and]
            have hiff : enc (some (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2))) = enc (some x) ↔
                (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)) = x := by
              constructor
              · intro hEq; exact Option.some.inj (henc_inj hEq)
              · intro hEq; rw [hEq]
            by_cases hfp : fullPast p = h
            · by_cases hx : (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)) = x
              · simp [hfp, hx, hiff]
              · simp [hfp, hx, hiff]
            · simp [hfp]
          · have hne : enc none ≠ enc (some x) := fun hEq => by cases henc_inj hEq
            simp [hk, hne]
      -- Any `b` outside `Finset.univ.image enc` has pushforward `0`!
      have hpf_out : ∀ b, b ∉ (Finset.univ : Finset (Option (Fin 3 × Fin 3 × Bool))).image enc →
          pushforward S μ (fun p => (tuple5Bit k (toTuple5 p), fullPast p)) (b, h) = 0 := by
        intro b hnot
        unfold pushforward
        apply Finset.sum_eq_zero; intro p hp
        by_contra hμ0
        rcases Finset.mem_filter.mp hp with ⟨hpS, hEq⟩
        have hb : tuple5Bit k (toTuple5 p) = b := (Prod.mk.inj hEq).1
        rw [hpf_supp p hpS hμ0] at hb
        apply hnot
        split_ifs at hb
        · exact Finset.mem_image.mpr ⟨some _, Finset.mem_univ _, hb⟩
        · exact Finset.mem_image.mpr ⟨none, Finset.mem_univ _, hb⟩
      have hsum_enc : ∑ b ∈ S.image (fun p => tuple5Bit k (toTuple5 p)),
          entTerm (pushforward S μ (fun p => (tuple5Bit k (toTuple5 p), fullPast p)) (b, h) / ph) =
          ∑ o : Option (Fin 3 × Fin 3 × Bool),
            entTerm (pushforward S μ (fun p => (tuple5Bit k (toTuple5 p), fullPast p)) (enc o, h) / ph) := by
        have h1 : ∑ b ∈ S.image (fun p => tuple5Bit k (toTuple5 p)),
            entTerm (pushforward S μ (fun p => (tuple5Bit k (toTuple5 p), fullPast p)) (b, h) / ph) =
            ∑ b ∈ (Finset.univ : Finset (Bool × Bool × Bool × Bool × Bool)),
              entTerm (pushforward S μ (fun p => (tuple5Bit k (toTuple5 p), fullPast p)) (b, h) / ph) := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro b _ hnot
          have h0 : pushforward S μ (fun p => (tuple5Bit k (toTuple5 p), fullPast p)) (b, h) = 0 := by
            unfold pushforward; apply Finset.sum_eq_zero; intro p hp
            exfalso; exact hnot (Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1,
              (Prod.mk.inj (Finset.mem_filter.mp hp).2).1⟩)
          rw [h0, zero_div, entTerm_zero]
        have h2 : ∑ b ∈ (Finset.univ : Finset (Bool × Bool × Bool × Bool × Bool)),
            entTerm (pushforward S μ (fun p => (tuple5Bit k (toTuple5 p), fullPast p)) (b, h) / ph) =
            ∑ b ∈ (Finset.univ : Finset (Option (Fin 3 × Fin 3 × Bool))).image enc,
              entTerm (pushforward S μ (fun p => (tuple5Bit k (toTuple5 p), fullPast p)) (b, h) / ph) := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro b _ hnot; rw [hpf_out b hnot, zero_div, entTerm_zero]
        rw [h1, h2, Finset.sum_image (fun x _ y _ h => henc_inj h)]
      rw [hsum_enc, Fintype.sum_option, hpf_none]
      simp_rw [hpf_some]
      have hmul_ent : ∀ x : Fin 3 × Fin 3 × Bool,
          entTerm (pJ1 * ν x / ph) = ν x * entTerm (1 - z) + (1 - z) * entTerm (ν x) := by
        intro x
        have heq : pJ1 * ν x / ph = (1 - z) * ν x := by rw [h1mz]; ring
        rw [heq]
        have h1mz_pos : 0 < 1 - z := by linarith
        by_cases hν0 : ν x = 0
        · simp [hν0, entTerm_zero]
        · have hνp : 0 < ν x := lt_of_le_of_ne (hν_nn x) (Ne.symm hν0)
          rw [entTerm_eq_of_pos (mul_pos h1mz_pos hνp), entTerm_eq_of_pos h1mz_pos,
            entTerm_eq_of_pos hνp, Real.log_mul h1mz_pos.ne' hνp.ne']
          ring
      simp_rw [hmul_ent, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hν_sum, one_mul]
      unfold FranklEntropy.binEnt entropy
      change entTerm z + (entTerm (1 - z) + (1 - z) * ∑ x, entTerm (ν x)) =
        (entTerm z + entTerm (1 - z)) + (1 - z) * ∑ x, entTerm (ν x)
      ring
    rw [hT5_bit]
    -- Step 4c: Combine `∑_{i<4} binEnt(...)`, `- 3 * (binEnt z + (1-z) H(ν))`, and `3 * E[-log ν₀]`!
    have h4sum := sum_four_binEnt_mix hz0 hz1 q hq_nn hq_sum
    rw [ht_eq, Fin.sum_univ_four] at h4sum
    have hph1mz : ph * (1 - z) = pJ1 := by rw [h1mz]; exact mul_div_cancel₀ pJ1 hph
    -- Apply Data-Processing Inequality (`klDiv_pushforward_le`) to `ν` and `ν₀`!
    have hν_abs : ∀ x ∈ (Finset.univ : Finset (Fin 3 × Fin 3 × Bool)),
        0 < ν x → 0 < L.nu0 k h.1 h.2.1 h.2.2.1 h.2.2.2.1 x := by
      intro x _ hνp
      -- Since `ν x > 0`, some `p ∈ S` has `μ p > 0`, `k ∈ p.1.1 ∪ p.1.2.1`, `fullPast p = h`, and state `x`!
      have hex : ∃ p ∈ S.filter (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
          (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)),
          fullPast p) = (true, x, h)), 0 < μ p := by
        by_contra hno
        have hz : pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
            (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)),
            fullPast p)) (true, x, h) = 0 := by
          unfold pushforward
          apply Finset.sum_eq_zero; intro p hp
          exact le_antisymm (not_lt.mp (fun hpos => hno ⟨p, hp, hpos⟩))
            (hμ.1 p (Finset.mem_filter.mp hp).1)
        dsimp only [ν] at hνp
        rw [hz, zero_div] at hνp
        exact lt_irrefl 0 hνp
      obtain ⟨p, hp, hμp⟩ := hex
      rcases Finset.mem_filter.mp hp with ⟨hpS, hEq⟩
      simp only [Prod.mk.injEq, decide_eq_true_eq] at hEq
      rcases hEq with ⟨hk1, hx_eq, hfp⟩
      have hZG := condIID2_Z_eq_of_ne_zero hμp.ne'
      simp only [mapZG, Prod.mk.injEq] at hZG
      have hk2 : k ∈ p.2.1 ∪ p.2.2.1 := hZG.1 ▸ hk1
      have hμ12 : jointXYG P L p.1 ≠ 0 ∧ jointXYG P L p.2 ≠ 0 := by
        unfold μ resampledDist condIID2 at hμp
        split_ifs at hμp with hc
        · exact ⟨fun h => by simp [h] at hμp, fun h => by simp [h] at hμp⟩
        · simp at hμp
      have hR1 : 0 < L.R k (decide (k ∈ p.1.2.2))
          (finPrefix k.val p.1.1) (finPrefix k.val p.1.2.1) (pairState k p.1.1 p.1.2.1) := by
        have hbp : L.bitProb k p.1.1 p.1.2.1 (decide (k ∈ p.1.2.2)) ≠ 0 := by
          intro h0; apply hμ12.1; unfold jointXYG LabelRule.wordProb
          rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, mul_zero]
        rcases Finset.mem_product.mp (Finset.mem_product.mp hpS).1 with ⟨hX1, hY1G1⟩
        rcases Finset.mem_product.mp hY1G1 with ⟨hY1, _⟩
        have hP1 : 0 < P p.1.1 := lt_of_le_of_ne (hP.1 _ hX1) (Ne.symm fun h => hμ12.1 (by simp [jointXYG, h]))
        have hP2 : 0 < P p.1.2.1 := lt_of_le_of_ne (hP.1 _ hY1) (Ne.symm fun h => hμ12.1 (by simp [jointXYG, h]))
        have hrm := hadm _ hX1 _ hY1 hP1 hP2 k hk1
        simp only [LabelRule.bitProb, hk1, ↓reduceIte, hrm.ne'] at hbp
        by_contra hle
        exact hbp (by simp [le_antisymm (not_lt.mp hle) (L.hR_nn _ _ _ _ _)])
      have hR2 : 0 < L.R k (decide (k ∈ p.1.2.2))
          (finPrefix k.val p.2.1) (finPrefix k.val p.2.2.1) (pairState k p.2.1 p.2.2.1) := by
        have hbp : L.bitProb k p.2.1 p.2.2.1 (decide (k ∈ p.2.2.2)) ≠ 0 := by
          intro h0; apply hμ12.2; unfold jointXYG LabelRule.wordProb
          rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, mul_zero]
        rcases Finset.mem_product.mp (Finset.mem_product.mp hpS).2 with ⟨hX2, hY2G2⟩
        rcases Finset.mem_product.mp hY2G2 with ⟨hY2, _⟩
        have hP1 : 0 < P p.2.1 := lt_of_le_of_ne (hP.1 _ hX2) (Ne.symm fun h => hμ12.2 (by simp [jointXYG, h]))
        have hP2 : 0 < P p.2.2.1 := lt_of_le_of_ne (hP.1 _ hY2) (Ne.symm fun h => hμ12.2 (by simp [jointXYG, h]))
        have hrm := hadm _ hX2 _ hY2 hP1 hP2 k hk2
        simp only [LabelRule.bitProb, hk2, ↓reduceIte, hrm.ne'] at hbp
        rw [← hZG.2] at hbp
        by_contra hle
        exact hbp (by simp [le_antisymm (not_lt.mp hle) (L.hR_nn _ _ _ _ _)])
      rw [← hx_eq]
      have h1 : finPrefix k.val p.1.1 = h.1 := by rw [← hfp]; rfl
      have h2 : finPrefix k.val p.1.2.1 = h.2.1 := by rw [← hfp]; rfl
      have h3 : finPrefix k.val p.2.1 = h.2.2.1 := by rw [← hfp]; rfl
      have h4 : finPrefix k.val p.2.2.1 = h.2.2.2.1 := by rw [← hfp]; rfl
      rw [← h1, ← h2, ← h3, ← h4]
      unfold LabelRule.nu0
      exact mul_pos (mul_pos (L.hlam_pos k _) hR1) hR2
    have hdp := klDiv_pushforward_le (Finset.univ : Finset (Fin 3 × Fin 3 × Bool))
      (Finset.univ : Finset (Fin 5)) (fun x => stateClass x.1 x.2.1)
      (fun _ _ => Finset.mem_univ _) ν (L.nu0 k h.1 h.2.1 h.2.2.1 h.2.2.2.1)
      (fun x _ => hν_nn x) (fun x _ => L.nu0_nn k _ _ _ _ x) hν_abs
    have hkl_q : klDiv Finset.univ (pushforward Finset.univ ν (fun x => stateClass x.1 x.2.1))
        (pushforward Finset.univ (L.nu0 k h.1 h.2.1 h.2.2.1 h.2.2.2.1) (fun x => stateClass x.1 x.2.1)) =
        yzKL5 q (L.rho5 k h.1 h.2.1 h.2.2.1 h.2.2.2.1) := by
      unfold klDiv yzKL5
      apply Finset.sum_congr rfl; intro c _
      rw [← hq_eq_pf c, L.pushforward_nu0_eq_rho5]
    rw [hkl_q] at hdp
    -- Rewrite `pJ1 * klDiv univ ν ν₀ = -pJ1 * entropy univ ν + ∑ x, (pJ1 * ν x) * (-log (ν₀ x))`
    have hkl_expand : pJ1 * klDiv Finset.univ ν (L.nu0 k h.1 h.2.1 h.2.2.1 h.2.2.2.1) =
        -pJ1 * entropy Finset.univ ν +
        ∑ x : Fin 3 × Fin 3 × Bool,
          pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
            (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)),
            fullPast p)) (true, x, h) *
            (-Real.log (L.nu0 k h.1 h.2.1 h.2.2.1 h.2.2.2.1 x)) := by
      unfold klDiv entropy
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      have hmul_ν : pJ1 * ν x =
          pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
            (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)),
            fullPast p)) (true, x, h) := mul_div_cancel₀ _ hpJ1
      rw [← hmul_ν]
      by_cases hν0 : ν x = 0
      · simp [hν0, entTerm_zero]
      · have hνp : 0 < ν x := lt_of_le_of_ne (hν_nn x) (Ne.symm hν0)
        have hν0p : 0 < L.nu0 k h.1 h.2.1 h.2.2.1 h.2.2.2.1 x := hν_abs x (Finset.mem_univ x) hνp
        simp only [hν0, ↓reduceIte, entTerm_eq_of_pos hνp, Real.log_div hνp.ne' hν0p.ne']
        ring
    have hdp_mul : pJ1 * yzKL5 q (L.rho5 k h.1 h.2.1 h.2.2.1 h.2.2.2.1) ≤
        pJ1 * klDiv Finset.univ ν (L.nu0 k h.1 h.2.1 h.2.2.1 h.2.2.2.1) :=
      mul_le_mul_of_nonneg_left hdp hpJ1_pos.le
    -- Combine! Notice `ph * (3 * binEnt z) - 3 * ph * binEnt z = 0`!
    have hcomb :
        ph * FranklEntropy.binEnt (z + (1 - z) * q 0) +
        ph * FranklEntropy.binEnt (z + (1 - z) * q 1) +
        ph * FranklEntropy.binEnt (z + (1 - z) * q 2) +
        ph * FranklEntropy.binEnt (z + (1 - z) * q 3) -
        3 * (ph * (FranklEntropy.binEnt z + (1 - z) * entropy Finset.univ ν)) +
        3 * (∑ x : Fin 3 × Fin 3 × Bool,
          pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
            (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)),
            fullPast p)) (true, x, h) *
            (-Real.log (L.nu0 k h.1 h.2.1 h.2.2.1 h.2.2.2.1 x))) =
        pJ1 * yzW (pJ0 / pJ1) q +
        3 * (pJ1 * klDiv Finset.univ ν (L.nu0 k h.1 h.2.1 h.2.2.1 h.2.2.2.1)) := by
      rw [hkl_expand]
      have hsum_ph : ph * FranklEntropy.binEnt (z + (1 - z) * q 0) +
          ph * FranklEntropy.binEnt (z + (1 - z) * q 1) +
          ph * FranklEntropy.binEnt (z + (1 - z) * q 2) +
          ph * FranklEntropy.binEnt (z + (1 - z) * q 3) =
          ph * (3 * FranklEntropy.binEnt z + (1 - z) * yzW (pJ0 / pJ1) q) := by
        have hcs0 : q (Fin.castSucc (0 : Fin 4)) = q 0 := rfl
        have hcs1 : q (Fin.castSucc (1 : Fin 4)) = q 1 := rfl
        have hcs2 : q (Fin.castSucc (2 : Fin 4)) = q 2 := rfl
        have hcs3 : q (Fin.castSucc (3 : Fin 4)) = q 3 := rfl
        rw [hcs0, hcs1, hcs2, hcs3] at h4sum
        rw [← h4sum]; ring
      rw [hsum_ph]
      calc ph * (3 * FranklEntropy.binEnt z + (1 - z) * yzW (pJ0 / pJ1) q) -
            3 * (ph * (FranklEntropy.binEnt z + (1 - z) * entropy Finset.univ ν)) +
            3 * ∑ x : Fin 3 × Fin 3 × Bool,
              pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
                (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)),
                fullPast p)) (true, x, h) *
                (-Real.log (L.nu0 k h.1 h.2.1 h.2.2.1 h.2.2.2.1 x))
          = (ph * (1 - z)) * yzW (pJ0 / pJ1) q +
            3 * (-(ph * (1 - z)) * entropy Finset.univ ν +
              ∑ x : Fin 3 × Fin 3 × Bool,
                pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
                  (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)),
                  fullPast p)) (true, x, h) *
                  (-Real.log (L.nu0 k h.1 h.2.1 h.2.2.1 h.2.2.2.1 x))) := by ring
        _ = pJ1 * yzW (pJ0 / pJ1) q +
            3 * (-pJ1 * entropy Finset.univ ν +
              ∑ x : Fin 3 × Fin 3 × Bool,
                pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
                  (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)),
                  fullPast p)) (true, x, h) *
                  (-Real.log (L.nu0 k h.1 h.2.1 h.2.2.1 h.2.2.2.1 x))) := by rw [hph1mz]
    change pJ1 * (yzW (pJ0 / pJ1) q + 3 * yzKL5 q (L.rho5 k h.1 h.2.1 h.2.2.1 h.2.2.2.1)) ≤
      ph * FranklEntropy.binEnt (z + (1 - z) * q 0) +
      ph * FranklEntropy.binEnt (z + (1 - z) * q 1) +
      ph * FranklEntropy.binEnt (z + (1 - z) * q 2) +
      ph * FranklEntropy.binEnt (z + (1 - z) * q 3) -
      3 * (ph * (FranklEntropy.binEnt z + (1 - z) * entropy Finset.univ ν)) +
      3 * ∑ x : Fin 3 × Fin 3 × Bool,
        pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
          (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)),
          fullPast p)) (true, x, h) *
          (-Real.log (L.nu0 k h.1 h.2.1 h.2.2.1 h.2.2.2.1 x))
    linarith

/-- **Yang–Zhang Lemma 2 (`hexagon:2612.01413v1`, Eq. 2.1)**:
For ANY distribution `P` on `F : Finset (Finset (Fin n))` and ANY admissible `LabelRule L`:
`H(U₁₁) + H(U₁₂) + H(U₂₁) + H(U₂₂) + 3 H(Z) - 7 H(X) ≥ ∑ k : Fin n, deltaCoord F P L k`! -/
theorem yang_zhang_lemma2 {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (L : LabelRule n) (hadm : L.Admissible F P) :
    let S := suppXYG F ×ˢ suppXYG F
    let μ := resampledDist F P L
    rvEntropy S μ (fun p => p.1.1 ∪ p.2.1) +
    rvEntropy S μ (fun p => p.1.1 ∪ p.2.2.1) +
    rvEntropy S μ (fun p => p.1.2.1 ∪ p.2.1) +
    rvEntropy S μ (fun p => p.1.2.1 ∪ p.2.2.1) +
    3 * rvEntropy S μ (fun p => p.1.1 ∪ p.1.2.1) -
    7 * entropy F P ≥
      ∑ k : Fin n, deltaCoord F P L k := by
  intro S μ
  have hμ := isProbDist_resampledDist F P hP L
  have hμ_XYG := isProbDist_jointXYG F P hP L
  -- Step 1: Derive Yang–Zhang Eq. (2.3) directly from `condIID2`!
  have hH_XY : rvEntropy (suppXYG F) (jointXYG P L) (fun ω => (ω.1, ω.2.1)) = 2 * entropy F P := by
    have hprod := entropy_prod_eq_add F F P P hP hP
    have himg : (suppXYG F).image (fun ω => (ω.1, ω.2.1)) = F ×ˢ F := by
      ext ⟨X, Y⟩
      simp only [Finset.mem_image, suppXYG, Finset.mem_product, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨a, b, c⟩, ⟨ha, hb⟩, hEq⟩
        simp only [Prod.mk.injEq] at hEq; exact ⟨hEq.1 ▸ ha, hEq.2 ▸ hb⟩
      · rintro ⟨hX, hY⟩; exact ⟨(X, Y, ∅), ⟨hX, hY⟩, rfl⟩
    unfold rvEntropy
    rw [himg]
    have hcongr : entropy (F ×ˢ F) (pushforward (suppXYG F) (jointXYG P L) (fun ω => (ω.1, ω.2.1))) =
        entropy (F ×ˢ F) (fun p => P p.1 * P p.2) := by
      apply entropy_congr
      intro ⟨X, Y⟩ hXY
      rcases Finset.mem_product.mp hXY with ⟨hX, hY⟩
      unfold pushforward
      have hf : (suppXYG F).filter (fun ω => (ω.1, ω.2.1) = (X, Y)) =
          ({X} : Finset _) ×ˢ (({Y} : Finset _) ×ˢ (Finset.univ : Finset (Finset (Fin n)))) := by
        ext ⟨a, b, c⟩
        simp only [Finset.mem_filter, suppXYG, Finset.mem_product, Finset.mem_univ,
          Finset.mem_singleton, Prod.mk.injEq, and_true]
        constructor
        · rintro ⟨_, rfl, rfl⟩; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨hX, hY⟩, rfl, rfl⟩
      rw [hf, Finset.sum_product, Finset.sum_singleton, Finset.sum_product, Finset.sum_singleton]
      unfold jointXYG
      dsimp only
      rw [← Finset.mul_sum, L.wordProb_sum, mul_one]
    rw [hcongr, hprod]; ring
  have hH_Z_same : rvEntropy S μ (fun p => p.1.1 ∪ p.1.2.1) =
      rvEntropy (suppXYG F) (jointXYG P L) (fun ω => ω.1 ∪ ω.2.1) := by
    have hZ_pf : ∀ Z, pushforward S μ (fun p => p.1.1 ∪ p.1.2.1) Z =
        pushforward (suppXYG F) (jointXYG P L) (fun ω => ω.1 ∪ ω.2.1) Z := by
      intro Z
      unfold pushforward
      have hf : S.filter (fun p => p.1.1 ∪ p.1.2.1 = Z) =
          ((suppXYG F).filter (fun ω => ω.1 ∪ ω.2.1 = Z)) ×ˢ suppXYG F := by
        ext ⟨a, b⟩; simp only [S, Finset.mem_filter, Finset.mem_product]; tauto
      rw [hf, Finset.sum_product]
      apply Finset.sum_congr rfl; intro a ha
      exact condIID2_sum_snd (suppXYG F) (jointXYG P L) mapZG hμ_XYG.1 a (Finset.mem_filter.mp ha).1
    have himg : S.image (fun p => p.1.1 ∪ p.1.2.1) = (suppXYG F).image (fun ω => ω.1 ∪ ω.2.1) := by
      ext Z; simp only [Finset.mem_image, S, Finset.mem_product]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨(a, a), ⟨ha, ha⟩, rfl⟩
    unfold rvEntropy entropy
    rw [himg]; apply Finset.sum_congr rfl; intro Z _; rw [hZ_pf Z]
  -- Eq. (2.3): `H(toTuple5) = 4 H(X) + 2 H(G | X, Y) - H(Z) - H(G | Z)`!
  have hEq23 : rvEntropy S μ toTuple5 =
      4 * entropy F P +
      2 * condEntropy (suppXYG F) (jointXYG P L) (fun ω => ω.2.2) (fun ω => (ω.1, ω.2.1)) -
      rvEntropy S μ (fun p => p.1.1 ∪ p.1.2.1) -
      condEntropy (suppXYG F) (jointXYG P L) (fun ω => ω.2.2) (fun ω => ω.1 ∪ ω.2.1) := by
    -- First show `rvEntropy S μ toTuple5 = rvEntropy S μ id` (since `p.1.2.2 = p.2.2.2` on support!)
    have hT5_eq_id : rvEntropy S μ toTuple5 = rvEntropy S μ id := by
      -- Every `(ωA, ωB)` with `μ(ωA, ωB) ≠ 0` has `ωA.2.2 = ωB.2.2`, so `toTuple5` is injective on support!
      let inv5 : Tuple5 n → SpaceXYG n × SpaceXYG n := fun t =>
        ((t.1, t.2.1, t.2.2.2.2), (t.2.2.1, t.2.2.2.1, t.2.2.2.2))
      have hpf_t5 : ∀ t, pushforward S μ toTuple5 t =
          if inv5 t ∈ S ∧ (inv5 t).1.1 ∪ (inv5 t).1.2.1 = (inv5 t).2.1 ∪ (inv5 t).2.2.1 then
            μ (inv5 t) else 0 := by
        intro t
        unfold pushforward
        split_ifs with hc
        · have honly : ∀ p ∈ S.filter (fun p => toTuple5 p = t),
              p ≠ inv5 t → μ p = 0 := by
            intro p hp hne
            by_contra h0
            have hZG := condIID2_Z_eq_of_ne_zero h0
            simp only [mapZG, Prod.mk.injEq] at hZG
            have ht := (Finset.mem_filter.mp hp).2
            rcases p with ⟨⟨a1, a2, g1⟩, ⟨b1, b2, g2⟩⟩
            simp only [toTuple5] at ht
            subst ht
            apply hne
            simp only [inv5, Prod.mk.injEq, true_and]
            exact hZG.2.symm
          have hmem : inv5 t ∈ S.filter (fun p => toTuple5 p = t) :=
            Finset.mem_filter.mpr ⟨hc.1, by rcases t with ⟨a, b, c, d, e⟩; rfl⟩
          rw [Finset.sum_eq_single (inv5 t) (fun p hp hne => honly p hp hne) (fun h => absurd hmem h)]
        · apply Finset.sum_eq_zero; intro p hp
          by_contra h0
          have hZG := condIID2_Z_eq_of_ne_zero h0
          simp only [mapZG, Prod.mk.injEq] at hZG
          have ht := (Finset.mem_filter.mp hp).2
          have hp_eq : p = inv5 t := by
            rcases p with ⟨⟨a1, a2, g1⟩, ⟨b1, b2, g2⟩⟩
            simp only [toTuple5] at ht; subst ht
            simp only [inv5, Prod.mk.injEq, true_and]
            exact hZG.2.symm
          exact hc ⟨hp_eq ▸ (Finset.mem_filter.mp hp).1, hp_eq ▸ hZG.1⟩
      -- Compare `rvEntropy S μ toTuple5` and `rvEntropy S μ id` directly via `inv5`
      have hsub : S.image toTuple5 ⊆ (S.image toTuple5) := Subset.rfl
      have hLHS : rvEntropy S μ toTuple5 = ∑ p ∈ S, entTerm (μ p) := by
        -- Sum over `t ∈ S.image toTuple5` equals sum over `p ∈ S` because `toTuple5` maps `supp(μ)` bijectively!
        have hsum_id : ∑ p ∈ S, entTerm (μ p) =
            ∑ t ∈ S.image toTuple5, ∑ p ∈ S.filter (fun p => toTuple5 p = t), entTerm (μ p) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := toTuple5) (t := S.image toTuple5)
            (fun p hp => Finset.mem_image_of_mem toTuple5 hp)]
        rw [hsum_id]
        unfold rvEntropy entropy
        apply Finset.sum_congr rfl; intro t _
        rw [hpf_t5 t]
        split_ifs with hc
        · have hmem : inv5 t ∈ S.filter (fun p => toTuple5 p = t) :=
            Finset.mem_filter.mpr ⟨hc.1, by rcases t with ⟨a, b, c, d, e⟩; rfl⟩
          rw [Finset.sum_eq_single (inv5 t)]
          · intro p hp hne
            have h0 : μ p = 0 := by
              by_contra hnz
              have hZG := condIID2_Z_eq_of_ne_zero hnz
              simp only [mapZG, Prod.mk.injEq] at hZG
              have ht := (Finset.mem_filter.mp hp).2
              rcases p with ⟨⟨a1, a2, g1⟩, ⟨b1, b2, g2⟩⟩
              simp only [toTuple5] at ht; subst ht
              exact hne (by simp only [inv5, Prod.mk.injEq, true_and]; exact hZG.2.symm)
            simp [h0, entTerm_zero]
          · exact fun h => absurd hmem h
        · rw [entTerm_zero]
          symm; apply Finset.sum_eq_zero; intro p hp
          have h0 : μ p = 0 := by
            by_contra hnz
            have hZG := condIID2_Z_eq_of_ne_zero hnz
            simp only [mapZG, Prod.mk.injEq] at hZG
            have ht := (Finset.mem_filter.mp hp).2
            have hp_eq : p = inv5 t := by
              rcases p with ⟨⟨a1, a2, g1⟩, ⟨b1, b2, g2⟩⟩
              simp only [toTuple5] at ht; subst ht
              simp only [inv5, Prod.mk.injEq, true_and]
              exact hZG.2.symm
            exact hc ⟨hp_eq ▸ (Finset.mem_filter.mp hp).1, hp_eq ▸ hZG.1⟩
          simp [h0, entTerm_zero]
      have hRHS : rvEntropy S μ id = ∑ p ∈ S, entTerm (μ p) := by
        unfold rvEntropy entropy
        rw [Finset.image_id]
        apply Finset.sum_congr rfl; intro p hp
        congr 1; unfold pushforward
        have hf : S.filter (fun x => id x = p) = {p} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton, id_eq]
          constructor
          · rintro ⟨_, rfl⟩; rfl
          · rintro rfl; exact ⟨hp, rfl⟩
        rw [hf, Finset.sum_singleton]
      rw [hLHS, hRHS]
    -- Now compute `rvEntropy S μ id = rvEntropy S μ (mapZG ∘ Prod.fst) + condEntropy S μ id (mapZG ∘ Prod.fst)`!
    have hpair_S := rvEntropy_pair_eq_add_condEntropy S μ id (fun p => mapZG p.1) hμ
    have hid_pair : rvEntropy S μ (fun p => (id p, mapZG p.1)) = rvEntropy S μ id :=
      rvEntropy_pair_of_deterministic S μ id (fun p => mapZG p.1)
    have hcond_2 : condEntropy S μ id (fun p => mapZG p.1) =
        2 * condEntropy (suppXYG F) (jointXYG P L) id mapZG :=
      condIID2_condEntropy_eq_two_mul (suppXYG F) (jointXYG P L) mapZG hμ_XYG
    have hZG_ent : rvEntropy S μ (fun p => mapZG p.1) =
        rvEntropy (suppXYG F) (jointXYG P L) mapZG := by
      have himg : S.image (fun p => mapZG p.1) = (suppXYG F).image mapZG := by
        ext z; simp only [Finset.mem_image, S, Finset.mem_product]
        constructor
        · rintro ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨(a, a), ⟨ha, ha⟩, rfl⟩
      unfold rvEntropy entropy
      rw [himg]; apply Finset.sum_congr rfl; intro z _
      change entTerm (pushforward (suppXYG F ×ˢ suppXYG F)
        (condIID2 (suppXYG F) (jointXYG P L) mapZG) (fun p => mapZG p.1) z) = _
      rw [condIID2_Z_marginal (suppXYG F) (jointXYG P L) mapZG hμ_XYG.1 z]
    -- Expand `condEntropy (suppXYG F) (jointXYG P L) id mapZG = H(X, Y, G) - H(Z, G)`
    have hpair_XYG := rvEntropy_pair_eq_add_condEntropy (suppXYG F) (jointXYG P L) id mapZG hμ_XYG
    have hid_XYG : rvEntropy (suppXYG F) (jointXYG P L) (fun ω => (id ω, mapZG ω)) =
        rvEntropy (suppXYG F) (jointXYG P L) id :=
      rvEntropy_pair_of_deterministic (suppXYG F) (jointXYG P L) id mapZG
    -- `H(X, Y, G) = H(X, Y) + H(G | X, Y)`
    have hXYG_chain := rvEntropy_pair_eq_add_condEntropy (suppXYG F) (jointXYG P L)
      (fun ω => ω.2.2) (fun ω => (ω.1, ω.2.1)) hμ_XYG
    have hXYG_bij : rvEntropy (suppXYG F) (jointXYG P L) (fun ω => (ω.2.2, (ω.1, ω.2.1))) =
        rvEntropy (suppXYG F) (jointXYG P L) id := by
      let g : SpaceXYG n → Finset (Fin n) × (Finset (Fin n) × Finset (Fin n)) :=
        fun ω => (ω.2.2, (ω.1, ω.2.1))
      have hinj : Function.Injective g := by
        intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
        simp only [g, Prod.mk.injEq] at h
        exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1)
      exact rvEntropy_comp_injective (suppXYG F) (jointXYG P L) id g hinj
    -- `H(Z, G) = H(Z) + H(G | Z)`
    have hZG_chain := rvEntropy_pair_eq_add_condEntropy (suppXYG F) (jointXYG P L)
      (fun ω => ω.2.2) (fun ω => ω.1 ∪ ω.2.1) hμ_XYG
    have hZG_swap : rvEntropy (suppXYG F) (jointXYG P L) mapZG =
        rvEntropy (suppXYG F) (jointXYG P L) (fun ω => (ω.2.2, ω.1 ∪ ω.2.1)) :=
      rvEntropy_comp_injective (suppXYG F) (jointXYG P L)
        (fun ω => (ω.2.2, ω.1 ∪ ω.2.1)) Prod.swap Prod.swap_injective
    rw [hT5_eq_id, hH_Z_same]
    linarith
  -- Step 2: Chain-rule decomposition of `H(U_{ij})`, `H(toTuple5)`, and `H(X)`!
  have hU_chain : ∀ (U : SpaceXYG n × SpaceXYG n → Finset (Fin n))
      (hpref : ∀ k : Fin n, ∃ g : Tuple5 n → Finset (Fin n),
        ∀ p ∈ S, finPrefix k.val (U p) = g (tuple5Prefix k.val (toTuple5 p))),
      ∑ k : Fin n, condEntropy S μ (fun p => decide (k ∈ U p))
          (fun p => tuple5Prefix k.val (toTuple5 p)) ≤
        rvEntropy S μ U := by
    intro U hpref
    -- Push forward `μ` along `U` to apply `entropy_finset_eq_sum_condEntropy`
    set FU := S.image U
    set pU := pushforward S μ U
    have hpU : IsProbDist FU pU :=
      isProbDist_pushforward S FU μ U hμ (fun p hp _ => Finset.mem_image_of_mem U hp)
    have hU_sum := entropy_finset_eq_sum_condEntropy FU pU hpU
    change ∑ k : Fin n, condEntropy S μ (fun p => decide (k ∈ U p))
        (fun p => tuple5Prefix k.val (toTuple5 p)) ≤ entropy FU pU
    rw [hU_sum]
    apply Finset.sum_le_sum; intro k _
    obtain ⟨g, hg⟩ := hpref k
    have hle := condEntropy_le_condEntropy_of_factor S μ
      (fun p => decide (k ∈ U p)) (fun p => finPrefix k.val (U p))
      (fun p => tuple5Prefix k.val (toTuple5 p)) g hg hμ
    -- Show `condEntropy S μ (decide (k ∈ U ·)) (finPrefix k ∘ U) = condEntropy FU pU (decide (k ∈ ·)) (finPrefix k)`
    have hpush_cond : condEntropy S μ (fun p => decide (k ∈ U p)) (fun p => finPrefix k.val (U p)) =
        condEntropy FU pU (fun A => decide (k ∈ A)) (finPrefix k.val) := by
      unfold condEntropy
      have himg_pref : S.image (fun p => finPrefix k.val (U p)) = FU.image (finPrefix k.val) := by
        simp [FU, Finset.image_image]; rfl
      rw [himg_pref]
      apply Finset.sum_congr rfl; intro y _
      have hpf_y : pushforward S μ (fun p => finPrefix k.val (U p)) y =
          pushforward FU pU (finPrefix k.val) y := by
        unfold pushforward pU
        rw [← Finset.sum_fiberwise_of_maps_to (g := U) (t := FU.filter (fun A => finPrefix k.val A = y))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem U (Finset.mem_filter.mp hp).1,
            (Finset.mem_filter.mp hp).2⟩)]
        apply Finset.sum_congr rfl; intro A hA
        congr 1; ext p; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hpS, _⟩, rfl⟩; exact ⟨hpS, rfl⟩
        · rintro ⟨hpS, rfl⟩; exact ⟨⟨hpS, (Finset.mem_filter.mp hA).2⟩, rfl⟩
      rw [hpf_y]
      by_cases hpy : pushforward FU pU (finPrefix k.val) y = 0
      · simp [hpy]
      · simp only [hpy, ↓reduceIte]
        congr 1
        have himg_b : S.image (fun p => decide (k ∈ U p)) = FU.image (fun A => decide (k ∈ A)) := by
          simp [FU, Finset.image_image]; rfl
        rw [himg_b]
        apply Finset.sum_congr rfl; intro b _
        congr 2
        unfold pushforward pU
        rw [← Finset.sum_fiberwise_of_maps_to (g := U)
          (t := FU.filter (fun A => (decide (k ∈ A), finPrefix k.val A) = (b, y)))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem U (Finset.mem_filter.mp hp).1,
            (Finset.mem_filter.mp hp).2⟩)]
        apply Finset.sum_congr rfl; intro A hA
        congr 1; ext p; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hpS, _⟩, rfl⟩; exact ⟨hpS, rfl⟩
        · rintro ⟨hpS, rfl⟩; exact ⟨⟨hpS, (Finset.mem_filter.mp hA).2⟩, rfl⟩
    linarith
  have hfinPrefix_union : ∀ (k : ℕ) (A B : Finset (Fin n)),
      finPrefix k (A ∪ B) = finPrefix k A ∪ finPrefix k B := by
    intro k A B; ext j; simp [finPrefix, Finset.mem_union]; tauto
  have hU11 := hU_chain (fun p => p.1.1 ∪ p.2.1) (fun k => ⟨fun t => t.1 ∪ t.2.2.1,
    fun p _ => hfinPrefix_union k.val p.1.1 p.2.1⟩)
  have hU12 := hU_chain (fun p => p.1.1 ∪ p.2.2.1) (fun k => ⟨fun t => t.1 ∪ t.2.2.2.1,
    fun p _ => hfinPrefix_union k.val p.1.1 p.2.2.1⟩)
  have hU21 := hU_chain (fun p => p.1.2.1 ∪ p.2.1) (fun k => ⟨fun t => t.2.1 ∪ t.2.2.1,
    fun p _ => hfinPrefix_union k.val p.1.2.1 p.2.1⟩)
  have hU22 := hU_chain (fun p => p.1.2.1 ∪ p.2.2.1) (fun k => ⟨fun t => t.2.1 ∪ t.2.2.2.1,
    fun p _ => hfinPrefix_union k.val p.1.2.1 p.2.2.1⟩)
  have hT5_chain := rvEntropy_tuple5_eq_sum_condEntropy S μ hμ toTuple5
  have hX_chain := entropy_finset_eq_sum_condEntropy F P hP
  have hG_XY := condEntropy_G_given_XY F P hP L
  have hG_Z := condEntropy_G_given_Z_le F P hP L
  -- Step 3: Rewrite `6 H(G | X, Y) - 3 H(G | Z)` as a sum over `k` and compare coordinate-by-coordinate!
  have h6G_sub_3G :
      ∑ k : Fin n,
        (6 * expectedLogR F P L k +
         3 * ∑ p ∈ S, μ p *
          (if k ∈ p.1.1 ∪ p.1.2.1 then
            -Real.log (L.nu0 k (finPrefix k.val p.1.1) (finPrefix k.val p.1.2.1)
              (finPrefix k.val p.2.1) (finPrefix k.val p.2.2.1)
              (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)))
           else 0)) ≤
      6 * condEntropy (suppXYG F) (jointXYG P L) (fun ω => ω.2.2) (fun ω => (ω.1, ω.2.1)) -
      3 * condEntropy (suppXYG F) (jointXYG P L) (fun ω => ω.2.2) (fun ω => ω.1 ∪ ω.2.1) := by
    -- Express `H(G | X, Y)` as `∑ k, ∑ ω ∈ suppXYG F, jointXYG P L ω * (if k ∈ ω.1 ∪ ω.2.1 then -log (bitProb k ω.1 ω.2.1 (k ∈ ω.2.2)) else 0)`
    have hH_GXY_alt : ∀ k : Fin n,
        ∑ X ∈ F, ∑ Y ∈ F, P X * P Y * (∑ g : Bool, entTerm (L.bitProb k X Y g)) =
        ∑ ω ∈ suppXYG F, jointXYG P L ω *
          (if k ∈ ω.1 ∪ ω.2.1 then
            Real.log (L.Rmix k (finPrefix k.val ω.1) (finPrefix k.val ω.2.1) (pairState k ω.1 ω.2.1)) -
            Real.log (L.lam k (decide (k ∈ ω.2.2)) *
              L.R k (decide (k ∈ ω.2.2)) (finPrefix k.val ω.1) (finPrefix k.val ω.2.1) (pairState k ω.1 ω.2.1))
           else 0) := by
      intro k
      unfold suppXYG
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro X hX
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro Y hY
      by_cases hPX : P X = 0
      · simp [jointXYG, hPX]
      · by_cases hPY : P Y = 0
        · simp [jointXYG, hPY]
        · have hPXp : 0 < P X := lt_of_le_of_ne (hP.1 X hX) (Ne.symm hPX)
          have hPYp : 0 < P Y := lt_of_le_of_ne (hP.1 Y hY) (Ne.symm hPY)
          by_cases hkU : k ∈ X ∪ Y
          · simp only [hkU, ↓reduceIte]
            have hrm_pos := hadm X hX Y hY hPXp hPYp k hkU
            -- Group `G` by `g = decide (k ∈ G)`
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun G : Finset (Fin n) => decide (k ∈ G))
              (t := (Finset.univ : Finset Bool)) (fun _ _ => Finset.mem_univ _)]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro g _
            set d := pairState k X Y
            set rm := L.Rmix k (finPrefix k.val X) (finPrefix k.val Y) d
            set num := L.lam k g * L.R k g (finPrefix k.val X) (finPrefix k.val Y) d
            have hbp_eq : L.bitProb k X Y g = num / rm := by
              simp [LabelRule.bitProb, hkU, d, rm, num, hrm_pos.ne']
            have hsum_g : ∑ G ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun G => decide (k ∈ G) = g),
                jointXYG P L (X, Y, G) * (Real.log rm - Real.log num) =
                P X * P Y * L.bitProb k X Y g * (Real.log rm - Real.log num) := by
              unfold jointXYG
              simp_rw [mul_assoc]
              rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, L.wordProb_sum_bit]
            have hcongr_g : ∑ G ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun G => decide (k ∈ G) = g),
                jointXYG P L (X, Y, G) *
                  (Real.log rm - Real.log (L.lam k (decide (k ∈ G)) *
                    L.R k (decide (k ∈ G)) (finPrefix k.val X) (finPrefix k.val Y) d)) =
                ∑ G ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun G => decide (k ∈ G) = g),
                  jointXYG P L (X, Y, G) * (Real.log rm - Real.log num) := by
              apply Finset.sum_congr rfl; intro G hG
              rw [(Finset.mem_filter.mp hG).2]
            rw [hcongr_g, hsum_g]
            by_cases hnum0 : num = 0
            · have hbp0 : L.bitProb k X Y g = 0 := by rw [hbp_eq, hnum0, zero_div]
              simp [hbp0, entTerm_zero]
            · have hnum_pos : 0 < num := lt_of_le_of_ne
                (mul_nonneg (L.hlam_pos k g).le (L.hR_nn k g _ _ _)) (Ne.symm hnum0)
              have hbp_pos : 0 < L.bitProb k X Y g := by rw [hbp_eq]; exact div_pos hnum_pos hrm_pos
              rw [entTerm_eq_of_pos hbp_pos, hbp_eq, Real.log_div hnum_pos.ne' hrm_pos.ne']
              ring
          · simp only [hkU, ↓reduceIte, mul_zero, Finset.sum_const_zero]
            have hf : L.bitProb k X Y false = 1 := by simp [LabelRule.bitProb, hkU]
            have ht : L.bitProb k X Y true = 0 := by simp [LabelRule.bitProb, hkU]
            rw [Fintype.sum_bool, hf, ht, entTerm_one, entTerm_zero, add_zero, mul_zero]
    rw [hG_XY]
    -- Apply `hG_Z` and rewrite each `k` term!
    have hstep_k : ∀ k : Fin n,
        6 * expectedLogR F P L k +
        3 * ∑ p ∈ S, μ p *
          (if k ∈ p.1.1 ∪ p.1.2.1 then
            -Real.log (L.nu0 k (finPrefix k.val p.1.1) (finPrefix k.val p.1.2.1)
              (finPrefix k.val p.2.1) (finPrefix k.val p.2.2.1)
              (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)))
           else 0) =
        6 * (∑ X ∈ F, ∑ Y ∈ F, P X * P Y * (∑ g : Bool, entTerm (L.bitProb k X Y g))) -
        3 * (∑ ω ∈ suppXYG F, jointXYG P L ω *
          (if k ∈ ω.1 ∪ ω.2.1 then -Real.log (L.lam k (decide (k ∈ ω.2.2))) else 0)) := by
      intro k
      rw [hH_GXY_alt k]
      -- Split `6 * (...) = 3 * E_A[...] + 3 * E_B[...]` using marginals of `condIID2`!
      have hmargA : ∀ f : SpaceXYG n → ℝ,
          ∑ p ∈ S, μ p * f p.1 = ∑ ω ∈ suppXYG F, jointXYG P L ω * f ω := by
        intro f
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl; intro ω hω
        dsimp only
        rw [← Finset.sum_mul]
        change (∑ i ∈ suppXYG F, condIID2 (suppXYG F) (jointXYG P L) mapZG (ω, i)) * f ω = _
        rw [condIID2_sum_snd (suppXYG F) (jointXYG P L) mapZG hμ_XYG.1 ω hω]
      have hmargB : ∀ f : SpaceXYG n → ℝ,
          ∑ p ∈ S, μ p * f p.2 = ∑ ω ∈ suppXYG F, jointXYG P L ω * f ω := by
        intro f
        rw [Finset.sum_product_right]
        apply Finset.sum_congr rfl; intro ω hω
        dsimp only
        rw [← Finset.sum_mul]
        change (∑ i ∈ suppXYG F, condIID2 (suppXYG F) (jointXYG P L) mapZG (i, ω)) * f ω = _
        rw [condIID2_sum_fst (suppXYG F) (jointXYG P L) mapZG hμ_XYG.1 ω hω]
      have hexpR : expectedLogR F P L k =
          ∑ ω ∈ suppXYG F, jointXYG P L ω *
            (if k ∈ ω.1 ∪ ω.2.1 then
              Real.log (L.Rmix k (finPrefix k.val ω.1) (finPrefix k.val ω.2.1) (pairState k ω.1 ω.2.1))
             else 0) := by
        unfold expectedLogR suppXYG
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl; intro X _
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl; intro Y _
        unfold jointXYG
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [← Finset.sum_mul, L.wordProb_sum, one_mul]
      -- Combine via `hmargA` and `hmargB` on `S`: for every `p ∈ S` with `μ p ≠ 0`, `p.1.1 ∪ p.1.2.1 = p.2.1 ∪ p.2.2.1` and `p.1.2.2 = p.2.2.2`!
      let fA : SpaceXYG n → ℝ := fun ω =>
        if k ∈ ω.1 ∪ ω.2.1 then
          Real.log (L.Rmix k (finPrefix k.val ω.1) (finPrefix k.val ω.2.1) (pairState k ω.1 ω.2.1)) -
          Real.log (L.lam k (decide (k ∈ ω.2.2)) *
            L.R k (decide (k ∈ ω.2.2)) (finPrefix k.val ω.1) (finPrefix k.val ω.2.1) (pairState k ω.1 ω.2.1))
        else 0
      let fL : SpaceXYG n → ℝ := fun ω =>
        if k ∈ ω.1 ∪ ω.2.1 then -Real.log (L.lam k (decide (k ∈ ω.2.2))) else 0
      let fR : SpaceXYG n → ℝ := fun ω =>
        if k ∈ ω.1 ∪ ω.2.1 then
          Real.log (L.Rmix k (finPrefix k.val ω.1) (finPrefix k.val ω.2.1) (pairState k ω.1 ω.2.1))
        else 0
      have hpoint : ∀ p ∈ S,
          3 * (μ p * fR p.1) + 3 * (μ p * fR p.2) +
          3 * (μ p * (if k ∈ p.1.1 ∪ p.1.2.1 then
            -Real.log (L.nu0 k (finPrefix k.val p.1.1) (finPrefix k.val p.1.2.1)
              (finPrefix k.val p.2.1) (finPrefix k.val p.2.2.1)
              (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)))
           else 0)) =
          3 * (μ p * fA p.1) + 3 * (μ p * fA p.2) - 3 * (μ p * fL p.1) := by
        intro p hp
        by_cases hμ0 : μ p = 0
        · simp [hμ0]
        · have hZG := condIID2_Z_eq_of_ne_zero hμ0
          simp only [mapZG, Prod.mk.injEq] at hZG
          have hUeq : p.1.1 ∪ p.1.2.1 = p.2.1 ∪ p.2.2.1 := hZG.1
          have hGeq : p.1.2.2 = p.2.2.2 := hZG.2
          by_cases hk : k ∈ p.1.1 ∪ p.1.2.1
          · have hk2 : k ∈ p.2.1 ∪ p.2.2.1 := hUeq ▸ hk
            -- Since `μ p ≠ 0`, both `jointXYG P L p.1 ≠ 0` and `jointXYG P L p.2 ≠ 0`, so `R` terms are positive!
            have hμ12 : jointXYG P L p.1 ≠ 0 ∧ jointXYG P L p.2 ≠ 0 := by
              unfold μ resampledDist condIID2 at hμ0
              split_ifs at hμ0 with hc
              · exact ⟨fun h => hμ0 (by simp [h]), fun h => hμ0 (by simp [h])⟩
              · exact absurd rfl hμ0
            have hRpos1 : 0 < L.R k (decide (k ∈ p.1.2.2))
                (finPrefix k.val p.1.1) (finPrefix k.val p.1.2.1) (pairState k p.1.1 p.1.2.1) := by
              have hbp : L.bitProb k p.1.1 p.1.2.1 (decide (k ∈ p.1.2.2)) ≠ 0 := by
                intro h0; apply hμ12.1
                unfold jointXYG LabelRule.wordProb
                rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, mul_zero]
              rcases Finset.mem_product.mp (Finset.mem_product.mp hp).1 with ⟨hX1, hY1G1⟩
              rcases Finset.mem_product.mp hY1G1 with ⟨hY1, _⟩
              have hP1 : 0 < P p.1.1 := lt_of_le_of_ne (hP.1 _ hX1) (Ne.symm fun h => hμ12.1 (by simp [jointXYG, h]))
              have hP2 : 0 < P p.1.2.1 := lt_of_le_of_ne (hP.1 _ hY1) (Ne.symm fun h => hμ12.1 (by simp [jointXYG, h]))
              have hrm := hadm _ hX1 _ hY1 hP1 hP2 k hk
              simp only [LabelRule.bitProb, hk, ↓reduceIte, hrm.ne'] at hbp
              by_contra hle
              have h0 : L.R k (decide (k ∈ p.1.2.2)) (finPrefix k.val p.1.1) (finPrefix k.val p.1.2.1)
                  (pairState k p.1.1 p.1.2.1) = 0 :=
                le_antisymm (not_lt.mp hle) (L.hR_nn _ _ _ _ _)
              exact hbp (by simp [h0])
            have hRpos2 : 0 < L.R k (decide (k ∈ p.1.2.2))
                (finPrefix k.val p.2.1) (finPrefix k.val p.2.2.1) (pairState k p.2.1 p.2.2.1) := by
              have hbp : L.bitProb k p.2.1 p.2.2.1 (decide (k ∈ p.2.2.2)) ≠ 0 := by
                intro h0; apply hμ12.2
                unfold jointXYG LabelRule.wordProb
                rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, mul_zero]
              rcases Finset.mem_product.mp (Finset.mem_product.mp hp).2 with ⟨hX2, hY2G2⟩
              rcases Finset.mem_product.mp hY2G2 with ⟨hY2, _⟩
              have hP1 : 0 < P p.2.1 := lt_of_le_of_ne (hP.1 _ hX2) (Ne.symm fun h => hμ12.2 (by simp [jointXYG, h]))
              have hP2 : 0 < P p.2.2.1 := lt_of_le_of_ne (hP.1 _ hY2) (Ne.symm fun h => hμ12.2 (by simp [jointXYG, h]))
              have hrm := hadm _ hX2 _ hY2 hP1 hP2 k hk2
              simp only [LabelRule.bitProb, hk2, ↓reduceIte, hrm.ne'] at hbp
              rw [← hGeq] at hbp
              by_contra hle
              have h0 : L.R k (decide (k ∈ p.1.2.2)) (finPrefix k.val p.2.1) (finPrefix k.val p.2.2.1)
                  (pairState k p.2.1 p.2.2.1) = 0 :=
                le_antisymm (not_lt.mp hle) (L.hR_nn _ _ _ _ _)
              exact hbp (by simp [h0])
            have hlp := L.hlam_pos k (decide (k ∈ p.1.2.2))
            simp only [fR, fA, fL, hk, hk2, ↓reduceIte, ← hGeq, LabelRule.nu0]
            rw [Real.log_mul (mul_pos hlp hRpos1).ne' hRpos2.ne',
              Real.log_mul hlp.ne' hRpos1.ne', Real.log_mul hlp.ne' hRpos2.ne']
            ring
          · have hk2 : k ∉ p.2.1 ∪ p.2.2.1 := by rwa [← hUeq]
            simp only [fR, fA, fL, hk, hk2, ↓reduceIte, mul_zero, add_zero, sub_zero]
      have hsum_pt := Finset.sum_congr rfl hpoint
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pt
      rw [hmargA fR, hmargB fR, hmargA fA, hmargB fA, hmargA fL] at hsum_pt
      rw [hexpR]
      linarith
    have hsum_eq : ∑ k : Fin n,
        (6 * expectedLogR F P L k +
         3 * ∑ p ∈ S, μ p *
          (if k ∈ p.1.1 ∪ p.1.2.1 then
            -Real.log (L.nu0 k (finPrefix k.val p.1.1) (finPrefix k.val p.1.2.1)
              (finPrefix k.val p.2.1) (finPrefix k.val p.2.2.1)
              (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2)))
           else 0)) =
        6 * (∑ k : Fin n, ∑ X ∈ F, ∑ Y ∈ F, P X * P Y * (∑ g : Bool, entTerm (L.bitProb k X Y g))) -
        3 * (∑ k : Fin n, ∑ ω ∈ suppXYG F, jointXYG P L ω *
          (if k ∈ ω.1 ∪ ω.2.1 then -Real.log (L.lam k (decide (k ∈ ω.2.2))) else 0)) := by
      rw [Finset.sum_congr rfl (fun k _ => hstep_k k), Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hlocal := fun k : Fin n => yz_local_coord F P hP L hadm k
  -- Step 5: Assemble the sum over `k : Fin n`!
  have hsum_local := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hlocal k)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_local
  have hdelta_sum : ∑ k : Fin n, deltaCoord F P L k =
      5 * (∑ k : Fin n, condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val)) +
      6 * (∑ k : Fin n, expectedLogR F P L k) +
      ∑ k : Fin n, ∑ h ∈ S.image (fun p => tuple5Prefix k.val (toTuple5 p)),
        let pJ1 := pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), tuple5Prefix k.val (toTuple5 p))) (true, h)
        let pJ0 := pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), tuple5Prefix k.val (toTuple5 p))) (false, h)
        if pJ1 = 0 then 0
        else
          let t := pJ0 / pJ1
          let q : Fin 5 → ℝ := fun c =>
            pushforward S μ
              (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
                stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1),
                tuple5Prefix k.val (toTuple5 p)))
              (true, c, h) / pJ1
          pJ1 * (yzW t q + 3 * yzKL5 q (L.rho5 k h.1 h.2.1 h.2.2.1 h.2.2.2.1)) := by
    unfold deltaCoord
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h6G_sub_3G
  linarith

end YangZhangCore

end
