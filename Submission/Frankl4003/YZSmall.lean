module
-- Adapted from lukeivers/frankl-union-closed-4002-lean4 @ 5a66e6cc (Apache-2.0): imports renamed, m_target tightened 2999/5000 -> 5997/10000.

public import Submission.Frankl4003.YangZhangCore

/-
Frankl's Union-Closed Sets Conjecture — Lean 4.36.0 Certification Library
Module: `YZSmall.lean`
Small-Entropy and Zero-Entropy Bridge:
Connects `YangZhangCore.deltaCoord` directly to `YangZhangLemma4.yang_zhang_lemma4_4002`:
1. `smallR`: exact state distribution `P / (1 - xy)` (fallback `δ_2` at `xy = 1`), always
   normalized, nonnegative, and admissible.
2. `entropy_split_xy`: `(1 - xy) H(R) = h(x) + h(y) - h(xy)` (handles all endpoints `0, 1`).
3. `split_prod_ge_f`: `f(s) * f(t) ≤ s * t * (1 - s * t)` for `f(s) = s √(1 - s²)`.
4. `deltaCoord_zero_entropy_nonneg`: `e_k = 0 ⇒ Δ_k ≥ 0`.
5. `deltaCoord_small_entropy_pos_4002`: `0 < e_k ≤ 1/5000 ∧ m_k ≥ 2999/5000 ⇒ Δ_k > 0`.
Zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section

open Finset BigOperators FranklEntropy YangZhangLemma3 YangZhangCore

namespace YZSmall

local instance instDecEqTuple5 {n : ℕ} : DecidableEq (Tuple5 n) := inferInstance
local instance instDecEqSpaceXYG {n : ℕ} : DecidableEq (SpaceXYG n) := inferInstance

/-- `condAbsentProb F P k h ∈ [0, 1]` unconditionally for every prefix `h`! -/
lemma condAbsentProb_mem_Icc {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (k : Fin n) (h : Finset (Fin n)) :
    0 ≤ condAbsentProb F P k h ∧ condAbsentProb F P k h ≤ 1 := by
  unfold condAbsentProb
  set pf := pushforward F P (fun A => (decide (k ∈ A), finPrefix k.val A)) (false, h)
  set ph := pushforward F P (finPrefix k.val) h
  have hpf_nn : 0 ≤ pf := pushforward_nonneg hP.1 _ _
  have hph_nn : 0 ≤ ph := pushforward_nonneg hP.1 _ _
  by_cases hph0 : ph = 0
  · simp [hph0]
  · have hph_pos : 0 < ph := lt_of_le_of_ne hph_nn (Ne.symm hph0)
    refine ⟨div_nonneg hpf_nn hph_pos.le, (div_le_one hph_pos).mpr ?_⟩
    unfold pf ph pushforward
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro A hA
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1,
        (Prod.mk.inj (Finset.mem_filter.mp hA).2).2⟩
    · intro A hA _; exact hP.1 A (Finset.mem_filter.mp hA).1

/-- Split-state probability `S(x, y) = (x + y - 2xy) / (1 - xy)` when `xy < 1`, else `0`. -/
noncomputable def splitProb (x y : ℝ) : ℝ :=
  if x * y < 1 then (x + y - 2 * x * y) / (1 - x * y) else 0

lemma splitProb_mem_Icc {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ splitProb x y ∧ splitProb x y ≤ 1 := by
  unfold splitProb
  split_ifs with hxy
  · have h1m : 0 < 1 - x * y := by linarith
    refine ⟨div_nonneg (by nlinarith) h1m.le, (div_le_one h1m).mpr (by nlinarith)⟩
  · exact ⟨le_rfl, by norm_num⟩

/-- Small-entropy (and zero-entropy) label reference rule `R_0 = R_1 = P / (1 - xy)` (fallback `δ_2` at `xy = 1`). -/
noncomputable def smallR {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (k : Fin n) (h₁ h₂ : Finset (Fin n)) (d : Fin 3) : ℝ :=
  let x := condAbsentProb F P k h₁
  let y := condAbsentProb F P k h₂
  if x * y < 1 then
    match d with
    | ⟨0, _⟩ => x * (1 - y) / (1 - x * y)
    | ⟨1, _⟩ => (1 - x) * y / (1 - x * y)
    | ⟨2, _⟩ => (1 - x) * (1 - y) / (1 - x * y)
  else
    if d = 2 then 1 else 0

lemma smallR_nn {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (k : Fin n) (h₁ h₂ : Finset (Fin n)) (d : Fin 3) :
    0 ≤ smallR F P k h₁ h₂ d := by
  have hx := condAbsentProb_mem_Icc F P hP k h₁
  have hy := condAbsentProb_mem_Icc F P hP k h₂
  unfold smallR
  dsimp only
  split_ifs with hxy
  · have h1m : 0 < 1 - condAbsentProb F P k h₁ * condAbsentProb F P k h₂ := by linarith
    fin_cases d
    · exact div_nonneg (mul_nonneg hx.1 (by linarith)) h1m.le
    · exact div_nonneg (mul_nonneg (by linarith) hy.1) h1m.le
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) h1m.le
  · norm_num
  · norm_num

lemma smallR_sum {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (k : Fin n) (h₁ h₂ : Finset (Fin n)) :
    ∑ d : Fin 3, smallR F P k h₁ h₂ d = 1 := by
  rw [Fin.sum_univ_three]
  unfold smallR
  dsimp only
  by_cases hxy : condAbsentProb F P k h₁ * condAbsentProb F P k h₂ < 1
  · simp only [hxy, ↓reduceIte]
    have h1m : 1 - condAbsentProb F P k h₁ * condAbsentProb F P k h₂ ≠ 0 := by linarith
    change _ / _ + _ / _ + _ / _ = 1
    field_simp [h1m]
    ring
  · simp [hxy]

lemma smallR_split_sum {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (k : Fin n) (h₁ h₂ : Finset (Fin n)) :
    smallR F P k h₁ h₂ 0 + smallR F P k h₁ h₂ 1 =
      splitProb (condAbsentProb F P k h₁) (condAbsentProb F P k h₂) := by
  unfold smallR splitProb
  dsimp only
  by_cases hxy : condAbsentProb F P k h₁ * condAbsentProb F P k h₂ < 1
  · simp only [hxy, ↓reduceIte]
    change _ / _ + _ / _ = _
    rw [← add_div]; congr 1; ring
  · simp [hxy]

/-- Admissibility of `smallR`: whenever `X, Y ∈ F`, `P X > 0, P Y > 0`, `k ∈ X ∪ Y`,
the realized state `d = pairState k X Y` has strictly positive `smallR`! -/
lemma smallR_pos_of_mem {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (k : Fin n) {X Y : Finset (Fin n)} (hX : X ∈ F) (hY : Y ∈ F)
    (hPX : 0 < P X) (hPY : 0 < P Y) (hk : k ∈ X ∪ Y) :
    0 < smallR F P k (finPrefix k.val X) (finPrefix k.val Y) (pairState k X Y) := by
  set h₁ := finPrefix k.val X
  set h₂ := finPrefix k.val Y
  set x := condAbsentProb F P k h₁
  set y := condAbsentProb F P k h₂
  have hx_bd := condAbsentProb_mem_Icc F P hP k h₁
  have hy_bd := condAbsentProb_mem_Icc F P hP k h₂
  have hp1_pos : 0 < pushforward F P (finPrefix k.val) h₁ :=
    lt_of_lt_of_le hPX (Finset.single_le_sum (fun A hA => hP.1 A (Finset.mem_filter.mp hA).1)
      (Finset.mem_filter.mpr ⟨hX, rfl⟩))
  have hp2_pos : 0 < pushforward F P (finPrefix k.val) h₂ :=
    lt_of_lt_of_le hPY (Finset.single_le_sum (fun A hA => hP.1 A (Finset.mem_filter.mp hA).1)
      (Finset.mem_filter.mpr ⟨hY, rfl⟩))
  have h1m_eq : ∀ (A : Finset (Fin n)), A ∈ F → 0 < P A →
      (k ∉ A → 0 < condAbsentProb F P k (finPrefix k.val A)) ∧
      (k ∈ A → condAbsentProb F P k (finPrefix k.val A) < 1) := by
    intro A hA hPA
    set hA' := finPrefix k.val A
    set ph := pushforward F P (finPrefix k.val) hA'
    have hph_pos : 0 < ph := lt_of_lt_of_le hPA
      (Finset.single_le_sum (fun B hB => hP.1 B (Finset.mem_filter.mp hB).1)
        (Finset.mem_filter.mpr ⟨hA, rfl⟩))
    constructor
    · intro hnot
      unfold condAbsentProb
      apply div_pos _ hph_pos
      exact lt_of_lt_of_le hPA
        (Finset.single_le_sum (fun B hB => hP.1 B (Finset.mem_filter.mp hB).1)
          (Finset.mem_filter.mpr ⟨hA, by simp [hnot, hA']⟩))
    · intro hmem
      unfold condAbsentProb
      rw [div_lt_one hph_pos]
      have hpt_pos : 0 < pushforward F P (fun B => (decide (k ∈ B), finPrefix k.val B)) (true, hA') :=
        lt_of_lt_of_le hPA
          (Finset.single_le_sum (fun B hB => hP.1 B (Finset.mem_filter.mp hB).1)
            (Finset.mem_filter.mpr ⟨hA, by simp [hmem, hA']⟩))
      have htot : pushforward F P (fun B => (decide (k ∈ B), finPrefix k.val B)) (false, hA') +
          pushforward F P (fun B => (decide (k ∈ B), finPrefix k.val B)) (true, hA') = ph := by
        unfold ph pushforward
        have hdisj : Disjoint
            (F.filter (fun B => (decide (k ∈ B), finPrefix k.val B) = (false, hA')))
            (F.filter (fun B => (decide (k ∈ B), finPrefix k.val B) = (true, hA'))) := by
          rw [Finset.disjoint_left]; intro B h1 h2
          have e1 := (Prod.mk.inj (Finset.mem_filter.mp h1).2).1
          have e2 := (Prod.mk.inj (Finset.mem_filter.mp h2).2).1
          rw [e1] at e2; exact Bool.false_ne_true e2
        rw [← Finset.sum_union hdisj]
        congr 1; ext B; simp only [Finset.mem_union, Finset.mem_filter, Prod.mk.injEq]
        cases decide (k ∈ B) <;> simp
      linarith
  have hA := h1m_eq X hX hPX
  have hB := h1m_eq Y hY hPY
  rcases Finset.mem_union.mp hk with hXk | hYk
  · have hx_lt : x < 1 := hA.2 hXk
    have hxy : x * y < 1 := by nlinarith [hx_bd.1, hy_bd.1, hy_bd.2]
    have h1m : 0 < 1 - x * y := by linarith
    by_cases hYk : k ∈ Y
    · have hy_lt : y < 1 := hB.2 hYk
      have hps : pairState k X Y = 2 := by simp [pairState, hXk, hYk]
      rw [hps]; unfold smallR; dsimp only; rw [if_pos hxy]
      exact div_pos (mul_pos (by linarith) (by linarith)) h1m
    · have hy_pos : 0 < y := hB.1 hYk
      have hps : pairState k X Y = 1 := by simp [pairState, hXk, hYk]
      rw [hps]; unfold smallR; dsimp only; rw [if_pos hxy]
      exact div_pos (mul_pos (by linarith) hy_pos) h1m
  · have hy_lt : y < 1 := hB.2 hYk
    have hxy : x * y < 1 := by nlinarith [hx_bd.1, hx_bd.2, hy_bd.1]
    have h1m : 0 < 1 - x * y := by linarith
    by_cases hXk : k ∈ X
    · have hx_lt : x < 1 := hA.2 hXk
      have hps : pairState k X Y = 2 := by simp [pairState, hXk, hYk]
      rw [hps]; unfold smallR; dsimp only; rw [if_pos hxy]
      exact div_pos (mul_pos (by linarith) (by linarith)) h1m
    · have hx_pos : 0 < x := hA.1 hXk
      have hps : pairState k X Y = 0 := by simp [pairState, hXk]
      rw [hps]; unfold smallR; dsimp only; rw [if_pos hxy]
      exact div_pos (mul_pos hx_pos (by linarith)) h1m

/-- **Entropy Splitting Identity**:
For ALL `x, y ∈ [0, 1]`, with `R_d = P_d / (1 - xy)` when `xy < 1` (else `δ_2`):
`P₀ log R₀ + P₁ log R₁ + P₂ log R₂ = binEnt (x * y) - binEnt x - binEnt y`! -/
lemma entropy_split_xy {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let R0 := if x * y < 1 then x * (1 - y) / (1 - x * y) else 0
    let R1 := if x * y < 1 then (1 - x) * y / (1 - x * y) else 0
    let R2 := if x * y < 1 then (1 - x) * (1 - y) / (1 - x * y) else 1
    x * (1 - y) * Real.log R0 + (1 - x) * y * Real.log R1 + (1 - x) * (1 - y) * Real.log R2 =
      FranklEntropy.binEnt (x * y) - FranklEntropy.binEnt x - FranklEntropy.binEnt y := by
  intro R0 R1 R2
  by_cases hxy : x * y < 1
  · have h1m : 0 < 1 - x * y := by linarith
    simp only [R0, R1, R2, hxy, ↓reduceIte]
    -- Helper: `a * log (a / c) = -entTerm a - a * log c` for `a ≥ 0, c > 0`!
    have hterm : ∀ a : ℝ, 0 ≤ a →
        a * Real.log (a / (1 - x * y)) = -entTerm a - a * Real.log (1 - x * y) := by
      intro a ha
      rcases eq_or_lt_of_le ha with rfl | hap
      · simp [entTerm_zero]
      · rw [entTerm_eq_of_pos hap, Real.log_div hap.ne' h1m.ne']; ring
    -- Helper: `entTerm (a * b) = a * entTerm b + b * entTerm a` for `a, b ≥ 0`!
    have hmul_ent : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        entTerm (a * b) = a * entTerm b + b * entTerm a := by
      intro a b ha hb
      rcases eq_or_lt_of_le ha with rfl | hap
      · simp [entTerm_zero]
      · rcases eq_or_lt_of_le hb with rfl | hbp
        · simp [entTerm_zero]
        · rw [entTerm_eq_of_pos (mul_pos hap hbp), entTerm_eq_of_pos hap, entTerm_eq_of_pos hbp,
            Real.log_mul hap.ne' hbp.ne']; ring
    rw [hterm (x * (1 - y)) (by nlinarith), hterm ((1 - x) * y) (by nlinarith),
      hterm ((1 - x) * (1 - y)) (by nlinarith)]
    rw [hmul_ent x (1 - y) hx0 (by linarith), hmul_ent (1 - x) y (by linarith) hy0,
      hmul_ent (1 - x) (1 - y) (by linarith) (by linarith)]
    unfold FranklEntropy.binEnt
    rw [hmul_ent x y hx0 hy0, entTerm_eq_of_pos h1m]
    ring
  · have hx_eq : x = 1 := by nlinarith
    have hy_eq : y = 1 := by nlinarith
    subst hx_eq; subst hy_eq
    simp [FranklEntropy.binEnt_one]

/-- **Split-Product Inequality**:
For `s, t ∈ [0, 1]`, `(s * √(1 - s²)) * (t * √(1 - t²)) ≤ (s * t) * (1 - s * t)`. -/
lemma split_prod_ge_f {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (s * Real.sqrt (1 - s ^ 2)) * (t * Real.sqrt (1 - t ^ 2)) ≤ (s * t) * (1 - s * t) := by
  have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
  have h1st : 0 ≤ 1 - s * t := by nlinarith
  have hsq_le : (1 - s ^ 2) * (1 - t ^ 2) ≤ (1 - s * t) ^ 2 := by
    have : (1 - s * t) ^ 2 - (1 - s ^ 2) * (1 - t ^ 2) = (s - t) ^ 2 := by ring
    nlinarith [sq_nonneg (s - t)]
  have hrt : Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - t ^ 2) ≤ 1 - s * t := by
    rw [← Real.sqrt_mul h1s]
    calc Real.sqrt ((1 - s ^ 2) * (1 - t ^ 2))
        ≤ Real.sqrt ((1 - s * t) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = 1 - s * t := Real.sqrt_sq h1st
  have hmul := mul_le_mul_of_nonneg_left hrt (mul_nonneg hs0 ht0)
  linarith

/-- Helper: under `L.Admissible F P`, at any full-past fiber `h` with `pJ1 > 0`,
the conditional 5-class law `q` is absolutely continuous w.r.t. `L.rho5` (`0 < q c → 0 < ρ c`). -/
lemma q_abs_cont_rho5 {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (L : LabelRule n) (hadm : L.Admissible F P)
    (k : Fin n) (h : Tuple5 n) :
    let S := suppXYG F ×ˢ suppXYG F
    let μ := resampledDist F P L
    let fullPast : SpaceXYG n × SpaceXYG n → Tuple5 n := fun p => tuple5Prefix k.val (toTuple5 p)
    let pJ1 := pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p)) (true, h)
    0 < pJ1 →
    ∀ c : Fin 5,
      0 < pushforward S μ
        (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
          stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1),
          fullPast p)) (true, c, h) / pJ1 →
      0 < L.rho5 k h.1 h.2.1 h.2.2.1 h.2.2.2.1 c := by
  intro S μ fullPast pJ1 hpJ1 c hqc
  have hμ := isProbDist_resampledDist F P hP L
  have hpf_pos : 0 < pushforward S μ
      (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
        stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1),
        fullPast p)) (true, c, h) := by
    by_contra hle
    have h0 : pushforward S μ
        (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
          stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1),
          fullPast p)) (true, c, h) = 0 :=
      le_antisymm (not_lt.mp hle) (pushforward_nonneg hμ.1 _ _)
    rw [h0, zero_div] at hqc; exact lt_irrefl 0 hqc
  -- Extract a witness `p ∈ S` with `μ p > 0`, `k ∈ p.1.1 ∪ p.1.2.1`, `stateClass = c`, `fullPast p = h`
  have hex : ∃ p ∈ S.filter (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
      stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1),
      fullPast p) = (true, c, h)), 0 < μ p := by
    by_contra hno
    have hz : pushforward S μ
        (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
          stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1),
          fullPast p)) (true, c, h) = 0 := by
      unfold pushforward; apply Finset.sum_eq_zero; intro p hp
      exact le_antisymm (not_lt.mp (fun hpos => hno ⟨p, hp, hpos⟩))
        (hμ.1 p (Finset.mem_filter.mp hp).1)
    linarith
  obtain ⟨p, hp, hμp⟩ := hex
  rcases Finset.mem_filter.mp hp with ⟨hpS, hEq⟩
  simp only [Prod.mk.injEq, decide_eq_true_eq] at hEq
  rcases hEq with ⟨hk1, hsc, hfp⟩
  have hZG := condIID2_Z_eq_of_ne_zero (Z := mapZG) hμp.ne'
  simp only [mapZG, Prod.mk.injEq] at hZG
  have hk2 : k ∈ p.2.1 ∪ p.2.2.1 := hZG.1 ▸ hk1
  have hμ12 : jointXYG P L p.1 ≠ 0 ∧ jointXYG P L p.2 ≠ 0 := by
    unfold μ resampledDist condIID2 at hμp
    split_ifs at hμp with hc
    · exact ⟨fun h0 => by simp [h0] at hμp, fun h0 => by simp [h0] at hμp⟩
    · simp at hμp
  have hR1 : 0 < L.R k (decide (k ∈ p.1.2.2))
      (finPrefix k.val p.1.1) (finPrefix k.val p.1.2.1) (pairState k p.1.1 p.1.2.1) := by
    have hbp : L.bitProb k p.1.1 p.1.2.1 (decide (k ∈ p.1.2.2)) ≠ 0 := by
      intro h0; apply hμ12.1; unfold jointXYG LabelRule.wordProb
      rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, mul_zero]
    rcases Finset.mem_product.mp (Finset.mem_product.mp hpS).1 with ⟨hX1, hY1G1⟩
    rcases Finset.mem_product.mp hY1G1 with ⟨hY1, _⟩
    have hP1 : 0 < P p.1.1 := lt_of_le_of_ne (hP.1 _ hX1) (Ne.symm fun h0 => hμ12.1 (by simp [jointXYG, h0]))
    have hP2 : 0 < P p.1.2.1 := lt_of_le_of_ne (hP.1 _ hY1) (Ne.symm fun h0 => hμ12.1 (by simp [jointXYG, h0]))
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
    have hP1 : 0 < P p.2.1 := lt_of_le_of_ne (hP.1 _ hX2) (Ne.symm fun h0 => hμ12.2 (by simp [jointXYG, h0]))
    have hP2 : 0 < P p.2.2.1 := lt_of_le_of_ne (hP.1 _ hY2) (Ne.symm fun h0 => hμ12.2 (by simp [jointXYG, h0]))
    have hrm := hadm _ hX2 _ hY2 hP1 hP2 k hk2
    simp only [LabelRule.bitProb, hk2, ↓reduceIte, hrm.ne'] at hbp
    rw [← hZG.2] at hbp
    by_contra hle
    exact hbp (by simp [le_antisymm (not_lt.mp hle) (L.hR_nn _ _ _ _ _)])
  -- `nu0(x) > 0` and `rho5(c) = pushforward nu0 stateClass c ≥ nu0(x) > 0`!
  rw [← L.pushforward_nu0_eq_rho5]
  let x0 : Fin 3 × Fin 3 × Bool := (pairState k p.1.1 p.1.2.1, pairState k p.2.1 p.2.2.1, decide (k ∈ p.1.2.2))
  have hnu0_pos : 0 < L.nu0 k h.1 h.2.1 h.2.2.1 h.2.2.2.1 x0 := by
    have h1 : finPrefix k.val p.1.1 = h.1 := by rw [← hfp]; rfl
    have h2 : finPrefix k.val p.1.2.1 = h.2.1 := by rw [← hfp]; rfl
    have h3 : finPrefix k.val p.2.1 = h.2.2.1 := by rw [← hfp]; rfl
    have h4 : finPrefix k.val p.2.2.1 = h.2.2.2.1 := by rw [← hfp]; rfl
    rw [← h1, ← h2, ← h3, ← h4]
    exact mul_pos (mul_pos (L.hlam_pos k _) hR1) hR2
  exact lt_of_lt_of_le hnu0_pos
    (Finset.single_le_sum (fun x _ => L.nu0_nn k _ _ _ _ x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x0, hsc⟩))

/-- `L.rho5` is always a probability distribution on `Fin 5`! -/
lemma rho5_isProbDist {n : ℕ} (L : LabelRule n) (k : Fin n) (h₁ h₂ h₃ h₄ : Finset (Fin n)) :
    (∀ c : Fin 5, 0 ≤ L.rho5 k h₁ h₂ h₃ h₄ c) ∧ ∑ c : Fin 5, L.rho5 k h₁ h₂ h₃ h₄ c = 1 := by
  have hnn : ∀ c : Fin 5, 0 ≤ L.rho5 k h₁ h₂ h₃ h₄ c := by
    intro c; rw [← L.pushforward_nu0_eq_rho5]
    exact pushforward_nonneg (fun x _ => L.nu0_nn k _ _ _ _ x) _ c
  refine ⟨hnn, ?_⟩
  rw [Fin.sum_univ_five]
  unfold LabelRule.rho5
  ring

/-- Helper: in any full-past fiber `h` with `pJ1 > 0`, the conditional 5-class law `q` is a
probability distribution on `Fin 5`! -/
lemma q_isProbDist {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (L : LabelRule n) (k : Fin n) (h : Tuple5 n) :
    let S := suppXYG F ×ˢ suppXYG F
    let μ := resampledDist F P L
    let fullPast : SpaceXYG n × SpaceXYG n → Tuple5 n := fun p => tuple5Prefix k.val (toTuple5 p)
    let pJ1 := pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p)) (true, h)
    0 < pJ1 →
    let q : Fin 5 → ℝ := fun c =>
      pushforward S μ
        (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
          stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1),
          fullPast p)) (true, c, h) / pJ1
    (∀ c : Fin 5, 0 ≤ q c) ∧ ∑ c : Fin 5, q c = 1 := by
  intro S μ fullPast pJ1 hpJ1 q
  have hμ := isProbDist_resampledDist F P hP L
  refine ⟨fun c => div_nonneg (pushforward_nonneg hμ.1 _ _) hpJ1.le, ?_⟩
  dsimp only [q]
  rw [← Finset.sum_div]
  have htot : ∑ c : Fin 5, pushforward S μ
      (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
        stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1),
        fullPast p)) (true, c, h) = pJ1 := by
    unfold pJ1 pushforward
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : SpaceXYG n × SpaceXYG n =>
        stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1))
      (t := (Finset.univ : Finset (Fin 5))) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro c _
    congr 1; ext p; simp only [Finset.mem_filter, Prod.mk.injEq]; tauto
  rw [htot, div_self hpJ1.ne']

/-- **Zero-Entropy Regime (`e_k = 0 ⇒ Δ_k ≥ 0`)**:
For any coordinate `k` with `e_k = 0`, if `L` uses `smallR F P k` at coordinate `k` and is
admissible, then `0 ≤ deltaCoord F P L k`! -/
theorem deltaCoord_zero_entropy_nonneg {n : ℕ} (F : Finset (Finset (Fin n)))
    (P : Finset (Fin n) → ℝ) (hP : IsProbDist F P) (L : LabelRule n) (hadm : L.Admissible F P)
    (k : Fin n)
    (hRk : ∀ g h₁ h₂ d, L.R k g h₁ h₂ d = smallR F P k h₁ h₂ d)
    (he0 : condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) = 0) :
    0 ≤ deltaCoord F P L k := by
  have hμ := isProbDist_resampledDist F P hP L
  -- Step 1: `Rmix k = smallR F P k`
  have hRmix : ∀ h₁ h₂ d, L.Rmix k h₁ h₂ d = smallR F P k h₁ h₂ d := by
    intro h₁ h₂ d; unfold LabelRule.Rmix
    rw [hRk false, hRk true, ← add_mul, L.hlam_sum k, one_mul]
  -- Step 2: `expectedLogR F P L k = u - 2 * e_k = u ≥ 0`!
  have hexp_ge : 0 ≤ expectedLogR F P L k := by
    rw [expectedLogR_eq_prefix_sum F P hP L k]
    set pref := finPrefix k.val
    set pA := pushforward F P pref
    have he_sum := condEntropy_coord_eq_sum_binEnt F P hP k
    change condEntropy F P (fun A => decide (k ∈ A)) pref =
      ∑ h ∈ F.image pref, pA h * FranklEntropy.binEnt (condAbsentProb F P k h) at he_sum
    have hterm : ∀ h₁ ∈ F.image pref, ∀ h₂ ∈ F.image pref,
        pA h₁ * pA h₂ *
        (condAbsentProb F P k h₁ * (1 - condAbsentProb F P k h₂) * Real.log (L.Rmix k h₁ h₂ 0) +
         (1 - condAbsentProb F P k h₁) * condAbsentProb F P k h₂ * Real.log (L.Rmix k h₁ h₂ 1) +
         (1 - condAbsentProb F P k h₁) * (1 - condAbsentProb F P k h₂) * Real.log (L.Rmix k h₁ h₂ 2)) =
        pA h₁ * pA h₂ * (FranklEntropy.binEnt (condAbsentProb F P k h₁ * condAbsentProb F P k h₂) -
          FranklEntropy.binEnt (condAbsentProb F P k h₁) -
          FranklEntropy.binEnt (condAbsentProb F P k h₂)) := by
      intro h₁ _ h₂ _
      congr 1
      rw [hRmix h₁ h₂ 0, hRmix h₁ h₂ 1, hRmix h₁ h₂ 2]
      have hx := condAbsentProb_mem_Icc F P hP k h₁
      have hy := condAbsentProb_mem_Icc F P hP k h₂
      have hsp := entropy_split_xy hx.1 hx.2 hy.1 hy.2
      convert hsp using 1
      unfold smallR; dsimp only
      by_cases hxy : condAbsentProb F P k h₁ * condAbsentProb F P k h₂ < 1 <;> simp [hxy]
    rw [Finset.sum_congr rfl (fun h₁ hh1 => Finset.sum_congr rfl (fun h₂ hh2 => hterm h₁ hh1 h₂ hh2))]
    -- Each `pA h * binEnt (Q h) = 0` since their nonnegative sum `e_k = 0`!
    have hzero_h : ∀ h ∈ F.image pref, pA h * FranklEntropy.binEnt (condAbsentProb F P k h) = 0 := by
      intro h hh
      have hnn : ∀ a ∈ F.image pref, 0 ≤ pA a * FranklEntropy.binEnt (condAbsentProb F P k a) := by
        intro a _
        have ha := condAbsentProb_mem_Icc F P hP k a
        exact mul_nonneg (pushforward_nonneg hP.1 _ _) (binEnt_nonneg ha.1 ha.2)
      have hle : pA h * FranklEntropy.binEnt (condAbsentProb F P k h) ≤
          ∑ a ∈ F.image pref, pA a * FranklEntropy.binEnt (condAbsentProb F P k a) :=
        Finset.single_le_sum hnn hh
      linarith [hnn h hh]
    apply Finset.sum_nonneg; intro h₁ hh1
    apply Finset.sum_nonneg; intro h₂ hh2
    have hx := condAbsentProb_mem_Icc F P hP k h₁
    have hy := condAbsentProb_mem_Icc F P hP k h₂
    have hxy0 : 0 ≤ condAbsentProb F P k h₁ * condAbsentProb F P k h₂ := mul_nonneg hx.1 hy.1
    have hxy1 : condAbsentProb F P k h₁ * condAbsentProb F P k h₂ ≤ 1 := by nlinarith
    have h1 := hzero_h h₁ hh1
    have h2 := hzero_h h₂ hh2
    have h3 : 0 ≤ pA h₁ * pA h₂ * FranklEntropy.binEnt (condAbsentProb F P k h₁ * condAbsentProb F P k h₂) :=
      mul_nonneg (mul_nonneg (pushforward_nonneg hP.1 _ _) (pushforward_nonneg hP.1 _ _))
        (binEnt_nonneg hxy0 hxy1)
    have hrew : pA h₁ * pA h₂ * (FranklEntropy.binEnt (condAbsentProb F P k h₁ * condAbsentProb F P k h₂) -
        FranklEntropy.binEnt (condAbsentProb F P k h₁) - FranklEntropy.binEnt (condAbsentProb F P k h₂)) =
      pA h₁ * pA h₂ * FranklEntropy.binEnt (condAbsentProb F P k h₁ * condAbsentProb F P k h₂) -
      pA h₂ * (pA h₁ * FranklEntropy.binEnt (condAbsentProb F P k h₁)) -
      pA h₁ * (pA h₂ * FranklEntropy.binEnt (condAbsentProb F P k h₂)) := by ring
    rw [hrew, h1, h2]; linarith
  -- Step 3: Every `pJ1 * (W(t, q) + 3 D(q ‖ ρ))` term is `≥ 0`!
  have hfib_nn : 0 ≤ ∑ h ∈ (suppXYG F ×ˢ suppXYG F).image (fun p => tuple5Prefix k.val (toTuple5 p)),
      let S := suppXYG F ×ˢ suppXYG F
      let μ := resampledDist F P L
      let fullPast := fun p => tuple5Prefix k.val (toTuple5 p)
      let pJ1 := pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p)) (true, h)
      let pJ0 := pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p)) (false, h)
      if pJ1 = 0 then 0
      else
        let t := pJ0 / pJ1
        let q : Fin 5 → ℝ := fun c =>
          pushforward S μ
            (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
              stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1),
              fullPast p)) (true, c, h) / pJ1
        pJ1 * (yzW t q + 3 * yzKL5 q (L.rho5 k h.1 h.2.1 h.2.2.1 h.2.2.2.1)) := by
    apply Finset.sum_nonneg; intro h _
    dsimp only
    set S := suppXYG F ×ˢ suppXYG F
    set μ := resampledDist F P L
    set fullPast : SpaceXYG n × SpaceXYG n → Tuple5 n := fun p => tuple5Prefix k.val (toTuple5 p)
    set pJ1 := pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p)) (true, h)
    set pJ0 := pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p)) (false, h)
    by_cases hpJ1 : pJ1 = 0
    · simp [hpJ1]
    · simp only [hpJ1, ↓reduceIte]
      have hpJ1_pos : 0 < pJ1 := lt_of_le_of_ne (pushforward_nonneg hμ.1 _ _) (Ne.symm hpJ1)
      have ht_nn : 0 ≤ pJ0 / pJ1 := div_nonneg (pushforward_nonneg hμ.1 _ _) hpJ1_pos.le
      have hq_pd := q_isProbDist F P hP L k h hpJ1_pos
      have hq_abs := q_abs_cont_rho5 F P hP L hadm k h hpJ1_pos
      have hρ_pd := rho5_isProbDist L k h.1 h.2.1 h.2.2.1 h.2.2.2.1
      set q : Fin 5 → ℝ := fun c =>
        pushforward S μ
          (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
            stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1),
            fullPast p)) (true, c, h) / pJ1
      have hW_nn : 0 ≤ yzW (pJ0 / pJ1) q := by
        have hW := yzW_ge_binEnt_sum4 ht_nn q hq_pd.1 hq_pd.2
        have hw0 : 0 ≤ q 0 + q 1 + q 2 + q 3 := by
          have := hq_pd.1 0; have := hq_pd.1 1; have := hq_pd.1 2; have := hq_pd.1 3; linarith
        have hw1 : q 0 + q 1 + q 2 + q 3 ≤ 1 := by
          have h5 : q 0 + q 1 + q 2 + q 3 + q 4 = 1 := by simpa [Fin.sum_univ_five] using hq_pd.2
          have := hq_pd.1 4; linarith
        linarith [binEnt_nonneg hw0 hw1]
      have hKL_nn : 0 ≤ yzKL5 q (L.rho5 k h.1 h.2.1 h.2.2.1 h.2.2.2.1) := by
        rw [yzKL5_eq_klDiv]
        exact klDiv_nonneg Finset.univ q (L.rho5 k h.1 h.2.1 h.2.2.1 h.2.2.2.1)
          ⟨fun c _ => hq_pd.1 c, hq_pd.2⟩ (fun c _ => hρ_pd.1 c) hρ_pd.2.le
          (fun c _ hc => hq_abs c hc)
      exact mul_nonneg hpJ1_pos.le (by linarith)
  unfold deltaCoord
  linarith

/-- **Small-Entropy Regime (`0 < e_k ≤ 1/5000 ∧ m_k ≥ 2999/5000 ⇒ Δ_k > 0`)**:
Bridges `YangZhangCore.deltaCoord` directly to `YangZhangLemma4.yang_zhang_lemma4_4002`! -/
theorem deltaCoord_small_entropy_pos_4002 {n : ℕ} (F : Finset (Finset (Fin n)))
    (P : Finset (Fin n) → ℝ) (hP : IsProbDist F P) (L : LabelRule n) (hadm : L.Admissible F P)
    (k : Fin n)
    (hRk : ∀ g h₁ h₂ d, L.R k g h₁ h₂ d = smallR F P k h₁ h₂ d)
    (hm_ge : (5997 / 10000 : ℝ) ≤ pushforward F P (fun A => decide (k ∈ A)) false)
    (he_pos : 0 < condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val))
    (he_le : condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) ≤ 1 / 5000) :
    0 < deltaCoord F P L k := by
  have hμ := isProbDist_resampledDist F P hP L
  have hμ_XYG := isProbDist_jointXYG F P hP L
  set pref := finPrefix k.val
  set pA := pushforward F P pref
  set Q : Finset (Fin n) → ℝ := condAbsentProb F P k
  set s := F.image pref
  have hpA_pd : IsProbDist s pA :=
    isProbDist_pushforward F s P pref hP (fun A hA _ => Finset.mem_image_of_mem pref hA)
  have hQ_bd : ∀ a ∈ s, 0 ≤ Q a ∧ Q a ≤ 1 := fun a _ => condAbsentProb_mem_Icc F P hP k a
  have hm_eq : ∑ a ∈ s, pA a * Q a = pushforward F P (fun A => decide (k ∈ A)) false :=
    expected_absent_eq F P hP k
  have he_eq : condEntropy F P (fun A => decide (k ∈ A)) pref =
      ∑ a ∈ s, pA a * FranklEntropy.binEnt (Q a) :=
    condEntropy_coord_eq_sum_binEnt F P hP k
  -- Step 1: `Rmix k = smallR F P k` and `5 e_k + 6 expectedLogR = 6 u - 7 e_k`!
  have hRmix : ∀ h₁ h₂ d, L.Rmix k h₁ h₂ d = smallR F P k h₁ h₂ d := by
    intro h₁ h₂ d; unfold LabelRule.Rmix
    rw [hRk false, hRk true, ← add_mul, L.hlam_sum k, one_mul]
  set u := ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * FranklEntropy.binEnt (Q a * Q b)
  set e := ∑ a ∈ s, pA a * FranklEntropy.binEnt (Q a)
  set m := ∑ a ∈ s, pA a * Q a
  have hexp_eq : expectedLogR F P L k = u - 2 * e := by
    rw [expectedLogR_eq_prefix_sum F P hP L k]
    have hterm : ∀ h₁ ∈ s, ∀ h₂ ∈ s,
        pA h₁ * pA h₂ *
        (Q h₁ * (1 - Q h₂) * Real.log (L.Rmix k h₁ h₂ 0) +
         (1 - Q h₁) * Q h₂ * Real.log (L.Rmix k h₁ h₂ 1) +
         (1 - Q h₁) * (1 - Q h₂) * Real.log (L.Rmix k h₁ h₂ 2)) =
        pA h₁ * pA h₂ * FranklEntropy.binEnt (Q h₁ * Q h₂) -
        pA h₂ * (pA h₁ * FranklEntropy.binEnt (Q h₁)) -
        pA h₁ * (pA h₂ * FranklEntropy.binEnt (Q h₂)) := by
      intro h₁ hh1 h₂ hh2
      rw [hRmix h₁ h₂ 0, hRmix h₁ h₂ 1, hRmix h₁ h₂ 2]
      have hx := hQ_bd h₁ hh1
      have hy := hQ_bd h₂ hh2
      have hsp := entropy_split_xy hx.1 hx.2 hy.1 hy.2
      have hmatch : Q h₁ * (1 - Q h₂) * Real.log (smallR F P k h₁ h₂ 0) +
          (1 - Q h₁) * Q h₂ * Real.log (smallR F P k h₁ h₂ 1) +
          (1 - Q h₁) * (1 - Q h₂) * Real.log (smallR F P k h₁ h₂ 2) =
          FranklEntropy.binEnt (Q h₁ * Q h₂) - FranklEntropy.binEnt (Q h₁) - FranklEntropy.binEnt (Q h₂) := by
        convert hsp using 1
        unfold smallR; dsimp only
        change Q h₁ * (1 - Q h₂) * Real.log (if Q h₁ * Q h₂ < 1 then Q h₁ * (1 - Q h₂) / (1 - Q h₁ * Q h₂) else 0) +
          (1 - Q h₁) * Q h₂ * Real.log (if Q h₁ * Q h₂ < 1 then (1 - Q h₁) * Q h₂ / (1 - Q h₁ * Q h₂) else 0) +
          (1 - Q h₁) * (1 - Q h₂) * Real.log (if Q h₁ * Q h₂ < 1 then (1 - Q h₁) * (1 - Q h₂) / (1 - Q h₁ * Q h₂) else 1) = _
        rfl
      rw [hmatch]; ring
    rw [Finset.sum_congr rfl (fun h₁ hh1 => Finset.sum_congr rfl (fun h₂ hh2 => hterm h₁ hh1 h₂ hh2))]
    simp_rw [Finset.sum_sub_distrib]
    have h1 : ∑ h₁ ∈ s, ∑ h₂ ∈ s, pA h₂ * (pA h₁ * FranklEntropy.binEnt (Q h₁)) = e := by
      apply Finset.sum_congr rfl; intro h₁ _
      rw [← Finset.sum_mul, hpA_pd.2, one_mul]
    have h2 : ∑ h₁ ∈ s, ∑ h₂ ∈ s, pA h₁ * (pA h₂ * FranklEntropy.binEnt (Q h₂)) = e := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro h₂ _
      rw [← Finset.sum_mul, hpA_pd.2, one_mul]
    change u - (∑ h₁ ∈ s, ∑ h₂ ∈ s, pA h₂ * (pA h₁ * FranklEntropy.binEnt (Q h₁))) -
      (∑ h₁ ∈ s, ∑ h₂ ∈ s, pA h₁ * (pA h₂ * FranklEntropy.binEnt (Q h₂))) = u - 2 * e
    rw [h1, h2]; ring
  -- Step 2: Fiber-by-fiber lower bound `(5/2) * f(S^A) * f(S^B) ≤ yzW t q + 3 * yzKL5 q ρ`!
  let fS : ℝ → ℝ := fun x => x * Real.sqrt (1 - x ^ 2)
  let S_pair : SpaceXYG n → ℝ := fun ω => splitProb (Q (pref ω.1)) (Q (pref ω.2.1))
  let S := suppXYG F ×ˢ suppXYG F
  let μ := resampledDist F P L
  let fullPast : SpaceXYG n × SpaceXYG n → Tuple5 n := fun p => tuple5Prefix k.val (toTuple5 p)
  have hfib_ge :
      (5 / 2 : ℝ) * (∑ p ∈ S, μ p * (if k ∈ p.1.1 ∪ p.1.2.1 then fS (S_pair p.1) * fS (S_pair p.2) else 0)) ≤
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
                fullPast p)) (true, c, h) / pJ1
          pJ1 * (yzW t q + 3 * yzKL5 q (L.rho5 k h.1 h.2.1 h.2.2.1 h.2.2.2.1)) := by
    -- Partition LHS over `h ∈ S.image fullPast`: on each fiber, `fS(S_pair p.1) * fS(S_pair p.2)` is constant!
    have hLHS_part :
        (5 / 2 : ℝ) * (∑ p ∈ S, μ p * (if k ∈ p.1.1 ∪ p.1.2.1 then fS (S_pair p.1) * fS (S_pair p.2) else 0)) =
        ∑ h ∈ S.image fullPast,
          pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p)) (true, h) *
          ((5 / 2 : ℝ) * (fS (splitProb (Q h.1) (Q h.2.1)) * fS (splitProb (Q h.2.2.1) (Q h.2.2.2.1)))) := by
      rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := fullPast) (t := S.image fullPast)
        (fun p hp => Finset.mem_image_of_mem _ hp)]
      apply Finset.sum_congr rfl; intro h _
      unfold pushforward
      have hfilt : S.filter (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p) = (true, h)) =
          (S.filter (fun p => fullPast p = h)).filter (fun p => k ∈ p.1.1 ∪ p.1.2.1) := by
        ext p; simp only [Finset.mem_filter, Prod.mk.injEq, decide_eq_true_eq]; tauto
      conv_rhs => rw [hfilt, Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p hp
      have hfp : fullPast p = h := (Finset.mem_filter.mp hp).2
      have h1 : pref p.1.1 = h.1 := by rw [← hfp]; rfl
      have h2 : pref p.1.2.1 = h.2.1 := by rw [← hfp]; rfl
      have h3 : pref p.2.1 = h.2.2.1 := by rw [← hfp]; rfl
      have h4 : pref p.2.2.1 = h.2.2.2.1 := by rw [← hfp]; rfl
      by_cases hk : k ∈ p.1.1 ∪ p.1.2.1
      · simp only [hk, ↓reduceIte, S_pair, h1, h2, h3, h4]; ring
      · simp [hk]
    rw [hLHS_part]
    apply Finset.sum_le_sum; intro h _
    dsimp only
    set pJ1 := pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p)) (true, h)
    set pJ0 := pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p)) (false, h)
    by_cases hpJ1 : pJ1 = 0
    · simp [hpJ1]
    · simp only [hpJ1, ↓reduceIte]
      have hpJ1_pos : 0 < pJ1 := lt_of_le_of_ne (pushforward_nonneg hμ.1 _ _) (Ne.symm hpJ1)
      apply mul_le_mul_of_nonneg_left _ hpJ1_pos.le
      have ht_nn : 0 ≤ pJ0 / pJ1 := div_nonneg (pushforward_nonneg hμ.1 _ _) hpJ1_pos.le
      have hq_pd := q_isProbDist F P hP L k h hpJ1_pos
      have hq_abs := q_abs_cont_rho5 F P hP L hadm k h hpJ1_pos
      have hρ_pd := rho5_isProbDist L k h.1 h.2.1 h.2.2.1 h.2.2.2.1
      set q : Fin 5 → ℝ := fun c =>
        pushforward S μ
          (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1),
            stateClass (pairState k p.1.1 p.1.2.1) (pairState k p.2.1 p.2.2.1),
            fullPast p)) (true, c, h) / pJ1
      set ρ := L.rho5 k h.1 h.2.1 h.2.2.1 h.2.2.2.1
      set sA := splitProb (Q h.1) (Q h.2.1)
      set sB := splitProb (Q h.2.2.1) (Q h.2.2.2.1)
      have hsA := splitProb_mem_Icc (condAbsentProb_mem_Icc F P hP k h.1).1
        (condAbsentProb_mem_Icc F P hP k h.1).2
        (condAbsentProb_mem_Icc F P hP k h.2.1).1 (condAbsentProb_mem_Icc F P hP k h.2.1).2
      have hsB := splitProb_mem_Icc (condAbsentProb_mem_Icc F P hP k h.2.2.1).1
        (condAbsentProb_mem_Icc F P hP k h.2.2.1).2
        (condAbsentProb_mem_Icc F P hP k h.2.2.2.1).1 (condAbsentProb_mem_Icc F P hP k h.2.2.2.1).2
      -- Compute `ρ 0 + ρ 1 + ρ 2 + ρ 3 = sA * sB`!
      have hρ_sum4 : ρ 0 + ρ 1 + ρ 2 + ρ 3 = sA * sB := by
        have hsum_R : ∀ g : Bool,
            L.R k g h.1 h.2.1 0 * L.R k g h.2.2.1 h.2.2.2.1 0 +
            L.R k g h.1 h.2.1 0 * L.R k g h.2.2.1 h.2.2.2.1 1 +
            L.R k g h.1 h.2.1 1 * L.R k g h.2.2.1 h.2.2.2.1 0 +
            L.R k g h.1 h.2.1 1 * L.R k g h.2.2.1 h.2.2.2.1 1 = sA * sB := by
          intro g
          rw [hRk g, hRk g, hRk g, hRk g]
          have h1 := smallR_split_sum F P k h.1 h.2.1
          have h2 := smallR_split_sum F P k h.2.2.1 h.2.2.2.1
          change smallR F P k h.1 h.2.1 0 * smallR F P k h.2.2.1 h.2.2.2.1 0 +
            smallR F P k h.1 h.2.1 0 * smallR F P k h.2.2.1 h.2.2.2.1 1 +
            smallR F P k h.1 h.2.1 1 * smallR F P k h.2.2.1 h.2.2.2.1 0 +
            smallR F P k h.1 h.2.1 1 * smallR F P k h.2.2.1 h.2.2.2.1 1 = sA * sB
          calc _ = (smallR F P k h.1 h.2.1 0 + smallR F P k h.1 h.2.1 1) *
                   (smallR F P k h.2.2.1 h.2.2.2.1 0 + smallR F P k h.2.2.1 h.2.2.2.1 1) := by ring
            _ = sA * sB := by rw [h1, h2]
        have hlam := L.hlam_sum k
        have hf := hsum_R false
        have ht := hsum_R true
        change (L.lam k false * L.R k false h.1 h.2.1 0 * L.R k false h.2.2.1 h.2.2.2.1 0 +
                L.lam k true * L.R k true h.1 h.2.1 0 * L.R k true h.2.2.1 h.2.2.2.1 0) +
               (L.lam k false * L.R k false h.1 h.2.1 0 * L.R k false h.2.2.1 h.2.2.2.1 1 +
                L.lam k true * L.R k true h.1 h.2.1 0 * L.R k true h.2.2.1 h.2.2.2.1 1) +
               (L.lam k false * L.R k false h.1 h.2.1 1 * L.R k false h.2.2.1 h.2.2.2.1 0 +
                L.lam k true * L.R k true h.1 h.2.1 1 * L.R k true h.2.2.1 h.2.2.2.1 0) +
               (L.lam k false * L.R k false h.1 h.2.1 1 * L.R k false h.2.2.1 h.2.2.2.1 1 +
                L.lam k true * L.R k true h.1 h.2.1 1 * L.R k true h.2.2.1 h.2.2.2.1 1) = sA * sB
        linear_combination L.lam k false * hf + L.lam k true * ht + (sA * sB) * hlam
      have hsp_f := split_prod_ge_f hsA.1 hsA.2 hsB.1 hsB.2
      set a := sA * sB
      have ha0 : 0 ≤ a := mul_nonneg hsA.1 hsB.1
      have ha1 : a ≤ 1 := by nlinarith [hsA.1, hsA.2, hsB.1, hsB.2]
      have hW_ge := yzW_ge_binEnt_sum4 ht_nn q hq_pd.1 hq_pd.2
      set w := q 0 + q 1 + q 2 + q 3
      have hw0 : 0 ≤ w := by have := hq_pd.1 0; have := hq_pd.1 1; have := hq_pd.1 2; have := hq_pd.1 3; linarith
      have hw1 : w ≤ 1 := by
        have h5 : w + q 4 = 1 := by simpa [w, Fin.sum_univ_five] using hq_pd.2
        have := hq_pd.1 4; linarith
      have hKL_nn : 0 ≤ yzKL5 q ρ := by
        rw [yzKL5_eq_klDiv]
        exact klDiv_nonneg Finset.univ q ρ ⟨fun c _ => hq_pd.1 c, hq_pd.2⟩
          (fun c _ => hρ_pd.1 c) hρ_pd.2.le (fun c _ hc => hq_abs c hc)
      -- Split `a = 0`, `a = 1`, or `0 < a < 1`!
      by_cases ha_int : 0 < a ∧ a < 1
      · have hbinKL := binKL_le_yzKL5 q ρ hq_pd.1 hq_pd.2 hρ_pd.1 hρ_pd.2 hq_abs
        dsimp only at hbinKL
        rw [hρ_sum4] at hbinKL
        have hl4 := YangZhangLemma4.binEnt_add_three_kl_ge hw0 hw1 ha_int.1 ha_int.2
        rw [← binEnt_eq_l4BinEnt] at hl4
        linarith
      · have ha01 : a * (1 - a) = 0 := by
          rcases eq_or_lt_of_le ha0 with h0 | hpos
          · rw [← h0]; ring
          · have h1 : a = 1 := le_antisymm ha1 (not_lt.mp (fun hlt => ha_int ⟨hpos, hlt⟩))
            rw [h1]; ring
        have hW_nn : 0 ≤ yzW (pJ0 / pJ1) q := le_trans (binEnt_nonneg hw0 hw1) hW_ge
        linarith
  -- Step 3: Apply `condIID2_scalar_sq_ge` (Cauchy–Schwarz) to `fS (S_pair ω)`!
  set Fsplit := ∑ a ∈ s, ∑ b ∈ s, pA a * pA b *
    (if Q a * Q b < 1 then
      let Sv := (Q a + Q b - 2 * Q a * Q b) / (1 - Q a * Q b)
      (1 - Q a * Q b) * (Sv * Real.sqrt (1 - Sv ^ 2))
     else 0)
  have hm_lt1 : m < 1 := by
    by_contra hge
    have hle1 : m ≤ 1 := by
      calc m = ∑ a ∈ s, pA a * Q a := rfl
        _ ≤ ∑ a ∈ s, pA a * 1 := Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (hQ_bd a ha).2 (hpA_pd.1 a ha))
        _ = 1 := by simp [hpA_pd.2]
    have hm1 : m = 1 := le_antisymm hle1 (not_lt.mp hge)
    have hsum0 : ∑ a ∈ s, pA a * (1 - Q a) = 0 := by
      have : ∑ a ∈ s, pA a * (1 - Q a) = (∑ a ∈ s, pA a) - m := by
        simp only [m, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _; ring
      linarith [hpA_pd.2]
    have he0 : e = 0 := by
      apply Finset.sum_eq_zero; intro a ha
      have h0 : pA a * (1 - Q a) = 0 := by
        have hnn : ∀ b ∈ s, 0 ≤ pA b * (1 - Q b) := fun b hb => mul_nonneg (hpA_pd.1 b hb) (by linarith [(hQ_bd b hb).2])
        linarith [Finset.single_le_sum hnn ha, hnn a ha]
      rcases mul_eq_zero.mp h0 with hpa | h1q
      · simp [hpa]
      · have hq1 : Q a = 1 := by linarith
        simp [hq1, FranklEntropy.binEnt_one]
    linarith [he_eq]
  -- Evaluate `PJ = ∑ ω ∈ suppXYG F, if k ∈ ω.1 ∪ ω.2.1 then jointXYG P L ω else 0 = 1 - m^2`
  have hPJ_eq : (∑ ω ∈ suppXYG F, if decide (k ∈ (mapZG ω).1) = true then jointXYG P L ω else 0) =
      1 - m ^ 2 := by
    have hstep : ∑ ω ∈ suppXYG F, (if k ∈ ω.1 ∪ ω.2.1 then jointXYG P L ω else 0) =
        ∑ X ∈ F, ∑ Y ∈ F, (if k ∈ X ∪ Y then P X * P Y else 0) := by
      unfold suppXYG; rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro X _
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro Y _
      by_cases hk : k ∈ X ∪ Y
      · simp only [hk, ↓reduceIte, jointXYG]; rw [← Finset.mul_sum, L.wordProb_sum, mul_one]
      · simp [hk]
    change ∑ ω ∈ suppXYG F, (if decide (k ∈ ω.1 ∪ ω.2.1) = true then jointXYG P L ω else 0) = 1 - m ^ 2
    simp only [decide_eq_true_eq]
    rw [hstep]
    -- `∑_{X,Y} 1_{k ∈ X ∪ Y} P(X) P(Y) = 1 - ∑_{X,Y} 1_{k ∉ X ∧ k ∉ Y} P(X) P(Y) = 1 - m^2`
    have hcomp : (∑ X ∈ F, ∑ Y ∈ F, if k ∈ X ∪ Y then P X * P Y else 0) +
        (∑ X ∈ F, ∑ Y ∈ F, if k ∉ X ∧ k ∉ Y then P X * P Y else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ X ∈ F, (∑ Y ∈ F, if k ∈ X ∪ Y then P X * P Y else 0) +
          (∑ Y ∈ F, if k ∉ X ∧ k ∉ Y then P X * P Y else 0) = P X := by
        intro X _
        rw [← Finset.sum_add_distrib]
        have h2 : ∀ Y ∈ F, (if k ∈ X ∪ Y then P X * P Y else 0) +
            (if k ∉ X ∧ k ∉ Y then P X * P Y else 0) = P X * P Y := by
          intro Y _
          by_cases hX : k ∈ X <;> by_cases hY : k ∈ Y <;> simp [Finset.mem_union, hX, hY]
        rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, hP.2, mul_one]
      rw [Finset.sum_congr rfl h1, hP.2]
    have hnot : (∑ X ∈ F, ∑ Y ∈ F, if k ∉ X ∧ k ∉ Y then P X * P Y else 0) = m ^ 2 := by
      rw [sq, hm_eq]
      unfold pushforward
      rw [Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro X _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro Y _
      by_cases hX : k ∈ X <;> by_cases hY : k ∈ Y <;> simp [hX, hY]
    linarith
  -- Evaluate `MF = ∑ ω ∈ suppXYG F, if k ∈ ω.1 ∪ ω.2.1 then jointXYG P L ω * fS (S_pair ω) else 0 = Fsplit`
  have hMF_eq : (∑ ω ∈ suppXYG F, if decide (k ∈ (mapZG ω).1) = true then jointXYG P L ω * fS (S_pair ω) else 0) =
      Fsplit := by
    change ∑ ω ∈ suppXYG F, (if decide (k ∈ ω.1 ∪ ω.2.1) = true then jointXYG P L ω * fS (S_pair ω) else 0) = Fsplit
    simp only [decide_eq_true_eq]
    have hstep : ∑ ω ∈ suppXYG F, (if k ∈ ω.1 ∪ ω.2.1 then jointXYG P L ω * fS (S_pair ω) else 0) =
        ∑ X ∈ F, ∑ Y ∈ F, P X * P Y * (if k ∈ X ∪ Y then fS (splitProb (Q (pref X)) (Q (pref Y))) else 0) := by
      unfold suppXYG; rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro X _
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro Y _
      by_cases hk : k ∈ X ∪ Y
      · simp only [hk, ↓reduceIte, jointXYG, S_pair]
        rw [← Finset.sum_mul, ← Finset.mul_sum, L.wordProb_sum, mul_one]
      · simp [hk]
    rw [hstep]
    -- Partition `X, Y ∈ F` by `a = pref X`, `b = pref Y`!
    rw [← Finset.sum_fiberwise_of_maps_to (g := pref) (t := s) (fun A hA => Finset.mem_image_of_mem pref hA)]
    apply Finset.sum_congr rfl; intro a ha
    rw [Finset.sum_comm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := pref) (t := s) (fun A hA => Finset.mem_image_of_mem pref hA)]
    apply Finset.sum_congr rfl; intro b hb
    rw [Finset.sum_comm]
    -- Inside fiber `(a, b)`, `P(k ∈ X ∪ Y | pref X = a, pref Y = b) = pA a * pA b * (1 - Q a * Q b)`!
    have hfib_sum : ∑ X ∈ F.filter (fun A => pref A = a), ∑ Y ∈ F.filter (fun A => pref A = b),
        P X * P Y * (if k ∈ X ∪ Y then fS (splitProb (Q (pref X)) (Q (pref Y))) else 0) =
        (∑ X ∈ F.filter (fun A => pref A = a), ∑ Y ∈ F.filter (fun A => pref A = b),
          if k ∈ X ∪ Y then P X * P Y else 0) * fS (splitProb (Q a) (Q b)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro X hX
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro Y hY
      rw [(Finset.mem_filter.mp hX).2, (Finset.mem_filter.mp hY).2]
      by_cases hk : k ∈ X ∪ Y <;> simp [hk]
    rw [hfib_sum]
    have hprob_ab : (∑ X ∈ F.filter (fun A => pref A = a), ∑ Y ∈ F.filter (fun A => pref A = b),
        if k ∈ X ∪ Y then P X * P Y else 0) = pA a * pA b * (1 - Q a * Q b) := by
      set F1 := F.filter (fun A => pref A = a)
      set F2 := F.filter (fun A => pref A = b)
      have hcomp : (∑ X ∈ F1, ∑ Y ∈ F2, if k ∈ X ∪ Y then P X * P Y else 0) +
          (∑ X ∈ F1, ∑ Y ∈ F2, if k ∉ X ∧ k ∉ Y then P X * P Y else 0) = pA a * pA b := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ X ∈ F1, (∑ Y ∈ F2, if k ∈ X ∪ Y then P X * P Y else 0) +
            (∑ Y ∈ F2, if k ∉ X ∧ k ∉ Y then P X * P Y else 0) = P X * pA b := by
          intro X _
          rw [← Finset.sum_add_distrib]
          have h2 : ∀ Y ∈ F2, (if k ∈ X ∪ Y then P X * P Y else 0) +
              (if k ∉ X ∧ k ∉ Y then P X * P Y else 0) = P X * P Y := by
            intro Y _; by_cases hX : k ∈ X <;> by_cases hY : k ∈ Y <;> simp [Finset.mem_union, hX, hY]
          rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]; rfl
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]; rfl
      have hnot : (∑ X ∈ F1, ∑ Y ∈ F2, if k ∉ X ∧ k ∉ Y then P X * P Y else 0) =
          pA a * pA b * (Q a * Q b) := by
        have hp1f : ∑ X ∈ F1, (if k ∉ X then P X else 0) = pA a * Q a := by
          have hpf : ∑ X ∈ F1, (if k ∉ X then P X else 0) =
              pushforward F P (fun A => (decide (k ∈ A), pref A)) (false, a) := by
            rw [← Finset.sum_filter]; unfold pushforward; congr 1; ext A
            simp only [F1, Finset.mem_filter, Prod.mk.injEq, decide_eq_false_iff_not]; tauto
          rw [hpf]
          by_cases hpa : pA a = 0
          · simp only [hpa, zero_mul]
            have hle : pushforward F P (fun A => (decide (k ∈ A), pref A)) (false, a) ≤ pA a := by
              unfold pA pushforward; apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro A hA; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, (Prod.mk.inj (Finset.mem_filter.mp hA).2).2⟩
              · intro A hA _; exact hP.1 A (Finset.mem_filter.mp hA).1
            linarith [pushforward_nonneg hP.1 (fun A => (decide (k ∈ A), pref A)) (false, a)]
          · exact (mul_div_cancel₀ _ hpa).symm
        have hp2f : ∑ Y ∈ F2, (if k ∉ Y then P Y else 0) = pA b * Q b := by
          have hpf : ∑ Y ∈ F2, (if k ∉ Y then P Y else 0) =
              pushforward F P (fun A => (decide (k ∈ A), pref A)) (false, b) := by
            rw [← Finset.sum_filter]; unfold pushforward; congr 1; ext A
            simp only [F2, Finset.mem_filter, Prod.mk.injEq, decide_eq_false_iff_not]; tauto
          rw [hpf]
          by_cases hpb : pA b = 0
          · simp only [hpb, zero_mul]
            have hle : pushforward F P (fun A => (decide (k ∈ A), pref A)) (false, b) ≤ pA b := by
              unfold pA pushforward; apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro A hA; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, (Prod.mk.inj (Finset.mem_filter.mp hA).2).2⟩
              · intro A hA _; exact hP.1 A (Finset.mem_filter.mp hA).1
            linarith [pushforward_nonneg hP.1 (fun A => (decide (k ∈ A), pref A)) (false, b)]
          · exact (mul_div_cancel₀ _ hpb).symm
        have hfac : ∑ X ∈ F1, ∑ Y ∈ F2, (if k ∉ X ∧ k ∉ Y then P X * P Y else 0) =
            (∑ X ∈ F1, if k ∉ X then P X else 0) * (∑ Y ∈ F2, if k ∉ Y then P Y else 0) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro X _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro Y _
          by_cases hX : k ∈ X <;> by_cases hY : k ∈ Y <;> simp [hX, hY]
        rw [hfac, hp1f, hp2f]; ring
      linarith
    rw [hprob_ab]
    by_cases hxy : Q a * Q b < 1
    · simp only [hxy, ↓reduceIte, splitProb, fS]; ring
    · simp only [hxy, ↓reduceIte, splitProb, fS, zero_mul, mul_zero]
  have hPJ_pos : 0 < 1 - m ^ 2 := by nlinarith [hm_ge, hm_eq]
  have hcs := condIID2_scalar_sq_ge (suppXYG F) (jointXYG P L) mapZG hμ_XYG.1
    (fun z => decide (k ∈ z.1)) (fun ω => fS (S_pair ω)) (by rw [hPJ_eq]; exact hPJ_pos)
  rw [hPJ_eq, hMF_eq] at hcs
  have hcs' : Fsplit ^ 2 / (1 - m ^ 2) ≤
      ∑ p ∈ S, μ p * (if k ∈ p.1.1 ∪ p.1.2.1 then fS (S_pair p.1) * fS (S_pair p.2) else 0) := by
    convert hcs using 1
    apply Finset.sum_congr rfl; intro p _; simp [mapZG, μ, resampledDist]
  -- Step 4: Invoke `YangZhangLemma4.yang_zhang_lemma4_4002`!
  have hl4 := YangZhangLemma4.yang_zhang_lemma4_4002 s pA Q hpA_pd.1 hpA_pd.2 hQ_bd
    (by linarith [hm_eq])
    (by
      have hconv : ∑ a ∈ s, pA a * YangZhangLemma4.binEnt (Q a) = e := by
        apply Finset.sum_congr rfl; intro a _; rw [← binEnt_eq_l4BinEnt]
      linarith [he_eq])
    (by
      have hconv : ∑ a ∈ s, pA a * YangZhangLemma4.binEnt (Q a) = e := by
        apply Finset.sum_congr rfl; intro a _; rw [← binEnt_eq_l4BinEnt]
      linarith [he_eq])
  dsimp only at hl4
  have hu_conv : (∑ a ∈ s, ∑ b ∈ s, pA a * pA b * YangZhangLemma4.binEnt (Q a * Q b)) = u := by
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    rw [← binEnt_eq_l4BinEnt]
  have he_conv : (∑ a ∈ s, pA a * YangZhangLemma4.binEnt (Q a)) = e := by
    apply Finset.sum_congr rfl; intro a _; rw [← binEnt_eq_l4BinEnt]
  rw [hu_conv, he_conv] at hl4
  change 0 < 6 * u - 7 * e + (5 / 2) * Fsplit ^ 2 / (1 - m ^ 2) at hl4
  unfold deltaCoord
  dsimp only
  have h5_6 : 5 * condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) +
      6 * expectedLogR F P L k = 6 * u - 7 * e := by
    rw [he_eq, hexp_eq]; ring
  have h52 : (5 / 2 : ℝ) * (Fsplit ^ 2 / (1 - m ^ 2)) = (5 / 2 : ℝ) * Fsplit ^ 2 / (1 - m ^ 2) := by ring
  linarith

end YZSmall

end
