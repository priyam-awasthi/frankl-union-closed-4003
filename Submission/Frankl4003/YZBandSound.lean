module
-- Adapted from lukeivers/frankl-union-closed-4002-lean4 @ 5a66e6cc (Apache-2.0): imports renamed to Submission.Frankl4003.*.

public import Submission.Frankl4003.YZCertCheck
public import Submission.Frankl4003.YZSmall

/-
Frankl's Union-Closed Sets Conjecture — Lean 4.36.0 Certification Library
Module: `YZBandSound.lean`
Grid Interpolation, Separate-Concavity Chord Lemma, and Band Positivity:
1. Deterministic grid interval selector `gridIdx B x : Fin B.n` with `x ∈ [x_i, x_{i+1}]`.
2. Piecewise-linear interpolation `interpK, interpL, interpN` and `interpI B x y`.
3. **Separate-Concavity Chord Lemma (`rect_corner_bound`)**: 4-corner positivity implies
   strict positivity on the ENTIRE closed rectangle `[x_j, x_{j+1}] × [x_i, x_{i+1}]`.
4. Band label rule `bandR` (with `a ↔ 1 - a` swap when `idx(x) < idx(y)` — zero set reordering!),
   permutation-invariance bridge for all `(swapped_A, swapped_B, rec_A > rec_B)`, and
   **`deltaCoord_band_pos`**: `BandWellFormed B ∧ BandPairsValid B ∧ BandCornersValid B ∧ m_k ≥ m_target ∧ lo ≤ e_k ≤ hi ⇒ 0 < deltaCoord F P L k`!
Zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section

open Finset BigOperators FranklEntropy YangZhangLemma3 YangZhangCore YZSmall YZCertCheck

namespace YZBandSound

local instance instDecEqTuple5 {n : ℕ} : DecidableEq (Tuple5 n) := inferInstance
local instance instDecEqSpaceXYG {n : ℕ} : DecidableEq (SpaceXYG n) := inferInstance

/-! ### Section 1: Grid Geometry & Piecewise-Linear Interpolation -/

lemma nodes_strictMono {B : BandSpec} (hB : BandWellFormed B) :
    StrictMono B.nodes := by
  have hstep : ∀ i : Fin B.n, B.nodes i.castSucc < B.nodes i.succ := hB.2.2.2.2.2.2.2.2.1
  intro a b hab
  have hnat : ∀ d : ℕ, ∀ i : Fin (B.n + 1), (h : i.val + d + 1 < B.n + 1) →
      B.nodes i < B.nodes ⟨i.val + d + 1, h⟩ := by
    intro d
    induction d with
    | zero =>
      intro i h
      exact hstep ⟨i.val, by omega⟩
    | succ d ih =>
      intro i h
      have h1 := ih i (by omega)
      have h2 := hstep ⟨i.val + d + 1, by omega⟩
      exact lt_trans h1 h2
  have hd : b.val = a.val + (b.val - a.val - 1) + 1 := by
    have : a.val < b.val := hab; omega
  have hlt := hnat (b.val - a.val - 1) a (by omega)
  convert hlt using 2
  exact Fin.ext hd

lemma nodes_le_M {B : BandSpec} (hB : BandWellFormed B) (i : Fin (B.n + 1)) :
    B.nodes i ≤ B.M := by
  have hmono := (nodes_strictMono hB).monotone
  have hle : i ≤ Fin.last B.n := Fin.le_last i
  have := hmono hle
  rwa [hB.2.2.2.2.2.2.2.1] at this

/-- Grid point `x_i = B.nodes i / B.M ∈ [0, 1]`. -/
noncomputable def nodeX (B : BandSpec) (i : Fin (B.n + 1)) : ℝ :=
  (B.nodes i : ℝ) / (B.M : ℝ)

lemma nodeX_zero {B : BandSpec} (hB : BandWellFormed B) : nodeX B 0 = 0 := by
  unfold nodeX; rw [hB.2.2.2.2.2.2.1]; simp

lemma nodeX_last {B : BandSpec} (hB : BandWellFormed B) : nodeX B (Fin.last B.n) = 1 := by
  unfold nodeX; rw [hB.2.2.2.2.2.2.2.1]
  have hMr : (B.M : ℝ) ≠ 0 := by exact_mod_cast hB.1.ne'
  exact div_self hMr

lemma nodeX_lt_succ {B : BandSpec} (hB : BandWellFormed B) (i : Fin B.n) :
    nodeX B i.castSucc < nodeX B i.succ := by
  unfold nodeX
  have hMr : (0 : ℝ) < B.M := by exact_mod_cast hB.1
  exact div_lt_div_of_pos_right (by exact_mod_cast hB.2.2.2.2.2.2.2.2.1 i) hMr

lemma nodeX_mem_Icc {B : BandSpec} (hB : BandWellFormed B) (i : Fin (B.n + 1)) :
    0 ≤ nodeX B i ∧ nodeX B i ≤ 1 := by
  unfold nodeX
  have hMr : (0 : ℝ) < B.M := by exact_mod_cast hB.1
  exact ⟨by positivity, (div_le_one hMr).mpr (by exact_mod_cast nodes_le_M hB i)⟩

/-- Deterministic grid interval index for `x ∈ [0, 1]`: finds the least `i : Fin B.n` with
`x ≤ nodeX B i.succ` (falling back to the last interval `⟨B.n - 1, _⟩` if `x > 1`). -/
noncomputable def gridIdx (B : BandSpec) (hB : BandWellFormed B) (x : ℝ) : Fin B.n :=
  let s := (Finset.univ : Finset (Fin B.n)).filter (fun i => x ≤ nodeX B i.succ)
  if hne : s.Nonempty then s.min' hne else ⟨B.n - 1, by have := hB.2.2.2.2.2.1; omega⟩

lemma gridIdx_mem_Icc {B : BandSpec} (hB : BandWellFormed B) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    nodeX B (gridIdx B hB x).castSucc ≤ x ∧ x ≤ nodeX B (gridIdx B hB x).succ := by
  unfold gridIdx
  set s := (Finset.univ : Finset (Fin B.n)).filter (fun i => x ≤ nodeX B i.succ)
  have hlast : (⟨B.n - 1, by have := hB.2.2.2.2.2.1; omega⟩ : Fin B.n) ∈ s := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsucc : (⟨B.n - 1, by have := hB.2.2.2.2.2.1; omega⟩ : Fin B.n).succ = Fin.last B.n := by
      ext; simp; have := hB.2.2.2.2.2.1; omega
    rw [hsucc, nodeX_last hB]; exact hx1
  have hne : s.Nonempty := ⟨_, hlast⟩
  simp only [hne, ↓reduceDIte]
  set i := s.min' hne
  have hi_mem : i ∈ s := Finset.min'_mem s hne
  have hi_right : x ≤ nodeX B i.succ := (Finset.mem_filter.mp hi_mem).2
  refine ⟨?_, hi_right⟩
  by_cases hi0 : i.val = 0
  · have hcast0 : i.castSucc = 0 := Fin.ext hi0
    rw [hcast0, nodeX_zero hB]; exact hx0
  · let prev : Fin B.n := ⟨i.val - 1, by omega⟩
    have hprev_lt : prev < i := by show i.val - 1 < i.val; omega
    have hprev_not : prev ∉ s := fun h => not_lt_of_ge (Finset.min'_le s prev h) hprev_lt
    have hnot_le : ¬(x ≤ nodeX B prev.succ) := fun h => hprev_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hsucc_eq : prev.succ = i.castSucc := by ext; simp [prev]; omega
    rw [← hsucc_eq]; linarith

/-- Piecewise-linear interpolation of a node function `f : Fin (B.n + 1) → ℝ` on `[0, 1]`. -/
noncomputable def interpLin (B : BandSpec) (hB : BandWellFormed B)
    (f : Fin (B.n + 1) → ℝ) (x : ℝ) : ℝ :=
  let i := gridIdx B hB x
  let x0 := nodeX B i.castSucc
  let x1 := nodeX B i.succ
  let θ := (x - x0) / (x1 - x0)
  (1 - θ) * f i.castSucc + θ * f i.succ

/-- Interpolation equals exact convex combination on ANY grid interval `j` containing `x`!
(Matches on shared endpoints `x = nodeX B j.castSucc` or `x = nodeX B j.succ` too!) -/
lemma interpLin_eq_on_interval {B : BandSpec} (hB : BandWellFormed B)
    (f : Fin (B.n + 1) → ℝ) (j : Fin B.n) {x : ℝ}
    (hxL : nodeX B j.castSucc ≤ x) (hxR : x ≤ nodeX B j.succ) :
    let θ := (x - nodeX B j.castSucc) / (nodeX B j.succ - nodeX B j.castSucc)
    interpLin B hB f x = (1 - θ) * f j.castSucc + θ * f j.succ := by
  intro θ
  have hx0 : 0 ≤ x := le_trans (nodeX_mem_Icc hB j.castSucc).1 hxL
  have hx1 : x ≤ 1 := le_trans hxR (nodeX_mem_Icc hB j.succ).2
  set i := gridIdx B hB x
  have hi := gridIdx_mem_Icc hB hx0 hx1
  have hmono := nodes_strictMono hB
  have hMr : (0 : ℝ) < B.M := by exact_mod_cast hB.1
  have hnode_lt : ∀ a b : Fin (B.n + 1), a < b → nodeX B a < nodeX B b := fun a b hab =>
    div_lt_div_of_pos_right (by exact_mod_cast hmono hab) hMr
  have hdx_j : 0 < nodeX B j.succ - nodeX B j.castSucc := by linarith [nodeX_lt_succ hB j]
  have hdx_i : 0 < nodeX B i.succ - nodeX B i.castSucc := by linarith [nodeX_lt_succ hB i]
  by_cases hij : i = j
  · subst hij; rfl
  · -- Since `i ≠ j` and both intervals contain `x`, `x` MUST be their unique shared boundary!
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · -- `i < j`, so `i.succ ≤ j.castSucc`, hence `nodeX B i.succ ≤ nodeX B j.castSucc ≤ x ≤ nodeX B i.succ`!
      have hle : i.succ ≤ j.castSucc := by show i.val + 1 ≤ j.val; exact hlt
      have hnx_le : nodeX B i.succ ≤ nodeX B j.castSucc := by
        rcases eq_or_lt_of_le hle with hEq | hLt
        · rw [hEq]
        · exact (hnode_lt _ _ hLt).le
      have hx_eq_i : x = nodeX B i.succ := le_antisymm hi.2 (le_trans hnx_le hxL)
      have hx_eq_j : x = nodeX B j.castSucc := le_antisymm (le_trans hi.2 hnx_le) hxL
      have hEq_idx : i.succ = j.castSucc := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · linarith [hnode_lt _ _ h1]
        · linarith [hnode_lt _ _ h2]
      unfold interpLin; dsimp only
      change (1 - (x - nodeX B i.castSucc) / (nodeX B i.succ - nodeX B i.castSucc)) * f i.castSucc +
        (x - nodeX B i.castSucc) / (nodeX B i.succ - nodeX B i.castSucc) * f i.succ =
        (1 - θ) * f j.castSucc + θ * f j.succ
      have hθ0 : θ = 0 := by simp only [θ, hx_eq_j, sub_self, zero_div]
      have hθi : (x - nodeX B i.castSucc) / (nodeX B i.succ - nodeX B i.castSucc) = 1 := by
        rw [hx_eq_i, div_self hdx_i.ne']
      rw [hθ0, hθi, hEq_idx]; ring
    · -- `j < i` is impossible because `gridIdx` chose the MINIMAL interval with `x ≤ nodeX B ·.succ`!
      exfalso
      set s := (Finset.univ : Finset (Fin B.n)).filter (fun r => x ≤ nodeX B r.succ)
      have hj_mem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxR⟩
      have hne : s.Nonempty := ⟨j, hj_mem⟩
      have hi_eq : i = s.min' hne := by
        show gridIdx B hB x = s.min' hne
        unfold gridIdx
        change (if hne' : s.Nonempty then s.min' hne' else _) = s.min' hne
        simp only [hne, ↓reduceDIte]
      have hle := Finset.min'_le s j hj_mem
      rw [← hi_eq] at hle
      exact not_lt_of_ge hle hgt

/-- Interpolated column functions `K(x), L(x), N(x)` (all scaled by `1 / B.M`). -/
noncomputable def interpK (B : BandSpec) (hB : BandWellFormed B) (x : ℝ) : ℝ :=
  interpLin B hB (fun i => ((B.cols i).1 : ℝ) / (B.M : ℝ)) x

noncomputable def interpL (B : BandSpec) (hB : BandWellFormed B) (x : ℝ) : ℝ :=
  interpLin B hB (fun i => ((B.cols i).2.1 : ℝ) / (B.M : ℝ)) x

noncomputable def interpN (B : BandSpec) (hB : BandWellFormed B) (x : ℝ) : ℝ :=
  interpLin B hB (fun i => ((B.cols i).2.2 : ℝ) / (B.M : ℝ)) x

lemma interpK_nn {B : BandSpec} (hB : BandWellFormed B) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ interpK B hB x := by
  unfold interpK interpLin; dsimp only
  have hi := gridIdx_mem_Icc hB hx0 hx1
  have hdx : 0 < nodeX B (gridIdx B hB x).succ - nodeX B (gridIdx B hB x).castSucc := by
    linarith [nodeX_lt_succ hB (gridIdx B hB x)]
  have hθ0 : 0 ≤ (x - nodeX B (gridIdx B hB x).castSucc) / (nodeX B (gridIdx B hB x).succ - nodeX B (gridIdx B hB x).castSucc) :=
    div_nonneg (by linarith [hi.1]) hdx.le
  have hθ1 : (x - nodeX B (gridIdx B hB x).castSucc) / (nodeX B (gridIdx B hB x).succ - nodeX B (gridIdx B hB x).castSucc) ≤ 1 :=
    (div_le_one hdx).mpr (by linarith [hi.2])
  have hMr : (0 : ℝ) < B.M := by exact_mod_cast hB.1
  exact add_nonneg (mul_nonneg (by linarith) (by positivity)) (mul_nonneg hθ0 (by positivity))

lemma interpL_bounds {B : BandSpec} (hB : BandWellFormed B) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ interpL B hB x ∧ interpL B hB x ≤ 5 / 2 := by
  unfold interpL interpLin; dsimp only
  have hi := gridIdx_mem_Icc hB hx0 hx1
  have hdx : 0 < nodeX B (gridIdx B hB x).succ - nodeX B (gridIdx B hB x).castSucc := by
    linarith [nodeX_lt_succ hB (gridIdx B hB x)]
  set θ := (x - nodeX B (gridIdx B hB x).castSucc) / (nodeX B (gridIdx B hB x).succ - nodeX B (gridIdx B hB x).castSucc)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hi.1]) hdx.le
  have hθ1 : θ ≤ 1 := (div_le_one hdx).mpr (by linarith [hi.2])
  have hMr : (0 : ℝ) < B.M := by exact_mod_cast hB.1
  have hbd : ∀ a : Fin (B.n + 1), ((B.cols a).2.1 : ℝ) / (B.M : ℝ) ≤ 5 / 2 := by
    intro a; rw [div_le_iff₀ hMr]
    have : 2 * ((B.cols a).2.1 : ℝ) ≤ 5 * (B.M : ℝ) := by exact_mod_cast hB.2.2.2.2.2.2.2.2.2.1 a
    linarith
  refine ⟨add_nonneg (mul_nonneg (by linarith) (by positivity)) (mul_nonneg hθ0 (by positivity)), ?_⟩
  have h1 := hbd (gridIdx B hB x).castSucc
  have h2 := hbd (gridIdx B hB x).succ
  nlinarith

lemma interpN_nn {B : BandSpec} (hB : BandWellFormed B) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ interpN B hB x := by
  unfold interpN interpLin; dsimp only
  have hi := gridIdx_mem_Icc hB hx0 hx1
  have hdx : 0 < nodeX B (gridIdx B hB x).succ - nodeX B (gridIdx B hB x).castSucc := by
    linarith [nodeX_lt_succ hB (gridIdx B hB x)]
  have hθ0 : 0 ≤ (x - nodeX B (gridIdx B hB x).castSucc) / (nodeX B (gridIdx B hB x).succ - nodeX B (gridIdx B hB x).castSucc) :=
    div_nonneg (by linarith [hi.1]) hdx.le
  have hθ1 : (x - nodeX B (gridIdx B hB x).castSucc) / (nodeX B (gridIdx B hB x).succ - nodeX B (gridIdx B hB x).castSucc) ≤ 1 :=
    (div_le_one hdx).mpr (by linarith [hi.2])
  have hMr : (0 : ℝ) < B.M := by exact_mod_cast hB.1
  exact add_nonneg (mul_nonneg (by linarith) (by positivity)) (mul_nonneg hθ0 (by positivity))

/-- Continuous interpolated multiplier `I(x, y)` (Yang–Zhang Eq. 5.1). -/
noncomputable def interpI (B : BandSpec) (hB : BandWellFormed B) (x y : ℝ) : ℝ :=
  (x - (B.mNum : ℝ) / (B.mDen : ℝ)) * interpK B hB y +
  (FranklEntropy.binEnt x - (B.loNum : ℝ) / (B.loDen : ℝ)) * interpL B hB y +
  ((B.hiNum : ℝ) / (B.hiDen : ℝ) - FranklEntropy.binEnt x) * interpN B hB y

/-- Continuous residual `D_C(r, t)` on `[0, 1]²` (matches `cornerResidualAtNodes` at grid corners!). -/
noncomputable def rectResidual (B : BandSpec) (hB : BandWellFormed B) (C : BandRecord) (r t : ℝ) : ℝ :=
  let s := (C.s : ℝ) / (B.M : ℝ)
  let ca := (C.a : ℝ) / (B.M : ℝ)
  (5 / 2 : ℝ) * (FranklEntropy.binEnt t + FranklEntropy.binEnt r) +
  (1 - r * t) * ((C.g : ℝ) / (B.M : ℝ)) +
  6 * (r * (1 - t) * Real.log (s * ca) +
       t * (1 - r) * Real.log (s * (1 - ca)) +
       (1 - r) * (1 - t) * Real.log (1 - s)) -
  interpI B hB t r - interpI B hB r t

lemma interpLin_at_node {B : BandSpec} (hB : BandWellFormed B)
    (f : Fin (B.n + 1) → ℝ) (a : Fin (B.n + 1)) :
    interpLin B hB f (nodeX B a) = f a := by
  by_cases ha : a.val < B.n
  · let j : Fin B.n := ⟨a.val, ha⟩
    have hj : j.castSucc = a := Fin.ext rfl
    have h := interpLin_eq_on_interval hB f j (x := nodeX B a) (by rw [hj])
      (by rw [← hj]; exact (nodeX_lt_succ hB j).le)
    rw [hj] at h
    have hθ : (nodeX B a - nodeX B a) / (nodeX B j.succ - nodeX B a) = 0 := by simp
    dsimp only at h; rw [hθ] at h; linarith
  · have ha_last : a = Fin.last B.n := Fin.ext (by simp only [Fin.val_last]; omega)
    let j : Fin B.n := ⟨B.n - 1, by have := hB.2.2.2.2.2.1; omega⟩
    have hj : j.succ = a := by ext; simp [j, ha_last]; have := hB.2.2.2.2.2.1; omega
    have h := interpLin_eq_on_interval hB f j (x := nodeX B a)
      (by rw [← hj]; exact (nodeX_lt_succ hB j).le) (by rw [hj])
    rw [hj] at h
    have hdx : nodeX B a - nodeX B j.castSucc ≠ 0 := by
      have := nodeX_lt_succ hB j; rw [hj] at this; linarith
    have hθ : (nodeX B a - nodeX B j.castSucc) / (nodeX B a - nodeX B j.castSucc) = 1 :=
      div_self hdx
    dsimp only at h; rw [hθ] at h; linarith

lemma rectResidual_at_nodes {B : BandSpec} (hB : BandWellFormed B) (C : BandRecord)
    (a b : Fin (B.n + 1)) :
    rectResidual B hB C (nodeX B b) (nodeX B a) = cornerResidualAtNodes B C a b := by
  unfold rectResidual cornerResidualAtNodes interpI colTerm interpK interpL interpN
  rw [interpLin_at_node hB _ b, interpLin_at_node hB _ b, interpLin_at_node hB _ b,
    interpLin_at_node hB _ a, interpLin_at_node hB _ a, interpLin_at_node hB _ a]
  unfold nodeX
  ring

/-- **Separate-Concavity Chord Lemma**:
If `0 < cornerResidualAtNodes` at all 4 corners of rectangle `(i, j)` (`i ≤ j`), then
`0 < rectResidual B hB C r t` for EVERY `r ∈ [x_j, x_{j+1}]` and EVERY `t ∈ [x_i, x_{i+1}]`! -/
theorem rect_corner_bound {B : BandSpec} (hB : BandWellFormed B) (C : BandRecord)
    (i j : Fin B.n)
    (hc00 : 0 < cornerResidualAtNodes B C i.castSucc j.castSucc)
    (hc01 : 0 < cornerResidualAtNodes B C i.castSucc j.succ)
    (hc10 : 0 < cornerResidualAtNodes B C i.succ j.castSucc)
    (hc11 : 0 < cornerResidualAtNodes B C i.succ j.succ)
    {r t : ℝ}
    (hrL : nodeX B j.castSucc ≤ r) (hrR : r ≤ nodeX B j.succ)
    (htL : nodeX B i.castSucc ≤ t) (htR : t ≤ nodeX B i.succ) :
    0 < rectResidual B hB C r t := by
  have hr_bd : 0 ≤ r ∧ r ≤ 1 :=
    ⟨le_trans (nodeX_mem_Icc hB j.castSucc).1 hrL, le_trans hrR (nodeX_mem_Icc hB j.succ).2⟩
  have ht_bd : 0 ≤ t ∧ t ≤ 1 :=
    ⟨le_trans (nodeX_mem_Icc hB i.castSucc).1 htL, le_trans htR (nodeX_mem_Icc hB i.succ).2⟩
  set r0 := nodeX B j.castSucc
  set r1 := nodeX B j.succ
  set t0 := nodeX B i.castSucc
  set t1 := nodeX B i.succ
  have hdr : 0 < r1 - r0 := by linarith [nodeX_lt_succ hB j]
  have hdt : 0 < t1 - t0 := by linarith [nodeX_lt_succ hB i]
  set θr := (r - r0) / (r1 - r0)
  set θt := (t - t0) / (t1 - t0)
  have hθr0 : 0 ≤ θr := div_nonneg (by linarith) hdr.le
  have hθr1 : θr ≤ 1 := (div_le_one hdr).mpr (by linarith)
  have hθt0 : 0 ≤ θt := div_nonneg (by linarith) hdt.le
  have hθt1 : θt ≤ 1 := (div_le_one hdt).mpr (by linarith)
  have hr_comb : r = (1 - θr) * r0 + θr * r1 := by simp only [θr]; field_simp [hdr.ne']; ring
  have ht_comb : t = (1 - θt) * t0 + θt * t1 := by simp only [θt]; field_simp [hdt.ne']; ring
  -- Chord lemma in `r` (holding ANY `y ∈ [0, 1]` fixed):
  have hchord_r : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      (1 - θr) * rectResidual B hB C r0 y + θr * rectResidual B hB C r1 y ≤
        rectResidual B hB C r y := by
    intro y hy0 hy1
    have hK := interpLin_eq_on_interval hB (fun a => ((B.cols a).1 : ℝ) / (B.M : ℝ)) j hrL hrR
    have hL := interpLin_eq_on_interval hB (fun a => ((B.cols a).2.1 : ℝ) / (B.M : ℝ)) j hrL hrR
    have hN := interpLin_eq_on_interval hB (fun a => ((B.cols a).2.2 : ℝ) / (B.M : ℝ)) j hrL hrR
    have hK0 := interpLin_at_node hB (fun a => ((B.cols a).1 : ℝ) / (B.M : ℝ)) j.castSucc
    have hK1 := interpLin_at_node hB (fun a => ((B.cols a).1 : ℝ) / (B.M : ℝ)) j.succ
    have hL0 := interpLin_at_node hB (fun a => ((B.cols a).2.1 : ℝ) / (B.M : ℝ)) j.castSucc
    have hL1 := interpLin_at_node hB (fun a => ((B.cols a).2.1 : ℝ) / (B.M : ℝ)) j.succ
    have hN0 := interpLin_at_node hB (fun a => ((B.cols a).2.2 : ℝ) / (B.M : ℝ)) j.castSucc
    have hN1 := interpLin_at_node hB (fun a => ((B.cols a).2.2 : ℝ) / (B.M : ℝ)) j.succ
    have hdiff' : rectResidual B hB C r y -
        ((1 - θr) * rectResidual B hB C r0 y + θr * rectResidual B hB C r1 y) =
        ((5 / 2 : ℝ) - interpL B hB y + interpN B hB y) *
          (FranklEntropy.binEnt r - ((1 - θr) * FranklEntropy.binEnt r0 + θr * FranklEntropy.binEnt r1)) := by
      unfold rectResidual interpI interpK interpL interpN
      dsimp only at hK hL hN
      rw [hK, hL, hN, hK0, hK1, hL0, hL1, hN0, hN1]
      set er := FranklEntropy.binEnt r
      set er0 := FranklEntropy.binEnt r0
      set er1 := FranklEntropy.binEnt r1
      have hcomb_eq : r - ((1 - θr) * r0 + θr * r1) = 0 := by linarith [hr_comb]
      linear_combination
        (-y * ((C.g : ℝ) / (B.M : ℝ)) +
         6 * (1 - y) * Real.log ((C.s : ℝ) / (B.M : ℝ) * ((C.a : ℝ) / (B.M : ℝ))) -
         6 * y * Real.log ((C.s : ℝ) / (B.M : ℝ) * (1 - (C.a : ℝ) / (B.M : ℝ))) -
         6 * (1 - y) * Real.log (1 - (C.s : ℝ) / (B.M : ℝ)) -
         interpLin B hB (fun a => ((B.cols a).1 : ℝ) / (B.M : ℝ)) y) * hcomb_eq
    have hcoef_nn : 0 ≤ (5 / 2 : ℝ) - interpL B hB y + interpN B hB y := by
      have hL_bd := interpL_bounds hB hy0 hy1
      have hN_nn := interpN_nn hB hy0 hy1
      linarith
    have hconc := binEnt_concave (nodeX_mem_Icc hB j.castSucc).1 (nodeX_mem_Icc hB j.castSucc).2
      (nodeX_mem_Icc hB j.succ).1 (nodeX_mem_Icc hB j.succ).2 (by linarith : 0 ≤ 1 - θr) (by linarith : 1 - θr ≤ 1)
    have h1m : 1 - (1 - θr) = θr := by ring
    rw [h1m, ← hr_comb] at hconc
    have hmul := mul_nonneg hcoef_nn (show 0 ≤ FranklEntropy.binEnt r - ((1 - θr) * FranklEntropy.binEnt r0 + θr * FranklEntropy.binEnt r1) by linarith)
    linarith [hdiff']
  -- Chord lemma in `t` (holding ANY `x ∈ [0, 1]` fixed):
  have hchord_t : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (1 - θt) * rectResidual B hB C x t0 + θt * rectResidual B hB C x t1 ≤
        rectResidual B hB C x t := by
    intro x hx0 hx1
    have hK := interpLin_eq_on_interval hB (fun a => ((B.cols a).1 : ℝ) / (B.M : ℝ)) i htL htR
    have hL := interpLin_eq_on_interval hB (fun a => ((B.cols a).2.1 : ℝ) / (B.M : ℝ)) i htL htR
    have hN := interpLin_eq_on_interval hB (fun a => ((B.cols a).2.2 : ℝ) / (B.M : ℝ)) i htL htR
    have hK0 := interpLin_at_node hB (fun a => ((B.cols a).1 : ℝ) / (B.M : ℝ)) i.castSucc
    have hK1 := interpLin_at_node hB (fun a => ((B.cols a).1 : ℝ) / (B.M : ℝ)) i.succ
    have hL0 := interpLin_at_node hB (fun a => ((B.cols a).2.1 : ℝ) / (B.M : ℝ)) i.castSucc
    have hL1 := interpLin_at_node hB (fun a => ((B.cols a).2.1 : ℝ) / (B.M : ℝ)) i.succ
    have hN0 := interpLin_at_node hB (fun a => ((B.cols a).2.2 : ℝ) / (B.M : ℝ)) i.castSucc
    have hN1 := interpLin_at_node hB (fun a => ((B.cols a).2.2 : ℝ) / (B.M : ℝ)) i.succ
    have hdiff' : rectResidual B hB C x t -
        ((1 - θt) * rectResidual B hB C x t0 + θt * rectResidual B hB C x t1) =
        ((5 / 2 : ℝ) - interpL B hB x + interpN B hB x) *
          (FranklEntropy.binEnt t - ((1 - θt) * FranklEntropy.binEnt t0 + θt * FranklEntropy.binEnt t1)) := by
      unfold rectResidual interpI interpK interpL interpN
      dsimp only at hK hL hN
      rw [hK, hL, hN, hK0, hK1, hL0, hL1, hN0, hN1]
      set et := FranklEntropy.binEnt t
      set et0 := FranklEntropy.binEnt t0
      set et1 := FranklEntropy.binEnt t1
      have hcomb_eq : t - ((1 - θt) * t0 + θt * t1) = 0 := by linarith [ht_comb]
      linear_combination
        (-x * ((C.g : ℝ) / (B.M : ℝ)) -
         6 * x * Real.log ((C.s : ℝ) / (B.M : ℝ) * ((C.a : ℝ) / (B.M : ℝ))) +
         6 * (1 - x) * Real.log ((C.s : ℝ) / (B.M : ℝ) * (1 - (C.a : ℝ) / (B.M : ℝ))) -
         6 * (1 - x) * Real.log (1 - (C.s : ℝ) / (B.M : ℝ)) -
         interpLin B hB (fun a => ((B.cols a).1 : ℝ) / (B.M : ℝ)) x) * hcomb_eq
    have hcoef_nn : 0 ≤ (5 / 2 : ℝ) - interpL B hB x + interpN B hB x := by
      have hL_bd := interpL_bounds hB hx0 hx1
      have hN_nn := interpN_nn hB hx0 hx1
      linarith
    have hconc := binEnt_concave (nodeX_mem_Icc hB i.castSucc).1 (nodeX_mem_Icc hB i.castSucc).2
      (nodeX_mem_Icc hB i.succ).1 (nodeX_mem_Icc hB i.succ).2 (by linarith : 0 ≤ 1 - θt) (by linarith : 1 - θt ≤ 1)
    have h1m : 1 - (1 - θt) = θt := by ring
    rw [h1m, ← ht_comb] at hconc
    have hmul := mul_nonneg hcoef_nn (show 0 ≤ FranklEntropy.binEnt t - ((1 - θt) * FranklEntropy.binEnt t0 + θt * FranklEntropy.binEnt t1) by linarith)
    linarith [hdiff']
  -- Combine both chords: `rectResidual r t ≥ convex combination of 4 strictly positive corners > 0`!
  have hr_step := hchord_r t ht_bd.1 ht_bd.2
  have ht_step0 := hchord_t r0 (nodeX_mem_Icc hB j.castSucc).1 (nodeX_mem_Icc hB j.castSucc).2
  have ht_step1 := hchord_t r1 (nodeX_mem_Icc hB j.succ).1 (nodeX_mem_Icc hB j.succ).2
  rw [rectResidual_at_nodes hB C i.castSucc j.castSucc] at ht_step0
  rw [rectResidual_at_nodes hB C i.succ j.castSucc] at ht_step0
  rw [rectResidual_at_nodes hB C i.castSucc j.succ] at ht_step1
  rw [rectResidual_at_nodes hB C i.succ j.succ] at ht_step1
  have hpos0 : 0 < (1 - θt) * cornerResidualAtNodes B C i.castSucc j.castSucc +
      θt * cornerResidualAtNodes B C i.succ j.castSucc := by
    by_cases hθt_z : θt = 0
    · rw [hθt_z]; linarith
    · have hθt_p : 0 < θt := lt_of_le_of_ne hθt0 (Ne.symm hθt_z)
      nlinarith
  have hpos1 : 0 < (1 - θt) * cornerResidualAtNodes B C i.castSucc j.succ +
      θt * cornerResidualAtNodes B C i.succ j.succ := by
    by_cases hθt_z : θt = 0
    · rw [hθt_z]; linarith
    · have hθt_p : 0 < θt := lt_of_le_of_ne hθt0 (Ne.symm hθt_z)
      nlinarith
  have hpos_all : 0 < (1 - θr) * rectResidual B hB C r0 t + θr * rectResidual B hB C r1 t := by
    have h0 : 0 < rectResidual B hB C r0 t := lt_of_lt_of_le hpos0 ht_step0
    have h1 : 0 < rectResidual B hB C r1 t := lt_of_lt_of_le hpos1 ht_step1
    by_cases hθr_z : θr = 0
    · rw [hθr_z]; linarith
    · have hθr_p : 0 < θr := lt_of_le_of_ne hθr0 (Ne.symm hθr_z)
      nlinarith
  linarith

/-! ### Section 2: Band Label Rule & Per-Coordinate Positivity (`deltaCoord_band_pos`) -/

/-- Select the record index and swap flag `(recIdx, swapped)` for pair histories `(h₁, h₂)`:
if `gridIdx(y) ≤ gridIdx(x)` then `(rectRec (idx y) (idx x), false)` (later interval first!),
else `(rectRec (idx x) (idx y), true)` (swap `a ↔ 1 - a` in `R_g`, zero set reordering!). -/
noncomputable def selectBandRec {n : ℕ} (B : BandSpec) (hB : BandWellFormed B)
    (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ) (k : Fin n)
    (h₁ h₂ : Finset (Fin n)) : Fin B.recCount × Bool :=
  let ix := gridIdx B hB (condAbsentProb F P k h₁)
  let iy := gridIdx B hB (condAbsentProb F P k h₂)
  if iy ≤ ix then (B.rectRec iy ix, false) else (B.rectRec ix iy, true)

/-- Band label reference distribution `R_g` for `λ = (4/5, 1/5)` (`s₀ = s + u/2, s₁ = s - 2u`),
with `a ↔ 1 - a` swapped when `swapped = true`. -/
noncomputable def recordR (M : ℕ) (C : BandRecord) (swapped : Bool) (g : Bool) (d : Fin 3) : ℝ :=
  let s := (C.s : ℝ) / (M : ℝ)
  let u := (C.u : ℝ) / (M : ℝ)
  let a := if swapped then 1 - (C.a : ℝ) / (M : ℝ) else (C.a : ℝ) / (M : ℝ)
  let sg := if g = false then s + u / 2 else s - 2 * u
  match d with
  | ⟨0, _⟩ => sg * a
  | ⟨1, _⟩ => sg * (1 - a)
  | ⟨2, _⟩ => 1 - sg

lemma recordR_nn {M : ℕ} {C : BandRecord} (hM : 0 < M) (hC : RecordWellFormed M C)
    (swapped g : Bool) (d : Fin 3) :
    0 ≤ recordR M C swapped g d := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hs0 : (0 : ℝ) < (C.s : ℝ) / (M : ℝ) := div_pos (by exact_mod_cast hC.1) hMr
  have hs1 : (C.s : ℝ) / (M : ℝ) < 1 := (div_lt_one hMr).mpr (by exact_mod_cast hC.2.1)
  have ha0 : (0 : ℝ) < (C.a : ℝ) / (M : ℝ) := div_pos (by exact_mod_cast hC.2.2.1) hMr
  have ha1 : (C.a : ℝ) / (M : ℝ) < 1 := (div_lt_one hMr).mpr (by exact_mod_cast hC.2.2.2.1)
  have hu0 : (0 : ℝ) ≤ (C.u : ℝ) / (M : ℝ) := by positivity
  have h2u : 2 * ((C.u : ℝ) / (M : ℝ)) ≤ (C.s : ℝ) / (M : ℝ) := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hMr]; exact_mod_cast hC.2.2.2.2.1
  have hu2 : (C.u : ℝ) / (M : ℝ) ≤ 2 * (1 - (C.s : ℝ) / (M : ℝ)) := by
    have hsub : (C.u : ℝ) ≤ 2 * ((M : ℝ) - (C.s : ℝ)) := by
      have := hC.2.2.2.2.2
      have hcast : (C.u : ℝ) ≤ ((2 * (M - C.s) : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_mul, Nat.cast_sub hC.2.1.le] at hcast
      push_cast at hcast; linarith
    rw [div_le_iff₀ hMr]; field_simp [hMr.ne']; linarith
  have ha_bd : 0 ≤ (if swapped then 1 - (C.a : ℝ) / (M : ℝ) else (C.a : ℝ) / (M : ℝ)) ∧
      (if swapped then 1 - (C.a : ℝ) / (M : ℝ) else (C.a : ℝ) / (M : ℝ)) ≤ 1 := by
    cases swapped <;> simp <;> constructor <;> linarith
  have hsg_bd : 0 ≤ (if g = false then (C.s : ℝ) / (M : ℝ) + (C.u : ℝ) / (M : ℝ) / 2
        else (C.s : ℝ) / (M : ℝ) - 2 * ((C.u : ℝ) / (M : ℝ))) ∧
      (if g = false then (C.s : ℝ) / (M : ℝ) + (C.u : ℝ) / (M : ℝ) / 2
        else (C.s : ℝ) / (M : ℝ) - 2 * ((C.u : ℝ) / (M : ℝ))) ≤ 1 := by
    cases g <;> simp <;> constructor <;> linarith
  unfold recordR; dsimp only
  fin_cases d
  · exact mul_nonneg hsg_bd.1 ha_bd.1
  · exact mul_nonneg hsg_bd.1 (by linarith [ha_bd.2])
  · linarith [hsg_bd.2]

lemma recordR_sum (M : ℕ) (C : BandRecord) (swapped g : Bool) :
    ∑ d : Fin 3, recordR M C swapped g d = 1 := by
  rw [Fin.sum_univ_three]; unfold recordR; dsimp only; ring

lemma recordR_mix_eq (M : ℕ) (C : BandRecord) (swapped : Bool) (d : Fin 3) :
    (4 / 5 : ℝ) * recordR M C swapped false d + (1 / 5 : ℝ) * recordR M C swapped true d =
      let s := (C.s : ℝ) / (M : ℝ)
      let a := if swapped then 1 - (C.a : ℝ) / (M : ℝ) else (C.a : ℝ) / (M : ℝ)
      match d with
      | ⟨0, _⟩ => s * a
      | ⟨1, _⟩ => s * (1 - a)
      | ⟨2, _⟩ => 1 - s := by
  unfold recordR; dsimp only
  fin_cases d <;> simp only [↓reduceIte, Bool.true_eq_false] <;> ring

lemma recordR_mix_pos {M : ℕ} {C : BandRecord} (hM : 0 < M) (hC : RecordWellFormed M C)
    (swapped : Bool) (d : Fin 3) :
    0 < (4 / 5 : ℝ) * recordR M C swapped false d + (1 / 5 : ℝ) * recordR M C swapped true d := by
  rw [recordR_mix_eq]
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hs0 : (0 : ℝ) < (C.s : ℝ) / (M : ℝ) := div_pos (by exact_mod_cast hC.1) hMr
  have hs1 : (C.s : ℝ) / (M : ℝ) < 1 := (div_lt_one hMr).mpr (by exact_mod_cast hC.2.1)
  have ha0 : (0 : ℝ) < (C.a : ℝ) / (M : ℝ) := div_pos (by exact_mod_cast hC.2.2.1) hMr
  have ha1 : (C.a : ℝ) / (M : ℝ) < 1 := (div_lt_one hMr).mpr (by exact_mod_cast hC.2.2.2.1)
  dsimp only
  fin_cases d
  · cases swapped <;> simp <;> nlinarith
  · cases swapped <;> simp <;> nlinarith
  · linarith

/-- Band label rule `bandR` at coordinate `k`. -/
noncomputable def bandR {n : ℕ} (B : BandSpec) (hB : BandWellFormed B)
    (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ) (k : Fin n)
    (g : Bool) (h₁ h₂ : Finset (Fin n)) (d : Fin 3) : ℝ :=
  let sel := selectBandRec B hB F P k h₁ h₂
  recordR B.M (B.recs sel.1) sel.2 g d

/-- Generalized permutation invariance: `PairValid` for `(C_A, C_B)` implies `W(t, q) + 3 D(q ‖ ρ_swapped) ≥ d`
for ANY swap flags `swA, swB : Bool`! -/
lemma pairValid_swapped {M : ℕ} {CA CB : BandRecord} (swA swB : Bool)
    (hAB : PairValid M CA CB) :
    let rhoSw : Fin 5 → ℝ := fun c =>
      match c with
      | ⟨0, _⟩ => (4 / 5 : ℝ) * recordR M CA swA false 0 * recordR M CB swB false 0 +
                  (1 / 5 : ℝ) * recordR M CA swA true  0 * recordR M CB swB true  0
      | ⟨1, _⟩ => (4 / 5 : ℝ) * recordR M CA swA false 0 * recordR M CB swB false 1 +
                  (1 / 5 : ℝ) * recordR M CA swA true  0 * recordR M CB swB true  1
      | ⟨2, _⟩ => (4 / 5 : ℝ) * recordR M CA swA false 1 * recordR M CB swB false 0 +
                  (1 / 5 : ℝ) * recordR M CA swA true  1 * recordR M CB swB true  0
      | ⟨3, _⟩ => (4 / 5 : ℝ) * recordR M CA swA false 1 * recordR M CB swB false 1 +
                  (1 / 5 : ℝ) * recordR M CA swA true  1 * recordR M CB swB true  1
      | ⟨4, _⟩ => 1 - (
                  ((4 / 5 : ℝ) * recordR M CA swA false 0 * recordR M CB swB false 0 +
                   (1 / 5 : ℝ) * recordR M CA swA true  0 * recordR M CB swB true  0) +
                  ((4 / 5 : ℝ) * recordR M CA swA false 0 * recordR M CB swB false 1 +
                   (1 / 5 : ℝ) * recordR M CA swA true  0 * recordR M CB swB true  1) +
                  ((4 / 5 : ℝ) * recordR M CA swA false 1 * recordR M CB swB false 0 +
                   (1 / 5 : ℝ) * recordR M CA swA true  1 * recordR M CB swB true  0) +
                  ((4 / 5 : ℝ) * recordR M CA swA false 1 * recordR M CB swB false 1 +
                   (1 / 5 : ℝ) * recordR M CA swA true  1 * recordR M CB swB true  1))
    ∀ (t : ℝ), 0 ≤ t → ∀ (q : Fin 5 → ℝ), (∀ c, 0 ≤ q c) → (∑ c : Fin 5, q c = 1) →
      ((CA.g : ℝ) + (CB.g : ℝ)) / (2 * (M : ℝ)) +
        ((CA.v0 : ℝ) * (CB.v0 : ℝ) + (CA.v1 : ℝ) * (CB.v1 : ℝ) + (CA.v2 : ℝ) * (CB.v2 : ℝ)) / (M : ℝ) ^ 2 ≤
      yzW t q + 3 * yzKL5 q rhoSw := by
  intro rhoSw t ht q hq0 hq_sum
  -- Explicit permutation `σ : Equiv.Perm (Fin 4)` undoing `swA` (swaps 0↔2, 1↔3) and `swB` (swaps 0↔1, 2↔3)!
  let σA : Equiv.Perm (Fin 4) := if swA then Equiv.swap 0 2 * Equiv.swap 1 3 else 1
  let σB : Equiv.Perm (Fin 4) := if swB then Equiv.swap 0 1 * Equiv.swap 2 3 else 1
  let σ : Equiv.Perm (Fin 4) := σA * σB
  have hq'_nn : ∀ c : Fin 5, 0 ≤ (q ∘ perm4To5 σ) c := fun c => hq0 _
  have hq'_sum : ∑ c : Fin 5, (q ∘ perm4To5 σ) c = 1 := by
    simpa only [Function.comp_apply] using (Equiv.sum_comp (perm4To5 σ) q).trans hq_sum
  have hbase := hAB t ht (q ∘ perm4To5 σ) hq'_nn hq'_sum
  have hρ_eq : recordRho M CA CB = rhoSw ∘ perm4To5 σ := by
    cases swA <;> cases swB
    · have h0 : perm4To5 σ 0 = 0 := by decide
      have h1 : perm4To5 σ 1 = 1 := by decide
      have h2 : perm4To5 σ 2 = 2 := by decide
      have h3 : perm4To5 σ 3 = 3 := by decide
      have h4 : perm4To5 σ 4 = 4 := by decide
      funext c; fin_cases c
      · change recordRho M CA CB 0 = rhoSw (perm4To5 σ 0); rw [h0]; simp [recordRho, rhoSw, recordR]; ring
      · change recordRho M CA CB 1 = rhoSw (perm4To5 σ 1); rw [h1]; simp [recordRho, rhoSw, recordR]; ring
      · change recordRho M CA CB 2 = rhoSw (perm4To5 σ 2); rw [h2]; simp [recordRho, rhoSw, recordR]; ring
      · change recordRho M CA CB 3 = rhoSw (perm4To5 σ 3); rw [h3]; simp [recordRho, rhoSw, recordR]; ring
      · change recordRho M CA CB 4 = rhoSw (perm4To5 σ 4); rw [h4]; simp [recordRho, rhoSw, recordR]; ring
    · have h0 : perm4To5 σ 0 = 1 := by decide
      have h1 : perm4To5 σ 1 = 0 := by decide
      have h2 : perm4To5 σ 2 = 3 := by decide
      have h3 : perm4To5 σ 3 = 2 := by decide
      have h4 : perm4To5 σ 4 = 4 := by decide
      funext c; fin_cases c
      · change recordRho M CA CB 0 = rhoSw (perm4To5 σ 0); rw [h0]; simp [recordRho, rhoSw, recordR]; ring
      · change recordRho M CA CB 1 = rhoSw (perm4To5 σ 1); rw [h1]; simp [recordRho, rhoSw, recordR]; ring
      · change recordRho M CA CB 2 = rhoSw (perm4To5 σ 2); rw [h2]; simp [recordRho, rhoSw, recordR]; ring
      · change recordRho M CA CB 3 = rhoSw (perm4To5 σ 3); rw [h3]; simp [recordRho, rhoSw, recordR]; ring
      · change recordRho M CA CB 4 = rhoSw (perm4To5 σ 4); rw [h4]; simp [recordRho, rhoSw, recordR]; ring
    · have h0 : perm4To5 σ 0 = 2 := by decide
      have h1 : perm4To5 σ 1 = 3 := by decide
      have h2 : perm4To5 σ 2 = 0 := by decide
      have h3 : perm4To5 σ 3 = 1 := by decide
      have h4 : perm4To5 σ 4 = 4 := by decide
      funext c; fin_cases c
      · change recordRho M CA CB 0 = rhoSw (perm4To5 σ 0); rw [h0]; simp [recordRho, rhoSw, recordR]; ring
      · change recordRho M CA CB 1 = rhoSw (perm4To5 σ 1); rw [h1]; simp [recordRho, rhoSw, recordR]; ring
      · change recordRho M CA CB 2 = rhoSw (perm4To5 σ 2); rw [h2]; simp [recordRho, rhoSw, recordR]; ring
      · change recordRho M CA CB 3 = rhoSw (perm4To5 σ 3); rw [h3]; simp [recordRho, rhoSw, recordR]; ring
      · change recordRho M CA CB 4 = rhoSw (perm4To5 σ 4); rw [h4]; simp [recordRho, rhoSw, recordR]; ring
    · have h0 : perm4To5 σ 0 = 3 := by decide
      have h1 : perm4To5 σ 1 = 2 := by decide
      have h2 : perm4To5 σ 2 = 1 := by decide
      have h3 : perm4To5 σ 3 = 0 := by decide
      have h4 : perm4To5 σ 4 = 4 := by decide
      funext c; fin_cases c
      · change recordRho M CA CB 0 = rhoSw (perm4To5 σ 0); rw [h0]; simp [recordRho, rhoSw, recordR]; ring
      · change recordRho M CA CB 1 = rhoSw (perm4To5 σ 1); rw [h1]; simp [recordRho, rhoSw, recordR]; ring
      · change recordRho M CA CB 2 = rhoSw (perm4To5 σ 2); rw [h2]; simp [recordRho, rhoSw, recordR]; ring
      · change recordRho M CA CB 3 = rhoSw (perm4To5 σ 3); rw [h3]; simp [recordRho, rhoSw, recordR]; ring
      · change recordRho M CA CB 4 = rhoSw (perm4To5 σ 4); rw [h4]; simp [recordRho, rhoSw, recordR]; ring
  rw [hρ_eq, yzW_add_kl_perm4 σ t q rhoSw] at hbase
  exact hbase

/-- **Band Coordinate Positivity (`deltaCoord_band_pos`)**:
If band `B` is well-formed (`BandWellFormed B`), has verified pairs (`BandPairsValid B`) and
verified corners (`BandCornersValid B`), and coordinate `k` has `m_k ≥ B.mNum / B.mDen` and
`B.loNum / B.loDen ≤ e_k ≤ B.hiNum / B.hiDen`, then using `λ = (4/5, 1/5)` and `bandR B hB F P k`
at coordinate `k` yields **`0 < deltaCoord F P L k`**! -/
theorem deltaCoord_band_pos {n : ℕ} (B : BandSpec) (hB : BandWellFormed B)
    (hPairs : BandPairsValid B) (hCorners : BandCornersValid B)
    (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ) (hP : IsProbDist F P)
    (L : LabelRule n) (k : Fin n)
    (hlam0 : L.lam k false = 4 / 5) (hlam1 : L.lam k true = 1 / 5)
    (hRk : ∀ g h₁ h₂ d, L.R k g h₁ h₂ d = bandR B hB F P k g h₁ h₂ d)
    (hm_ge : (B.mNum : ℝ) / (B.mDen : ℝ) ≤ pushforward F P (fun A => decide (k ∈ A)) false)
    (he_lo : (B.loNum : ℝ) / (B.loDen : ℝ) ≤ condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val))
    (he_hi : condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) ≤ (B.hiNum : ℝ) / (B.hiDen : ℝ)) :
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
  -- Step 1: Apply `pairValid_swapped` fiber-by-fiber + `condIID2_inner_nonneg` (Eq. 2.2) to bound the `W + 3 D` sum below by `E[(1 - xy) * g / M]`!
  let selOf : SpaceXYG n → Fin B.recCount × Bool := fun ω => selectBandRec B hB F P k (pref ω.1) (pref ω.2.1)
  let recOf : SpaceXYG n → BandRecord := fun ω => B.recs (selOf ω).1
  let gOf : SpaceXYG n → ℝ := fun ω => ((recOf ω).g : ℝ) / (B.M : ℝ)
  let vOf : SpaceXYG n → Fin 3 → ℝ := fun ω r =>
    match r with
    | ⟨0, _⟩ => ((recOf ω).v0 : ℝ) / (B.M : ℝ)
    | ⟨1, _⟩ => ((recOf ω).v1 : ℝ) / (B.M : ℝ)
    | ⟨2, _⟩ => ((recOf ω).v2 : ℝ) / (B.M : ℝ)
  set S := suppXYG F ×ˢ suppXYG F
  set μ := resampledDist F P L
  let fullPast : SpaceXYG n × SpaceXYG n → Tuple5 n := fun p => tuple5Prefix k.val (toTuple5 p)
  have hfib_ge :
      (∑ p ∈ S, μ p * (if k ∈ p.1.1 ∪ p.1.2.1 then (gOf p.1 + gOf p.2) / 2 + ∑ r : Fin 3, vOf p.1 r * vOf p.2 r else 0)) ≤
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
    -- Partition LHS fiberwise over `h ∈ S.image fullPast`!
    have hLHS_part :
        (∑ p ∈ S, μ p * (if k ∈ p.1.1 ∪ p.1.2.1 then (gOf p.1 + gOf p.2) / 2 + ∑ r : Fin 3, vOf p.1 r * vOf p.2 r else 0)) =
        ∑ h ∈ S.image fullPast,
          let sA := selectBandRec B hB F P k h.1 h.2.1
          let sB := selectBandRec B hB F P k h.2.2.1 h.2.2.2.1
          let CA := B.recs sA.1
          let CB := B.recs sB.1
          pushforward S μ (fun p => (decide (k ∈ p.1.1 ∪ p.1.2.1), fullPast p)) (true, h) *
            (((CA.g : ℝ) + (CB.g : ℝ)) / (2 * (B.M : ℝ)) +
             ((CA.v0 : ℝ) * (CB.v0 : ℝ) + (CA.v1 : ℝ) * (CB.v1 : ℝ) + (CA.v2 : ℝ) * (CB.v2 : ℝ)) / (B.M : ℝ) ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fullPast) (t := S.image fullPast)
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
      · simp only [hk, ↓reduceIte, gOf, vOf, recOf, selOf, h1, h2, h3, h4, Fin.sum_univ_three]
        ring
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
      set sA := selectBandRec B hB F P k h.1 h.2.1
      set sB := selectBandRec B hB F P k h.2.2.1 h.2.2.2.1
      have hAB_valid : PairValid B.M (B.recs sA.1) (B.recs sB.1) := by
        rcases le_total sA.1 sB.1 with hle | hge
        · exact hPairs sA.1 sB.1 hle
        · exact pairValid_symm (hPairs sB.1 sA.1 hge)
      have hsw := pairValid_swapped sA.2 sB.2 hAB_valid (pJ0 / pJ1) ht_nn _ hq_pd.1 hq_pd.2
      have hrho_eq : L.rho5 k h.1 h.2.1 h.2.2.1 h.2.2.2.1 =
          fun c =>
            match c with
            | ⟨0, _⟩ => (4 / 5 : ℝ) * recordR B.M (B.recs sA.1) sA.2 false 0 * recordR B.M (B.recs sB.1) sB.2 false 0 +
                        (1 / 5 : ℝ) * recordR B.M (B.recs sA.1) sA.2 true  0 * recordR B.M (B.recs sB.1) sB.2 true  0
            | ⟨1, _⟩ => (4 / 5 : ℝ) * recordR B.M (B.recs sA.1) sA.2 false 0 * recordR B.M (B.recs sB.1) sB.2 false 1 +
                        (1 / 5 : ℝ) * recordR B.M (B.recs sA.1) sA.2 true  0 * recordR B.M (B.recs sB.1) sB.2 true  1
            | ⟨2, _⟩ => (4 / 5 : ℝ) * recordR B.M (B.recs sA.1) sA.2 false 1 * recordR B.M (B.recs sB.1) sB.2 false 0 +
                        (1 / 5 : ℝ) * recordR B.M (B.recs sA.1) sA.2 true  1 * recordR B.M (B.recs sB.1) sB.2 true  0
            | ⟨3, _⟩ => (4 / 5 : ℝ) * recordR B.M (B.recs sA.1) sA.2 false 1 * recordR B.M (B.recs sB.1) sB.2 false 1 +
                        (1 / 5 : ℝ) * recordR B.M (B.recs sA.1) sA.2 true  1 * recordR B.M (B.recs sB.1) sB.2 true  1
            | ⟨4, _⟩ => 1 - (
                        ((4 / 5 : ℝ) * recordR B.M (B.recs sA.1) sA.2 false 0 * recordR B.M (B.recs sB.1) sB.2 false 0 +
                         (1 / 5 : ℝ) * recordR B.M (B.recs sA.1) sA.2 true  0 * recordR B.M (B.recs sB.1) sB.2 true  0) +
                        ((4 / 5 : ℝ) * recordR B.M (B.recs sA.1) sA.2 false 0 * recordR B.M (B.recs sB.1) sB.2 false 1 +
                         (1 / 5 : ℝ) * recordR B.M (B.recs sA.1) sA.2 true  0 * recordR B.M (B.recs sB.1) sB.2 true  1) +
                        ((4 / 5 : ℝ) * recordR B.M (B.recs sA.1) sA.2 false 1 * recordR B.M (B.recs sB.1) sB.2 false 0 +
                         (1 / 5 : ℝ) * recordR B.M (B.recs sA.1) sA.2 true  1 * recordR B.M (B.recs sB.1) sB.2 true  0) +
                        ((4 / 5 : ℝ) * recordR B.M (B.recs sA.1) sA.2 false 1 * recordR B.M (B.recs sB.1) sB.2 false 1 +
                         (1 / 5 : ℝ) * recordR B.M (B.recs sA.1) sA.2 true  1 * recordR B.M (B.recs sB.1) sB.2 true  1)) := by
        funext c
        fin_cases c <;>
          simp [LabelRule.rho5, hlam0, hlam1, hRk, bandR, sA, sB]
      rw [hrho_eq]
      exact hsw
  -- Drop `∑ r, vOf p.1 r * vOf p.2 r ≥ 0` via `condIID2_inner_nonneg` (Eq. 2.2)!
  have hv_nn : 0 ≤ ∑ p ∈ S, μ p * (if k ∈ p.1.1 ∪ p.1.2.1 then ∑ r : Fin 3, vOf p.1 r * vOf p.2 r else 0) := by
    have hnn := condIID2_inner_nonneg (d := 3) (suppXYG F) (jointXYG P L) mapZG hμ_XYG.1
      (fun z => if k ∈ z.1 then (1 : ℝ) else 0) (fun z => by split_ifs <;> norm_num) vOf
    convert hnn using 1
    apply Finset.sum_congr rfl; intro p _
    simp only [mapZG, μ, resampledDist]
    by_cases hk : k ∈ p.1.1 ∪ p.1.2.1 <;> simp [hk]
  -- Marginal transport: `E[J * (g^A + g^B) / 2] = E[(1 - xy) * g / M]`!
  have hg_marg :
      ∑ p ∈ S, μ p * (if k ∈ p.1.1 ∪ p.1.2.1 then (gOf p.1 + gOf p.2) / 2 else 0) =
      ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * (1 - Q a * Q b) *
        (((B.recs (selectBandRec B hB F P k a b).1).g : ℝ) / (B.M : ℝ)) := by
    have hsplit : ∑ p ∈ S, μ p * (if k ∈ p.1.1 ∪ p.1.2.1 then (gOf p.1 + gOf p.2) / 2 else 0) =
        (1 / 2 : ℝ) * (∑ p ∈ S, μ p * (if k ∈ p.1.1 ∪ p.1.2.1 then gOf p.1 else 0)) +
        (1 / 2 : ℝ) * (∑ p ∈ S, μ p * (if k ∈ p.1.1 ∪ p.1.2.1 then gOf p.2 else 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p _
      by_cases hk : k ∈ p.1.1 ∪ p.1.2.1
      · simp [hk]; ring
      · simp [hk]
    have h1 : ∑ p ∈ S, μ p * (if k ∈ p.1.1 ∪ p.1.2.1 then gOf p.1 else 0) =
        ∑ ω ∈ suppXYG F, jointXYG P L ω * (if k ∈ ω.1 ∪ ω.2.1 then gOf ω else 0) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro ω hω
      dsimp only
      by_cases hk : k ∈ ω.1 ∪ ω.2.1
      · simp only [hk, ↓reduceIte]
        rw [← Finset.sum_mul]
        change (∑ b ∈ suppXYG F, condIID2 (suppXYG F) (jointXYG P L) mapZG (ω, b)) * gOf ω = _
        rw [condIID2_sum_snd (suppXYG F) (jointXYG P L) mapZG hμ_XYG.1 ω hω]
      · simp [hk]
    have h2 : ∑ p ∈ S, μ p * (if k ∈ p.1.1 ∪ p.1.2.1 then gOf p.2 else 0) =
        ∑ ω ∈ suppXYG F, jointXYG P L ω * (if k ∈ ω.1 ∪ ω.2.1 then gOf ω else 0) := by
      rw [Finset.sum_product_right]
      apply Finset.sum_congr rfl; intro ω hω
      dsimp only
      have hswap : ∀ a ∈ suppXYG F,
          μ (a, ω) * (if k ∈ a.1 ∪ a.2.1 then gOf ω else 0) =
          μ (a, ω) * (if k ∈ ω.1 ∪ ω.2.1 then gOf ω else 0) := by
        intro a _
        by_cases hc : μ (a, ω) = 0
        · simp [hc]
        · have hZG := (Prod.mk.inj (condIID2_Z_eq_of_ne_zero (Z := mapZG) hc)).1
          rw [hZG]
      rw [Finset.sum_congr rfl hswap]
      by_cases hk : k ∈ ω.1 ∪ ω.2.1
      · simp only [hk, ↓reduceIte]
        rw [← Finset.sum_mul]
        change (∑ a ∈ suppXYG F, condIID2 (suppXYG F) (jointXYG P L) mapZG (a, ω)) * gOf ω = _
        rw [condIID2_sum_fst (suppXYG F) (jointXYG P L) mapZG hμ_XYG.1 ω hω]
      · simp [hk]
    have h3 : ∑ ω ∈ suppXYG F, jointXYG P L ω * (if k ∈ ω.1 ∪ ω.2.1 then gOf ω else 0) =
        ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * (1 - Q a * Q b) *
          (((B.recs (selectBandRec B hB F P k a b).1).g : ℝ) / (B.M : ℝ)) := by
      have hxy : ∑ ω ∈ suppXYG F, jointXYG P L ω * (if k ∈ ω.1 ∪ ω.2.1 then gOf ω else 0) =
          ∑ X ∈ F, ∑ Y ∈ F, P X * P Y * (if k ∈ X ∪ Y then (((B.recs (selectBandRec B hB F P k (pref X) (pref Y)).1).g : ℝ) / (B.M : ℝ)) else 0) := by
        unfold suppXYG; rw [Finset.sum_product]
        apply Finset.sum_congr rfl; intro X _
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl; intro Y _
        by_cases hk : k ∈ X ∪ Y
        · simp only [hk, ↓reduceIte, jointXYG, gOf, recOf, selOf]
          rw [← Finset.sum_mul, ← Finset.mul_sum, L.wordProb_sum, mul_one]
        · simp [hk]
      rw [hxy]
      rw [← Finset.sum_fiberwise_of_maps_to (g := pref) (t := s) (fun A hA => Finset.mem_image_of_mem pref hA)]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      rw [← Finset.sum_fiberwise_of_maps_to (g := pref) (t := s) (fun A hA => Finset.mem_image_of_mem pref hA)]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_comm]
      set F1 := F.filter (fun A => pref A = a)
      set F2 := F.filter (fun A => pref A = b)
      have hfib : ∑ X ∈ F1, ∑ Y ∈ F2, P X * P Y *
          (if k ∈ X ∪ Y then (((B.recs (selectBandRec B hB F P k (pref X) (pref Y)).1).g : ℝ) / (B.M : ℝ)) else 0) =
          (∑ X ∈ F1, ∑ Y ∈ F2, if k ∈ X ∪ Y then P X * P Y else 0) *
          (((B.recs (selectBandRec B hB F P k a b).1).g : ℝ) / (B.M : ℝ)) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro X hX
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro Y hY
        rw [(Finset.mem_filter.mp hX).2, (Finset.mem_filter.mp hY).2]
        by_cases hk : k ∈ X ∪ Y <;> simp [hk]
      rw [hfib]; congr 1
      -- Identical `1 - Q a * Q b` fiber mass identity as in `YZSmall`:
      have hcomp : (∑ X ∈ F1, ∑ Y ∈ F2, if k ∈ X ∪ Y then P X * P Y else 0) +
          (∑ X ∈ F1, ∑ Y ∈ F2, if k ∉ X ∧ k ∉ Y then P X * P Y else 0) = pA a * pA b := by
        rw [← Finset.sum_add_distrib]
        have hf1 : ∀ X ∈ F1, (∑ Y ∈ F2, if k ∈ X ∪ Y then P X * P Y else 0) +
            (∑ Y ∈ F2, if k ∉ X ∧ k ∉ Y then P X * P Y else 0) = P X * pA b := by
          intro X _
          rw [← Finset.sum_add_distrib]
          have hf2 : ∀ Y ∈ F2, (if k ∈ X ∪ Y then P X * P Y else 0) +
              (if k ∉ X ∧ k ∉ Y then P X * P Y else 0) = P X * P Y := by
            intro Y _; by_cases hX : k ∈ X <;> by_cases hY : k ∈ Y <;> simp [Finset.mem_union, hX, hY]
          rw [Finset.sum_congr rfl hf2, ← Finset.mul_sum]; rfl
        rw [Finset.sum_congr rfl hf1, ← Finset.sum_mul]; rfl
      have hnot : (∑ X ∈ F1, ∑ Y ∈ F2, if k ∉ X ∧ k ∉ Y then P X * P Y else 0) = pA a * pA b * (Q a * Q b) := by
        have hp_f : ∀ c : Finset (Fin n), ∑ X ∈ F.filter (fun A => pref A = c), (if k ∉ X then P X else 0) = pA c * Q c := by
          intro c
          have hpf : ∑ X ∈ F.filter (fun A => pref A = c), (if k ∉ X then P X else 0) =
              pushforward F P (fun A => (decide (k ∈ A), pref A)) (false, c) := by
            rw [← Finset.sum_filter]; unfold pushforward; congr 1; ext A
            simp only [Finset.mem_filter, Prod.mk.injEq, decide_eq_false_iff_not]; tauto
          rw [hpf]
          by_cases hpc : pA c = 0
          · simp only [hpc, zero_mul]
            have hle : pushforward F P (fun A => (decide (k ∈ A), pref A)) (false, c) ≤ pA c := by
              unfold pA pushforward; apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro A hA; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, (Prod.mk.inj (Finset.mem_filter.mp hA).2).2⟩
              · intro A hA _; exact hP.1 A (Finset.mem_filter.mp hA).1
            linarith [pushforward_nonneg hP.1 (fun A => (decide (k ∈ A), pref A)) (false, c)]
          · exact (mul_div_cancel₀ _ hpc).symm
        have hfac : ∑ X ∈ F1, ∑ Y ∈ F2, (if k ∉ X ∧ k ∉ Y then P X * P Y else 0) =
            (∑ X ∈ F1, if k ∉ X then P X else 0) * (∑ Y ∈ F2, if k ∉ Y then P Y else 0) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro X _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro Y _
          by_cases hX : k ∈ X <;> by_cases hY : k ∈ Y <;> simp [hX, hY]
        rw [hfac, hp_f a, hp_f b]; ring
      linarith
    rw [hsplit, h1, h2, h3]; ring
  -- Step 2: Combine `5 e_k + 6 expectedLogR + E[(1 - xy) * g / M]` as `∑_{a,b} pA a * pA b * (rectResidual + I(x,y) + I(y,x))`!
  have hcomb_eq :
      5 * condEntropy F P (fun A => decide (k ∈ A)) pref +
      6 * expectedLogR F P L k +
      ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * (1 - Q a * Q b) *
        (((B.recs (selectBandRec B hB F P k a b).1).g : ℝ) / (B.M : ℝ)) =
      ∑ a ∈ s, ∑ b ∈ s, pA a * pA b *
        (let sel := selectBandRec B hB F P k a b
         let C := B.recs sel.1
         let r := if sel.2 then Q b else Q a
         let t := if sel.2 then Q a else Q b
         rectResidual B hB C r t + interpI B hB (Q a) (Q b) + interpI B hB (Q b) (Q a)) := by
    rw [he_eq, expectedLogR_eq_prefix_sum F P hP L k]
    have h5e : 5 * (∑ a ∈ s, pA a * FranklEntropy.binEnt (Q a)) =
        ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * ((5 / 2 : ℝ) * (FranklEntropy.binEnt (Q a) + FranklEntropy.binEnt (Q b))) := by
      have hA : ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * ((5 / 2 : ℝ) * FranklEntropy.binEnt (Q a)) =
          (5 / 2 : ℝ) * ∑ a ∈ s, pA a * FranklEntropy.binEnt (Q a) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
        have : ∑ b ∈ s, pA a * pA b * ((5 / 2 : ℝ) * FranklEntropy.binEnt (Q a)) =
            (∑ b ∈ s, pA b) * ((5 / 2 : ℝ) * (pA a * FranklEntropy.binEnt (Q a))) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _; ring
        rw [this, hpA_pd.2, one_mul]
      have hB' : ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * ((5 / 2 : ℝ) * FranklEntropy.binEnt (Q b)) =
          (5 / 2 : ℝ) * ∑ b ∈ s, pA b * FranklEntropy.binEnt (Q b) := by
        rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
        have : ∑ a ∈ s, pA a * pA b * ((5 / 2 : ℝ) * FranklEntropy.binEnt (Q b)) =
            (∑ a ∈ s, pA a) * ((5 / 2 : ℝ) * (pA b * FranklEntropy.binEnt (Q b))) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
        rw [this, hpA_pd.2, one_mul]
      have hsum : ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * ((5 / 2 : ℝ) * (FranklEntropy.binEnt (Q a) + FranklEntropy.binEnt (Q b))) =
          (∑ a ∈ s, ∑ b ∈ s, pA a * pA b * ((5 / 2 : ℝ) * FranklEntropy.binEnt (Q a))) +
          (∑ a ∈ s, ∑ b ∈ s, pA a * pA b * ((5 / 2 : ℝ) * FranklEntropy.binEnt (Q b))) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro b _; ring
      rw [hsum, hA, hB']; ring
    rw [h5e, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    -- Match `L.Rmix k a b` to `recordR_mix_eq`!
    have hR0 : L.Rmix k a b 0 =
        let sel := selectBandRec B hB F P k a b
        let s' := ((B.recs sel.1).s : ℝ) / (B.M : ℝ)
        let a' := if sel.2 then 1 - ((B.recs sel.1).a : ℝ) / (B.M : ℝ) else ((B.recs sel.1).a : ℝ) / (B.M : ℝ)
        s' * a' := by
      unfold LabelRule.Rmix; rw [hlam0, hlam1, hRk false, hRk true]; unfold bandR
      exact recordR_mix_eq B.M _ _ 0
    have hR1 : L.Rmix k a b 1 =
        let sel := selectBandRec B hB F P k a b
        let s' := ((B.recs sel.1).s : ℝ) / (B.M : ℝ)
        let a' := if sel.2 then 1 - ((B.recs sel.1).a : ℝ) / (B.M : ℝ) else ((B.recs sel.1).a : ℝ) / (B.M : ℝ)
        s' * (1 - a') := by
      unfold LabelRule.Rmix; rw [hlam0, hlam1, hRk false, hRk true]; unfold bandR
      exact recordR_mix_eq B.M _ _ 1
    have hR2 : L.Rmix k a b 2 =
        let sel := selectBandRec B hB F P k a b
        1 - ((B.recs sel.1).s : ℝ) / (B.M : ℝ) := by
      unfold LabelRule.Rmix; rw [hlam0, hlam1, hRk false, hRk true]; unfold bandR
      exact recordR_mix_eq B.M _ _ 2
    rw [hR0, hR1, hR2]
    unfold rectResidual
    cases hsw : (selectBandRec B hB F P k a b).2 <;> simp only [hsw, Bool.false_eq_true, ↓reduceIte, sub_sub_cancel] <;> ring
  -- Step 3: `0 < E[rectResidual]` (every `(a, b) ∈ s ×ˢ s` has `0 < rectResidual` by `rect_corner_bound`, and `∑ pA a * pA b = 1`!)
  have hrect_pos : 0 < ∑ a ∈ s, ∑ b ∈ s, pA a * pA b *
      (let sel := selectBandRec B hB F P k a b
       let C := B.recs sel.1
       let r := if sel.2 then Q b else Q a
       let t := if sel.2 then Q a else Q b
       rectResidual B hB C r t) := by
    have hpt_pos : ∀ a ∈ s, ∀ b ∈ s,
        0 < (let sel := selectBandRec B hB F P k a b
             let C := B.recs sel.1
             let r := if sel.2 then Q b else Q a
             let t := if sel.2 then Q a else Q b
             rectResidual B hB C r t) := by
      intro a ha b hb
      have hQa := hQ_bd a ha
      have hQb := hQ_bd b hb
      have hga := gridIdx_mem_Icc hB hQa.1 hQa.2
      have hgb := gridIdx_mem_Icc hB hQb.1 hQb.2
      by_cases hle : gridIdx B hB (Q b) ≤ gridIdx B hB (Q a)
      · have hsel : selectBandRec B hB F P k a b =
            (B.rectRec (gridIdx B hB (Q b)) (gridIdx B hB (Q a)), false) := by
          unfold selectBandRec; change (if gridIdx B hB (Q b) ≤ gridIdx B hB (Q a) then _ else _) = _
          simp only [hle, ↓reduceIte]; rfl
        simp only [hsel, Bool.false_eq_true, ↓reduceIte]
        have hc := hCorners (gridIdx B hB (Q b)) (gridIdx B hB (Q a)) hle
        exact rect_corner_bound hB (B.recs (B.rectRec (gridIdx B hB (Q b)) (gridIdx B hB (Q a))))
          (gridIdx B hB (Q b)) (gridIdx B hB (Q a))
          hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hga.1 hga.2 hgb.1 hgb.2
      · have hsel : selectBandRec B hB F P k a b =
            (B.rectRec (gridIdx B hB (Q a)) (gridIdx B hB (Q b)), true) := by
          unfold selectBandRec; change (if gridIdx B hB (Q b) ≤ gridIdx B hB (Q a) then _ else _) = _
          simp only [hle, ↓reduceIte]; rfl
        simp only [hsel, ↓reduceIte]
        have hle' : gridIdx B hB (Q a) ≤ gridIdx B hB (Q b) := le_of_not_ge hle
        have hc := hCorners (gridIdx B hB (Q a)) (gridIdx B hB (Q b)) hle'
        exact rect_corner_bound hB (B.recs (B.rectRec (gridIdx B hB (Q a)) (gridIdx B hB (Q b))))
          (gridIdx B hB (Q a)) (gridIdx B hB (Q b))
          hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hgb.1 hgb.2 hga.1 hga.2
    -- Since `∑ a ∈ s, pA a = 1`, some `a₀ ∈ s` has `pA a₀ > 0`, so `(a₀, a₀)` contributes `> 0`!
    have hex : ∃ a₀ ∈ s, 0 < pA a₀ := by
      by_contra hno
      have hz : ∑ a ∈ s, pA a = 0 := Finset.sum_eq_zero (fun a ha =>
        le_antisymm (not_lt.mp (fun hp => hno ⟨a, ha, hp⟩)) (hpA_pd.1 a ha))
      linarith [hpA_pd.2]
    obtain ⟨a₀, ha₀, hpa₀⟩ := hex
    have hnn : ∀ a ∈ s, ∀ b ∈ s, 0 ≤ pA a * pA b *
        (let sel := selectBandRec B hB F P k a b
         let C := B.recs sel.1
         let r := if sel.2 then Q b else Q a
         let t := if sel.2 then Q a else Q b
         rectResidual B hB C r t) := fun a ha b hb =>
      mul_nonneg (mul_nonneg (hpA_pd.1 a ha) (hpA_pd.1 b hb)) (hpt_pos a ha b hb).le
    have hterm_pos : 0 < pA a₀ * pA a₀ *
        (let sel := selectBandRec B hB F P k a₀ a₀
         let C := B.recs sel.1
         let r := if sel.2 then Q a₀ else Q a₀
         let t := if sel.2 then Q a₀ else Q a₀
         rectResidual B hB C r t) := mul_pos (mul_pos hpa₀ hpa₀) (hpt_pos a₀ ha₀ a₀ ha₀)
    have hle_b : pA a₀ * pA a₀ * _ ≤ ∑ b ∈ s, pA a₀ * pA b * _ :=
      Finset.single_le_sum (fun b hb => hnn a₀ ha₀ b hb) ha₀
    have hle_a : (∑ b ∈ s, pA a₀ * pA b * _) ≤ ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * _ :=
      Finset.single_le_sum (fun a ha => Finset.sum_nonneg (fun b hb => hnn a ha b hb)) ha₀
    linarith
  -- Step 4: `0 ≤ E[interpI (Q a) (Q b)]` (by independence of `a, b` and `m ≥ m_target`, `lo ≤ e ≤ hi`, `K, L, N ≥ 0`!)
  have hI_nn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * interpI B hB (Q a) (Q b) := by
    have hfact : ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * interpI B hB (Q a) (Q b) =
        ((∑ a ∈ s, pA a * Q a) - (B.mNum : ℝ) / (B.mDen : ℝ)) * (∑ b ∈ s, pA b * interpK B hB (Q b)) +
        ((∑ a ∈ s, pA a * FranklEntropy.binEnt (Q a)) - (B.loNum : ℝ) / (B.loDen : ℝ)) *
          (∑ b ∈ s, pA b * interpL B hB (Q b)) +
        ((B.hiNum : ℝ) / (B.hiDen : ℝ) - (∑ a ∈ s, pA a * FranklEntropy.binEnt (Q a))) *
          (∑ b ∈ s, pA b * interpN B hB (Q b)) := by
      have hsep : ∀ (f g : Finset (Fin n) → ℝ) (c : ℝ),
          ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * ((f a - c) * g b) =
          ((∑ a ∈ s, pA a * f a) - c) * (∑ b ∈ s, pA b * g b) := by
        intro f g c
        have h1 : ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * ((f a - c) * g b) =
            (∑ a ∈ s, pA a * (f a - c)) * (∑ b ∈ s, pA b * g b) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
        have h2 : ∑ a ∈ s, pA a * (f a - c) = (∑ a ∈ s, pA a * f a) - c := by
          have : ∑ a ∈ s, pA a * (f a - c) = (∑ a ∈ s, pA a * f a) - (∑ a ∈ s, pA a) * c := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _; ring
          rw [this, hpA_pd.2, one_mul]
        rw [h1, h2]
      have hsep' : ∀ (f g : Finset (Fin n) → ℝ) (c : ℝ),
          ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * ((c - f a) * g b) =
          (c - (∑ a ∈ s, pA a * f a)) * (∑ b ∈ s, pA b * g b) := by
        intro f g c
        have h := hsep f g c
        have hneg : ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * ((c - f a) * g b) =
            -(∑ a ∈ s, ∑ b ∈ s, pA a * pA b * ((f a - c) * g b)) := by
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro a _
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro b _; ring
        rw [hneg, h]; ring
      unfold interpI
      have hadd : ∀ a ∈ s, ∀ b ∈ s,
          pA a * pA b * ((Q a - (B.mNum : ℝ) / (B.mDen : ℝ)) * interpK B hB (Q b) +
            (FranklEntropy.binEnt (Q a) - (B.loNum : ℝ) / (B.loDen : ℝ)) * interpL B hB (Q b) +
            ((B.hiNum : ℝ) / (B.hiDen : ℝ) - FranklEntropy.binEnt (Q a)) * interpN B hB (Q b)) =
          pA a * pA b * ((Q a - (B.mNum : ℝ) / (B.mDen : ℝ)) * interpK B hB (Q b)) +
          pA a * pA b * ((FranklEntropy.binEnt (Q a) - (B.loNum : ℝ) / (B.loDen : ℝ)) * interpL B hB (Q b)) +
          pA a * pA b * (((B.hiNum : ℝ) / (B.hiDen : ℝ) - FranklEntropy.binEnt (Q a)) * interpN B hB (Q b)) := by
        intro a _ b _; ring
      rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hadd a ha b hb))]
      simp_rw [Finset.sum_add_distrib]
      rw [hsep Q (fun b => interpK B hB (Q b)), hsep (fun a => FranklEntropy.binEnt (Q a)) (fun b => interpL B hB (Q b)),
        hsep' (fun a => FranklEntropy.binEnt (Q a)) (fun b => interpN B hB (Q b))]
    rw [hfact]
    have hK_nn : 0 ≤ ∑ b ∈ s, pA b * interpK B hB (Q b) :=
      Finset.sum_nonneg (fun b hb => mul_nonneg (hpA_pd.1 b hb) (interpK_nn hB (hQ_bd b hb).1 (hQ_bd b hb).2))
    have hL_nn : 0 ≤ ∑ b ∈ s, pA b * interpL B hB (Q b) :=
      Finset.sum_nonneg (fun b hb => mul_nonneg (hpA_pd.1 b hb) (interpL_bounds hB (hQ_bd b hb).1 (hQ_bd b hb).2).1)
    have hN_nn : 0 ≤ ∑ b ∈ s, pA b * interpN B hB (Q b) :=
      Finset.sum_nonneg (fun b hb => mul_nonneg (hpA_pd.1 b hb) (interpN_nn hB (hQ_bd b hb).1 (hQ_bd b hb).2))
    exact add_nonneg (add_nonneg (mul_nonneg (by linarith [hm_eq]) hK_nn)
      (mul_nonneg (by linarith [he_eq]) hL_nn)) (mul_nonneg (by linarith [he_eq]) hN_nn)
  have hI_symm : ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * interpI B hB (Q b) (Q a) =
      ∑ a ∈ s, ∑ b ∈ s, pA a * pA b * interpI B hB (Q a) (Q b) := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
  -- Step 5: Assemble `deltaCoord F P L k > 0`!
  have hsplit_fg :
      (∑ p ∈ S, μ p * (if k ∈ p.1.1 ∪ p.1.2.1 then (gOf p.1 + gOf p.2) / 2 else 0)) +
      (∑ p ∈ S, μ p * (if k ∈ p.1.1 ∪ p.1.2.1 then ∑ r : Fin 3, vOf p.1 r * vOf p.2 r else 0)) =
      ∑ p ∈ S, μ p * (if k ∈ p.1.1 ∪ p.1.2.1 then (gOf p.1 + gOf p.2) / 2 + ∑ r : Fin 3, vOf p.1 r * vOf p.2 r else 0) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _
    by_cases hk : k ∈ p.1.1 ∪ p.1.2.1
    · simp [hk]; ring
    · simp [hk]
  have hsum_comb :
      ∑ a ∈ s, ∑ b ∈ s, pA a * pA b *
        (let sel := selectBandRec B hB F P k a b
         let C := B.recs sel.1
         let r := if sel.2 then Q b else Q a
         let t := if sel.2 then Q a else Q b
         rectResidual B hB C r t + interpI B hB (Q a) (Q b) + interpI B hB (Q b) (Q a)) =
      (∑ a ∈ s, ∑ b ∈ s, pA a * pA b *
        (let sel := selectBandRec B hB F P k a b
         let C := B.recs sel.1
         let r := if sel.2 then Q b else Q a
         let t := if sel.2 then Q a else Q b
         rectResidual B hB C r t)) +
      (∑ a ∈ s, ∑ b ∈ s, pA a * pA b * interpI B hB (Q a) (Q b)) +
      (∑ a ∈ s, ∑ b ∈ s, pA a * pA b * interpI B hB (Q b) (Q a)) := by
    have hpt : ∀ a ∈ s, ∀ b ∈ s,
        pA a * pA b *
          (let sel := selectBandRec B hB F P k a b
           let C := B.recs sel.1
           let r := if sel.2 then Q b else Q a
           let t := if sel.2 then Q a else Q b
           rectResidual B hB C r t + interpI B hB (Q a) (Q b) + interpI B hB (Q b) (Q a)) =
        pA a * pA b *
          (let sel := selectBandRec B hB F P k a b
           let C := B.recs sel.1
           let r := if sel.2 then Q b else Q a
           let t := if sel.2 then Q a else Q b
           rectResidual B hB C r t) +
        pA a * pA b * interpI B hB (Q a) (Q b) +
        pA a * pA b * interpI B hB (Q b) (Q a) := by
      intro a _ b _; dsimp only; ring
    rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hpt a ha b hb))]
    simp_rw [Finset.sum_add_distrib]
  unfold deltaCoord; dsimp only
  linarith

end YZBandSound

end
