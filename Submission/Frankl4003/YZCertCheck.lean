module
-- Adapted from lukeivers/frankl-union-closed-4002-lean4 @ 5a66e6cc (Apache-2.0): imports renamed to Submission.Frankl4003.*.

public import Submission.Frankl4003.YangZhangCore
public import Submission.Frankl4003.RationalLogCert

/-
Frankl's Union-Closed Sets Conjecture — Lean 4.36.0 Certification Library
Module: `YZCertCheck.lean`
Certificate Data Structures, Packed 240-bit Pair Checker, Row-Range Coverage,
and Signed Integer Corner Reflection Checker:
1. `BandRecord`, `BandSpec`, `BandWellFormed`, `PairValid`, `BandPairsValid`,
   `CornerResidual`, `BandCornersValid`.
2. Packed 240-bit `Nat` witness decoder (`unpack48`, `nextW`) + unrolled Boolean checker
   `checkYZPairFast` (proved equivalent to `RationalLogCert.checkYZPairCert`) + signed-exponent
   clamping (`clamp_bound`) → `checkPairPacked_sound`!
3. Structural `RowRangeValid` + `checkRowBlock` + `checkRowBlock_sound` + `rowRange_append`
   (zero trust in arbitrary pair lists — proves exact `∀ i ≤ j, PairValid`).
4. Signed integer corner checker `checkCornerInt` + `checkCornerInt_sound` (collects
   nonnegative entropy coefficients first) + certified node/record
   enclosures backed by `RationalLogCert.binEntInterval_sound` & `logInterval_sound`.
Zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section

open Finset BigOperators FranklEntropy YangZhangLemma3 YangZhangCore RationalLogCert

namespace YZCertCheck

/-! ### Section 1: Band Certificate Data & Semantic Predicates -/

/-- A single Yang–Zhang band record `(s, a, u, g, v₀, v₁, v₂)` scaled by `M = 10^16`.
Vectors of dimension `< 3` are zero-padded (`dv ∈ {0, 1, 2, 3}` across all 12 bands). -/
structure BandRecord where
  s : ℕ
  a : ℕ
  u : ℕ
  g : ℤ
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
deriving Repr, DecidableEq

/-- Well-formedness of a `BandRecord` for `λ = (4/5, 1/5)`:
`0 < s < M`, `0 < a < M`, `2*u ≤ s` (`s₁ = s - 2u ≥ 0`), `u ≤ 2*(M - s)` (`s₀ = s + u/2 ≤ M`). -/
def RecordWellFormed (M : ℕ) (r : BandRecord) : Prop :=
  0 < r.s ∧ r.s < M ∧ 0 < r.a ∧ r.a < M ∧ 2 * r.u ≤ r.s ∧ r.u ≤ 2 * (M - r.s)

def checkRecordWellFormed (M : ℕ) (r : BandRecord) : Bool :=
  0 < r.s && r.s < M && 0 < r.a && r.a < M && 2 * r.u ≤ r.s && r.u ≤ 2 * (M - r.s)

lemma checkRecordWellFormed_sound {M : ℕ} {r : BandRecord}
    (h : checkRecordWellFormed M r = true) : RecordWellFormed M r := by
  unfold checkRecordWellFormed at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Full specification of one entropy band `[loNum/loDen, hiNum/hiDen]`. -/
structure BandSpec where
  M : ℕ
  mNum : ℕ
  mDen : ℕ
  loNum : ℕ
  loDen : ℕ
  hiNum : ℕ
  hiDen : ℕ
  n : ℕ
  nodes : Fin (n + 1) → ℕ
  cols : Fin (n + 1) → ℕ × ℕ × ℕ
  recCount : ℕ
  recs : Fin recCount → BandRecord
  rectRec : Fin n → Fin n → Fin recCount

/-- Well-formedness of a `BandSpec`. -/
def BandWellFormed (B : BandSpec) : Prop :=
  0 < B.M ∧ 2 ∣ B.M ∧ 0 < B.mDen ∧ 0 < B.loDen ∧ 0 < B.hiDen ∧ 0 < B.n ∧
  B.nodes 0 = 0 ∧ B.nodes (Fin.last B.n) = B.M ∧
  (∀ i : Fin B.n, B.nodes i.castSucc < B.nodes i.succ) ∧
  (∀ i : Fin (B.n + 1), 2 * (B.cols i).2.1 ≤ 5 * B.M) ∧
  (∀ r : Fin B.recCount, RecordWellFormed B.M (B.recs r))

/-- Real-valued reference 5-class law `ρ` for two records `A, B` at scale `M`. -/
noncomputable def recordRho (M : ℕ) (A B : BandRecord) : Fin 5 → ℝ :=
  let sA := (A.s : ℝ) / (M : ℝ)
  let aA := (A.a : ℝ) / (M : ℝ)
  let uA := (A.u : ℝ) / (M : ℝ)
  let sB := (B.s : ℝ) / (M : ℝ)
  let aB := (B.a : ℝ) / (M : ℝ)
  let uB := (B.u : ℝ) / (M : ℝ)
  let mass := sA * sB + uA * uB
  fun c => match c with
    | ⟨0, _⟩ => mass * aA * aB
    | ⟨1, _⟩ => mass * aA * (1 - aB)
    | ⟨2, _⟩ => mass * (1 - aA) * aB
    | ⟨3, _⟩ => mass * (1 - aA) * (1 - aB)
    | ⟨4, _⟩ => 1 - mass

/-- Semantic pair validity for two records `A, B` at scale `M`:
for ALL `t ≥ 0` and ALL `q ∈ Δ₄`, `(g_A + g_B)/(2 M) + ⟨v_A, v_B⟩/M² ≤ W(t, q) + 3 D(q ‖ ρ)`. -/
def PairValid (M : ℕ) (A B : BandRecord) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ (q : Fin 5 → ℝ), (∀ c, 0 ≤ q c) → (∑ c : Fin 5, q c = 1) →
    ((A.g : ℝ) + (B.g : ℝ)) / (2 * (M : ℝ)) +
      ((A.v0 : ℝ) * (B.v0 : ℝ) + (A.v1 : ℝ) * (B.v1 : ℝ) + (A.v2 : ℝ) * (B.v2 : ℝ)) / (M : ℝ) ^ 2 ≤
    yzW t q + 3 * yzKL5 q (recordRho M A B)

/-- Semantic pair validity for ALL unordered record pairs `i ≤ j` in band `B`. -/
def BandPairsValid (B : BandSpec) : Prop :=
  ∀ i j : Fin B.recCount, i ≤ j → PairValid B.M (B.recs i) (B.recs j)

/-- Exact transposition symmetry of `PairValid`: `PairValid M A B → PairValid M B A`! -/
lemma pairValid_symm {M : ℕ} {A B : BandRecord} (h : PairValid M A B) : PairValid M B A := by
  intro t ht q hq0 hq_sum
  -- Transposition `σ : Fin 4 ≃ Fin 4` swapping `1 ↔ 2` (fixing `0, 3`)
  let σ : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) (2 : Fin 4)
  have hq'_nn : ∀ c : Fin 5, 0 ≤ (q ∘ perm4To5 σ) c := fun c => hq0 _
  have hq'_sum : ∑ c : Fin 5, (q ∘ perm4To5 σ) c = 1 := by
    simpa only [Function.comp_apply] using (Equiv.sum_comp (perm4To5 σ) q).trans hq_sum
  have hAB := h t ht (q ∘ perm4To5 σ) hq'_nn hq'_sum
  have hρ_eq : recordRho M A B = (recordRho M B A) ∘ perm4To5 σ := by
    have hσ0 : perm4To5 σ 0 = 0 := by decide
    have hσ1 : perm4To5 σ 1 = 2 := by decide
    have hσ2 : perm4To5 σ 2 = 1 := by decide
    have hσ3 : perm4To5 σ 3 = 3 := by decide
    have hσ4 : perm4To5 σ 4 = 4 := by decide
    funext c
    fin_cases c
    · change recordRho M A B 0 = recordRho M B A (perm4To5 σ 0)
      rw [hσ0]; unfold recordRho; dsimp only; ring
    · change recordRho M A B 1 = recordRho M B A (perm4To5 σ 1)
      rw [hσ1]; unfold recordRho; dsimp only; ring
    · change recordRho M A B 2 = recordRho M B A (perm4To5 σ 2)
      rw [hσ2]; unfold recordRho; dsimp only; ring
    · change recordRho M A B 3 = recordRho M B A (perm4To5 σ 3)
      rw [hσ3]; unfold recordRho; dsimp only; ring
    · change recordRho M A B 4 = recordRho M B A (perm4To5 σ 4)
      rw [hσ4]; unfold recordRho; dsimp only; ring
  rw [hρ_eq, yzW_add_kl_perm4 σ t q (recordRho M B A)] at hAB
  have hcomm :
      ((B.g : ℝ) + (A.g : ℝ)) / (2 * (M : ℝ)) +
        ((B.v0 : ℝ) * (A.v0 : ℝ) + (B.v1 : ℝ) * (A.v1 : ℝ) + (B.v2 : ℝ) * (A.v2 : ℝ)) / (M : ℝ) ^ 2 =
      ((A.g : ℝ) + (B.g : ℝ)) / (2 * (M : ℝ)) +
        ((A.v0 : ℝ) * (B.v0 : ℝ) + (A.v1 : ℝ) * (B.v1 : ℝ) + (A.v2 : ℝ) * (B.v2 : ℝ)) / (M : ℝ) ^ 2 := by
    ring
  linarith

/-- Grid-node multiplier function `I_node(x, col_j)` at `x ∈ [0, 1]` and column `(K, L, N)`. -/
noncomputable def colTerm (B : BandSpec) (x : ℝ) (col : ℕ × ℕ × ℕ) : ℝ :=
  ((x - (B.mNum : ℝ) / (B.mDen : ℝ)) * (col.1 : ℝ) +
   (FranklEntropy.binEnt x - (B.loNum : ℝ) / (B.loDen : ℝ)) * (col.2.1 : ℝ) +
   ((B.hiNum : ℝ) / (B.hiDen : ℝ) - FranklEntropy.binEnt x) * (col.2.2 : ℝ)) / (B.M : ℝ)

/-- Corner residual `D_C(r, t)` evaluated at two grid nodes `(b, a)` (`r = x_b, t = x_a`,
with columns `cols b` and `cols a` and record `C`). -/
noncomputable def cornerResidualAtNodes (B : BandSpec) (C : BandRecord)
    (a b : Fin (B.n + 1)) : ℝ :=
  let r := (B.nodes b : ℝ) / (B.M : ℝ)
  let t := (B.nodes a : ℝ) / (B.M : ℝ)
  let s := (C.s : ℝ) / (B.M : ℝ)
  let ca := (C.a : ℝ) / (B.M : ℝ)
  (5 / 2 : ℝ) * (FranklEntropy.binEnt t + FranklEntropy.binEnt r) +
  (1 - r * t) * ((C.g : ℝ) / (B.M : ℝ)) +
  6 * (r * (1 - t) * Real.log (s * ca) +
       t * (1 - r) * Real.log (s * (1 - ca)) +
       (1 - r) * (1 - t) * Real.log (1 - s)) -
  colTerm B t (B.cols b) - colTerm B r (B.cols a)

/-- Semantic corner validity for ALL 4 corners of ALL unordered grid rectangles `i ≤ j` in band `B`. -/
def BandCornersValid (B : BandSpec) : Prop :=
  ∀ i j : Fin B.n, i ≤ j →
    0 < cornerResidualAtNodes B (B.recs (B.rectRec i j)) i.castSucc j.castSucc ∧
    0 < cornerResidualAtNodes B (B.recs (B.rectRec i j)) i.castSucc j.succ ∧
    0 < cornerResidualAtNodes B (B.recs (B.rectRec i j)) i.succ j.castSucc ∧
    0 < cornerResidualAtNodes B (B.recs (B.rectRec i j)) i.succ j.succ

/-! ### Section 2: Packed 240-bit Witness Decoder & Unrolled Fast Pair Checker -/

/-- Unpack one 48-bit field `(m + (e << 40))` to `m * 2^e` (pure `Nat` arithmetic). -/
def unpack48 (w : ℕ) : ℕ :=
  (w % 2 ^ 40) * 2 ^ ((w / 2 ^ 40) % 256)

/-- Advance to the next 48-bit field in a 240-bit packed witness. -/
def nextW (w : ℕ) : ℕ :=
  w / 2 ^ 48

/-- Unrolled pure-Boolean `checkYZPairFast` (ZERO `Fin` quantifiers, includes all 5 positivity
checks and `p0 + p1 + p2 + p3 + p4 = M^4`!). -/
def checkYZPairFast (M S c n steps J x0 x1 x2 x3 p0 p1 p2 p3 p4 : ℕ) : Bool :=
  let R := J ^ 4
  let D := (J + x0) * (J + x1) * (J + x2) * (J + x3) - R
  let Q0 := x0 * J ^ 3
  let Q1 := x1 * J ^ 3
  let Q2 := x2 * J ^ 3
  let Q3 := x3 * J ^ 3
  let sumQ := Q0 + Q1 + Q2 + Q3
  let H := (D - Q0) * (D - Q1) * (D - Q2) * (D - Q3)
  let E := expUpperInt S c n steps
  let U := (D + R) * M ^ 12 * S
  (0 < M) && (0 < S) && (0 < J) && (c < n) && (sumQ < D) &&
  (p0 + p1 + p2 + p3 + p4 == M ^ 4) &&
  (0 < p0) && (0 < p1) && (0 < p2) && (0 < p3) && (0 < p4) &&
  (0 < x0) && (0 < x1) && (0 < x2) && (0 < x3) &&
  (E * p0 ^ 3 * H * (R + Q0) ≤ U * Q0 ^ 3 * (D - Q0)) &&
  (E * p1 ^ 3 * H * (R + Q1) ≤ U * Q1 ^ 3 * (D - Q1)) &&
  (E * p2 ^ 3 * H * (R + Q2) ≤ U * Q2 ^ 3 * (D - Q2)) &&
  (E * p3 ^ 3 * H * (R + Q3) ≤ U * Q3 ^ 3 * (D - Q3)) &&
  (E * p4 ^ 3 * H ≤ U * (D - sumQ) ^ 3)

/-- Equivalence bridge: `checkYZPairFast = true` implies `RationalLogCert.checkYZPairCert = true`! -/
theorem checkYZPairFast_imp_cert (M S c n steps J x0 x1 x2 x3 p0 p1 p2 p3 p4 : ℕ)
    (h : checkYZPairFast M S c n steps J x0 x1 x2 x3 p0 p1 p2 p3 p4 = true) :
    checkYZPairCert M S c n steps J
      (![x0, x1, x2, x3]) (![p0, p1, p2, p3, p4]) = true := by
  unfold checkYZPairFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, hS⟩, hJ⟩, hcn⟩, hsumQ⟩, hpSum⟩,
    hp0⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hx0⟩, hx1⟩, hx2⟩, hx3⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩
  unfold checkYZPairCert
  simp only [decide_eq_true_eq]
  refine ⟨hM, hS, hJ, hcn, hsumQ, hpSum, ?_, ?_, ?_, hc4⟩
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption

/-- Signed exponent clamping bridge: `c / M² ≤ c.toNat / M²`. -/
lemma clamp_bound (c : ℤ) (M : ℕ) :
    (c : ℝ) / (M : ℝ) ^ 2 ≤ (c.toNat : ℝ) / (M : ℝ) ^ 2 := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast Int.self_le_toNat c

/-- Full packed-witness checker for one record pair `(A, B)` at scale `M` (recomputes `mass`,
`p0..p4`, signed `c`, `c.toNat`, unpacks 5 trial integers from `w : ℕ`, calls `checkYZPairFast`!). -/
def checkPairPacked (M : ℕ) (A B : BandRecord) (w : ℕ) : Bool :=
  let mass := A.s * B.s + A.u * B.u
  if mass ≥ M * M then false
  else
    let p0 := mass * A.a * B.a
    let p1 := mass * A.a * (M - B.a)
    let p2 := mass * (M - A.a) * B.a
    let p3 := mass * (M - A.a) * (M - B.a)
    let p4 := (M * M - mass) * M * M
    let c : ℤ := (A.g + B.g) * ((M / 2 : ℕ) : ℤ) + A.v0 * B.v0 + A.v1 * B.v1 + A.v2 * B.v2
    let x0 := unpack48 w
    let w1 := nextW w
    let x1 := unpack48 w1
    let w2 := nextW w1
    let x2 := unpack48 w2
    let w3 := nextW w2
    let x3 := unpack48 w3
    let J  := unpack48 (nextW w3)
    checkYZPairFast M (10 ^ 36) c.toNat (M * M * 2 ^ 44) 44 J x0 x1 x2 x3 p0 p1 p2 p3 p4

/-- **Soundness of `checkPairPacked`**:
Whenever `2 ∣ M`, `A.a ≤ M`, `B.a ≤ M`, and `checkPairPacked M A B w = true`, the exact real-valued
Yang–Zhang pair inequality `PairValid M A B` holds for ALL `t ≥ 0` and ALL `q ∈ Δ₄`! -/
theorem checkPairPacked_sound {M : ℕ} {A B : BandRecord} {w : ℕ}
    (h2M : 2 ∣ M) (hAa : A.a ≤ M) (hBa : B.a ≤ M)
    (hok : checkPairPacked M A B w = true) :
    PairValid M A B := by
  unfold checkPairPacked at hok
  dsimp only at hok
  by_cases hmass_ge : A.s * B.s + A.u * B.u ≥ M * M
  · simp [hmass_ge] at hok
  · simp only [hmass_ge, ↓reduceIte] at hok
    push Not at hmass_ge
    set mass := A.s * B.s + A.u * B.u
    set p0 := mass * A.a * B.a
    set p1 := mass * A.a * (M - B.a)
    set p2 := mass * (M - A.a) * B.a
    set p3 := mass * (M - A.a) * (M - B.a)
    set p4 := (M * M - mass) * M * M
    set c : ℤ := (A.g + B.g) * ((M / 2 : ℕ) : ℤ) + A.v0 * B.v0 + A.v1 * B.v1 + A.v2 * B.v2
    set x0 := unpack48 w
    set x1 := unpack48 (nextW w)
    set x2 := unpack48 (nextW (nextW w))
    set x3 := unpack48 (nextW (nextW (nextW w)))
    set J  := unpack48 (nextW (nextW (nextW (nextW w))))
    have hcert := checkYZPairFast_imp_cert M (10 ^ 36) c.toNat (M * M * 2 ^ 44) 44 J
      x0 x1 x2 x3 p0 p1 p2 p3 p4 hok
    have hsound := checkYZPairCert_sound M (10 ^ 36) c.toNat (M * M * 2 ^ 44) 44 J
      (![x0, x1, x2, x3]) (![p0, p1, p2, p3, p4]) hcert
    -- Extract positivity of `M`, `J`, `x_i` from `hok`
    unfold checkYZPairFast at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_pos, _⟩, hJ_pos⟩, _⟩, _⟩, _⟩,
      _⟩, _⟩, _⟩, _⟩, _⟩, hx0⟩, hx1⟩, hx2⟩, hx3⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM_pos
    have hJr : (0 : ℝ) < J := by exact_mod_cast hJ_pos
    let r : Fin 4 → ℝ := fun i => ((![x0, x1, x2, x3] i : ℕ) : ℝ) / (J : ℝ)
    have hr_pos : ∀ i : Fin 4, 0 < r i := by
      intro i; fin_cases i
      · exact div_pos (by exact_mod_cast hx0) hJr
      · exact div_pos (by exact_mod_cast hx1) hJr
      · exact div_pos (by exact_mod_cast hx2) hJr
      · exact div_pos (by exact_mod_cast hx3) hJr
    -- Match `((![p0,p1,p2,p3,p4] i : ℕ) : ℝ) / (M : ℝ)^4` to `recordRho M A B i`!
    have hρ_match : ∀ i : Fin 5, ((![p0, p1, p2, p3, p4] i : ℕ) : ℝ) / (M : ℝ) ^ 4 =
        recordRho M A B i := by
      intro i
      fin_cases i
      · change (p0 : ℝ) / (M : ℝ) ^ 4 = recordRho M A B 0
        simp only [p0, mass, recordRho]
        push_cast; field_simp [hMr.ne']
      · change (p1 : ℝ) / (M : ℝ) ^ 4 = recordRho M A B 1
        simp only [p1, mass, recordRho]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hBa]
        field_simp [hMr.ne']
      · change (p2 : ℝ) / (M : ℝ) ^ 4 = recordRho M A B 2
        simp only [p2, mass, recordRho]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hAa]
        field_simp [hMr.ne']
      · change (p3 : ℝ) / (M : ℝ) ^ 4 = recordRho M A B 3
        simp only [p3, mass, recordRho]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub hAa, Nat.cast_sub hBa]
        field_simp [hMr.ne']
      · change (p4 : ℝ) / (M : ℝ) ^ 4 = recordRho M A B 4
        simp only [p4, mass, recordRho]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hmass_ge.le, Nat.cast_mul, Nat.cast_add,
          Nat.cast_mul, Nat.cast_mul]
        field_simp [hMr.ne']
    -- Match `d_clamped = c.toNat * 2^44 / (M * M * 2^44) = c.toNat / M^2`!
    have hd_eq : (c.toNat : ℝ) * (2 ^ 44 : ℝ) / (((M * M * 2 ^ 44 : ℕ) : ℝ)) =
        (c.toNat : ℝ) / (M : ℝ) ^ 2 := by
      push_cast; field_simp [hMr.ne']; norm_num
    -- Match `c / M^2` to `(A.g + B.g)/(2*M) + ⟨vA, vB⟩/M^2`!
    have hc_eq : (c : ℝ) / (M : ℝ) ^ 2 =
        ((A.g : ℝ) + (B.g : ℝ)) / (2 * (M : ℝ)) +
          ((A.v0 : ℝ) * (B.v0 : ℝ) + (A.v1 : ℝ) * (B.v1 : ℝ) + (A.v2 : ℝ) * (B.v2 : ℝ)) / (M : ℝ) ^ 2 := by
      have hM2 : (2 : ℝ) * ((M / 2 : ℕ) : ℝ) = (M : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' h2M
      have hc_cast : (c : ℝ) = ((A.g : ℝ) + (B.g : ℝ)) * ((M / 2 : ℕ) : ℝ) +
          (A.v0 : ℝ) * (B.v0 : ℝ) + (A.v1 : ℝ) * (B.v1 : ℝ) + (A.v2 : ℝ) * (B.v2 : ℝ) := by
        simp only [c, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      rw [hc_cast]
      field_simp [hMr.ne']
      linear_combination ((A.g : ℝ) + (B.g : ℝ)) * hM2
    -- Apply `YangZhangLemma3.yang_zhang_lemma3` and `clamp_bound`!
    intro t ht q hq0 hq_sum
    have hρ_pos : ∀ i : Fin 5, 0 < recordRho M A B i := fun i => by
      rw [← hρ_match i]; exact hsound.2.1 i
    have hcls4 : ∀ i : Fin 4,
        Real.exp ((c.toNat : ℝ) / (M : ℝ) ^ 2) * (recordRho M A B i.castSucc) ^ 3 ≤
          yzC r * (yzXi r i) ^ 3 * ((1 - yzXi r i) / (yzT r + yzXi r i)) := by
      intro i
      have hi := hsound.2.2.2.1 i
      dsimp only at hi
      rw [hd_eq, hρ_match i.castSucc] at hi
      exact hi
    have hcls5 : Real.exp ((c.toNat : ℝ) / (M : ℝ) ^ 2) * (recordRho M A B 4) ^ 3 ≤
        yzC r * (yzXi5 r) ^ 3 := by
      have h5 := hsound.2.2.2.2
      dsimp only at h5
      rw [hd_eq, hρ_match 4] at h5
      exact h5
    have hl3 := yang_zhang_lemma3 r hr_pos (recordRho M A B) hρ_pos
      ((c.toNat : ℝ) / (M : ℝ) ^ 2) hcls4 hcls5 t ht q hq0 hq_sum
    have hcl := clamp_bound c M
    linarith

/-! ### Section 3: Structural Row-Block Coverage -/

/-- Structural predicate: every pair `(row, j)` with `start ≤ j < stop` (and `row, j < B.recCount`)
satisfies `PairValid B.M (B.recs row) (B.recs j)`. -/
def RowRangeValid (B : BandSpec) (row start stop : ℕ) : Prop :=
  ∀ (hrow : row < B.recCount) (j : ℕ) (hj : j < B.recCount),
    start ≤ j → j < stop → PairValid B.M (B.recs ⟨row, hrow⟩) (B.recs ⟨j, hj⟩)

/-- Check one contiguous row block starting at `(row, j)` against a list of packed witnesses. -/
def checkRowBlock (B : BandSpec) (row j : ℕ) : List ℕ → Bool
  | [] => true
  | w :: ws =>
    if hrow : row < B.recCount then
      if hj : j < B.recCount then
        checkPairPacked B.M (B.recs ⟨row, hrow⟩) (B.recs ⟨j, hj⟩) w &&
        checkRowBlock B row (j + 1) ws
      else false
    else false

/-- **Soundness of `checkRowBlock`** (proves structural coverage of `[start, start + ws.length)`)! -/
theorem checkRowBlock_sound (B : BandSpec) (hB : BandWellFormed B)
    (row start : ℕ) (ws : List ℕ)
    (hok : checkRowBlock B row start ws = true) :
    RowRangeValid B row start (start + ws.length) := by
  induction ws generalizing start with
  | nil =>
    intro _ j _ hge hlt
    simp only [List.length_nil] at hlt
    omega
  | cons w ws ih =>
    unfold checkRowBlock at hok
    by_cases hrow : row < B.recCount
    · by_cases hj : start < B.recCount
      · simp only [hrow, hj, ↓reduceDIte, Bool.and_eq_true] at hok
        have hpair : PairValid B.M (B.recs ⟨row, hrow⟩) (B.recs ⟨start, hj⟩) :=
          checkPairPacked_sound hB.2.1 (hB.2.2.2.2.2.2.2.2.2.2 ⟨row, hrow⟩).2.2.2.1.le
            (hB.2.2.2.2.2.2.2.2.2.2 ⟨start, hj⟩).2.2.2.1.le hok.1
        have hrest := ih (start + 1) hok.2
        intro hrow' j hj' hge hlt
        rcases eq_or_lt_of_le hge with rfl | hgt
        · exact hpair
        · exact hrest hrow' j hj' hgt (by simp only [List.length_cons] at hlt; omega)
      · simp [hrow, hj] at hok
    · simp [hrow] at hok

/-- Combine two adjacent row blocks `[a, b)` and `[b, c)` into `[a, c)`! -/
lemma rowRange_append {B : BandSpec} {row a b c : ℕ}
    (h1 : RowRangeValid B row a b) (h2 : RowRangeValid B row b c) :
    RowRangeValid B row a c := by
  intro hrow j hj ha hc
  by_cases hjb : j < b
  · exact h1 hrow j hj ha hjb
  · exact h2 hrow j hj (by omega) hc

/-- Assemble `BandPairsValid B` from complete row coverage `∀ row < recCount, RowRangeValid B row row recCount`! -/
lemma bandPairsValid_of_rows {B : BandSpec}
    (hrows : ∀ row : Fin B.recCount, RowRangeValid B row.val row.val B.recCount) :
    BandPairsValid B := by
  intro i j hij
  exact hrows i i.isLt j.val j.isLt hij j.isLt

/-! ### Section 4: Signed Integer Corner Checker & Certified Log/Entropy Enclosures -/

/-- Check that `zLo / U ≤ binEnt (node / M)` using `RationalLogCert.binEntInterval prec`!
(Handles `node = 0` and `node = M` directly where `binEnt = 0`.) -/
def checkNodeEntLo (M U prec node zLo : ℕ) : Bool :=
  if node = 0 ∨ node = M then zLo == 0
  else
    let q : ℚ := (node : ℚ) / (M : ℚ)
    let iv := binEntInterval prec q q
    decide ((zLo : ℚ) / (U : ℚ) ≤ iv.1)

theorem checkNodeEntLo_sound {M U prec node zLo : ℕ}
    (hM : 0 < M) (_hU : 0 < U) (hnode : node ≤ M)
    (hok : checkNodeEntLo M U prec node zLo = true) :
    (zLo : ℝ) / (U : ℝ) ≤ FranklEntropy.binEnt ((node : ℝ) / (M : ℝ)) := by
  unfold checkNodeEntLo at hok
  split_ifs at hok with h0M
  · simp only [beq_iff_eq] at hok
    subst hok
    have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    rcases h0M with h0 | hEq
    · rw [h0]; simp [FranklEntropy.binEnt_zero]
    · rw [hEq, div_self hMr]; simp [FranklEntropy.binEnt_one]
  · push Not at h0M
    simp only [decide_eq_true_eq] at hok
    have hq0 : (0 : ℚ) ≤ (node : ℚ) / (M : ℚ) := by positivity
    have hq1 : (node : ℚ) / (M : ℚ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hM)]; exact_mod_cast hnode
    have hcast : (((node : ℚ) / (M : ℚ) : ℚ) : ℝ) = (node : ℝ) / (M : ℝ) := by push_cast; rfl
    have hiv := (binEntInterval_sound prec ((node : ℚ) / (M : ℚ)) ((node : ℚ) / (M : ℚ))
      hq0 le_rfl hq1 (p := (node : ℝ) / (M : ℝ)) hcast.le hcast.ge).1
    have hbin_eq : RationalLogCert.binEnt ((node : ℝ) / (M : ℝ)) =
        FranklEntropy.binEnt ((node : ℝ) / (M : ℝ)) := by
      unfold RationalLogCert.binEnt FranklEntropy.binEnt RationalLogCert.entTerm FranklEntropy.entTerm
      rfl
    have hle : (zLo : ℝ) / (U : ℝ) ≤ ((binEntInterval prec ((node : ℚ) / (M : ℚ)) ((node : ℚ) / (M : ℚ))).1 : ℝ) := by
      have h' : (((zLo : ℚ) / (U : ℚ) : ℚ) : ℝ) ≤
          ((binEntInterval prec ((node : ℚ) / (M : ℚ)) ((node : ℚ) / (M : ℚ))).1 : ℝ) :=
        Rat.cast_le.mpr hok
      simpa only [Rat.cast_div, Rat.cast_natCast] using h'
    rw [hbin_eq] at hiv
    linarith

/-- Check that `-(logNegHi / U) ≤ Real.log (num / den)` using `RationalLogCert.logInterval prec`! -/
def checkLogNegHi (U prec num den logNegHi : ℕ) : Bool :=
  0 < num && 0 < den &&
  let iv := logInterval prec ((num : ℚ) / (den : ℚ))
  decide ((-(logNegHi : ℚ)) / (U : ℚ) ≤ iv.1)

theorem checkLogNegHi_sound {U prec num den logNegHi : ℕ}
    (hok : checkLogNegHi U prec num den logNegHi = true) :
    -((logNegHi : ℝ) / (U : ℝ)) ≤ Real.log ((num : ℝ) / (den : ℝ)) := by
  unfold checkLogNegHi at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hnum, hden⟩, hle⟩
  have hq_pos : (0 : ℚ) < (num : ℚ) / (den : ℚ) := div_pos (by exact_mod_cast hnum) (by exact_mod_cast hden)
  have hiv := (logInterval_sound prec ((num : ℚ) / (den : ℚ)) hq_pos).1
  have hcast : (((num : ℚ) / (den : ℚ) : ℚ) : ℝ) = (num : ℝ) / (den : ℝ) := by push_cast; rfl
  have hle_r : -((logNegHi : ℝ) / (U : ℝ)) ≤ ((logInterval prec ((num : ℚ) / (den : ℚ))).1 : ℝ) := by
    have h' : (((-(logNegHi : ℚ)) / (U : ℚ) : ℚ) : ℝ) ≤
        ((logInterval prec ((num : ℚ) / (den : ℚ))).1 : ℝ) :=
      Rat.cast_le.mpr hle
    simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_natCast, neg_div] using h'
  rw [hcast] at hiv
  linarith

/-- **Pure Signed-Integer Corner Checker** (pure integer arithmetic without `Real.log` or `ℚ`):
Given pre-certified integer lower bounds `zLoA, zLoB` (scaled by `U`) for `binEnt t, binEnt r`,
and `l0, l1, l2` (scaled by `U`) with `-l_d / U ≤ log R_d`, collects the nonnegative entropy
coefficients `(5*M - 2*L_b + 2*N_b)` and `(5*M - 2*L_a + 2*N_a)` FIRST, clears the common
denominator `2 * M^2 * mDen * loDen * hiDen * U`, and checks strict positivity `0 < scoreInt`! -/
def checkCornerInt (M U mNum mDen loNum loDen hiNum hiDen : ℕ)
    (nA nB zLoA zLoB : ℕ) (colA colB : ℕ × ℕ × ℕ) (gRec : ℤ) (l0 l1 l2 : ℕ) : Bool :=
  let Mz : ℤ := M
  let Uz : ℤ := U
  let mDz : ℤ := mDen
  let loDz : ℤ := loDen
  let hiDz : ℤ := hiDen
  let cA : ℤ := 5 * Mz - 2 * (colB.2.1 : ℤ) + 2 * (colB.2.2 : ℤ)
  let cB : ℤ := 5 * Mz - 2 * (colA.2.1 : ℤ) + 2 * (colA.2.2 : ℤ)
  -- Scale every term by `2 * M^2 * U * mDen * loDen * hiDen`:
  -- Entropy term: `(cA * zLoA + cB * zLoB) * M * mDen * loDen * hiDen`
  let entPart : ℤ := (cA * (zLoA : ℤ) + cB * (zLoB : ℤ)) * Mz * mDz * loDz * hiDz
  -- `g` term: `2 * (M^2 - nA * nB) * gRec * U * mDen * loDen * hiDen / M` → wait: `(1 - r*t) * (gRec / M) = (M^2 - nA*nB) * gRec / M^3`!
  -- Multiply EVERYTHING by one extra `M` (common denominator `2 * M^3 * U * mDen * loDen * hiDen`)!
  let entPart' : ℤ := entPart * Mz
  let gPart : ℤ := 2 * (Mz * Mz - (nA : ℤ) * (nB : ℤ)) * gRec * Uz * mDz * loDz * hiDz
  -- Log term: `-12 * (nB*(M-nA)*l0 + nA*(M-nB)*l1 + (M-nA)*(M-nB)*l2) * M * mDen * loDen * hiDen`
  let logPart : ℤ := -12 * ((nB : ℤ) * (Mz - (nA : ℤ)) * (l0 : ℤ) +
    (nA : ℤ) * (Mz - (nB : ℤ)) * (l1 : ℤ) +
    (Mz - (nA : ℤ)) * (Mz - (nB : ℤ)) * (l2 : ℤ)) * Mz * mDz * loDz * hiDz
  -- Remaining affine terms from `-colTerm(t, colB) - colTerm(r, colA)`:
  -- `-((t - mNum/mDen)*K_B + (r - mNum/mDen)*K_A)/M + (loNum/loDen)*(L_B + L_A)/M - (hiNum/hiDen)*(N_B + N_A)/M`
  let kPart : ℤ := -2 * ((((nA : ℤ) * mDz - (mNum : ℤ) * Mz) * (colB.1 : ℤ) +
    ((nB : ℤ) * mDz - (mNum : ℤ) * Mz) * (colA.1 : ℤ)) * Mz * Uz * loDz * hiDz)
  let lPart : ℤ := 2 * (loNum : ℤ) * ((colB.2.1 : ℤ) + (colA.2.1 : ℤ)) * Mz * Mz * Uz * mDz * hiDz
  let nPart : ℤ := -2 * (hiNum : ℤ) * ((colB.2.2 : ℤ) + (colA.2.2 : ℤ)) * Mz * Mz * Uz * mDz * loDz
  decide (0 < entPart' + gPart + logPart + kPart + lPart + nPart)

/-- **Soundness of `checkCornerInt`**:
When `checkCornerInt` returns `true` with certified lower enclosures `zLoA, zLoB` and `l0, l1, l2`,
the exact real-valued `cornerResidualAtNodes B C a b` is strictly positive! -/
theorem checkCornerInt_sound {B : BandSpec} (hB : BandWellFormed B)
    {U : ℕ} (hU : 0 < U)
    {C : BandRecord} (_hC : RecordWellFormed B.M C)
    {a b : Fin (B.n + 1)} {zLoA zLoB l0 l1 l2 : ℕ}
    (hzA : (zLoA : ℝ) / (U : ℝ) ≤ FranklEntropy.binEnt ((B.nodes a : ℝ) / (B.M : ℝ)))
    (hzB : (zLoB : ℝ) / (U : ℝ) ≤ FranklEntropy.binEnt ((B.nodes b : ℝ) / (B.M : ℝ)))
    (hl0 : -((l0 : ℝ) / (U : ℝ)) ≤ Real.log (((C.s : ℝ) / (B.M : ℝ)) * ((C.a : ℝ) / (B.M : ℝ))))
    (hl1 : -((l1 : ℝ) / (U : ℝ)) ≤ Real.log (((C.s : ℝ) / (B.M : ℝ)) * (1 - (C.a : ℝ) / (B.M : ℝ))))
    (hl2 : -((l2 : ℝ) / (U : ℝ)) ≤ Real.log (1 - (C.s : ℝ) / (B.M : ℝ)))
    (hnodeA : B.nodes a ≤ B.M) (hnodeB : B.nodes b ≤ B.M)
    (hok : checkCornerInt B.M U B.mNum B.mDen B.loNum B.loDen B.hiNum B.hiDen
      (B.nodes a) (B.nodes b) zLoA zLoB (B.cols a) (B.cols b) C.g l0 l1 l2 = true) :
    0 < cornerResidualAtNodes B C a b := by
  unfold checkCornerInt at hok
  simp only [decide_eq_true_eq] at hok
  have hMr : (0 : ℝ) < B.M := by exact_mod_cast hB.1
  have hUr : (0 : ℝ) < U := by exact_mod_cast hU
  have hmDr : (0 : ℝ) < B.mDen := by exact_mod_cast hB.2.2.1
  have hloDr : (0 : ℝ) < B.loDen := by exact_mod_cast hB.2.2.2.1
  have hhiDr : (0 : ℝ) < B.hiDen := by exact_mod_cast hB.2.2.2.2.1
  have hdenom : (0 : ℝ) < 2 * (B.M : ℝ) ^ 3 * (U : ℝ) * (B.mDen : ℝ) * (B.loDen : ℝ) * (B.hiDen : ℝ) := by
    positivity
  -- Cast the strict integer inequality to `ℝ`:
  have hreal_pos : (0 : ℝ) <
      ((5 * (B.M : ℝ) - 2 * ((B.cols b).2.1 : ℝ) + 2 * ((B.cols b).2.2 : ℝ)) * (zLoA : ℝ) +
       (5 * (B.M : ℝ) - 2 * ((B.cols a).2.1 : ℝ) + 2 * ((B.cols a).2.2 : ℝ)) * (zLoB : ℝ)) *
        (B.M : ℝ) * (B.mDen : ℝ) * (B.loDen : ℝ) * (B.hiDen : ℝ) * (B.M : ℝ) +
      2 * ((B.M : ℝ) * (B.M : ℝ) - (B.nodes a : ℝ) * (B.nodes b : ℝ)) * (C.g : ℝ) *
        (U : ℝ) * (B.mDen : ℝ) * (B.loDen : ℝ) * (B.hiDen : ℝ) +
      (-12) * ((B.nodes b : ℝ) * ((B.M : ℝ) - (B.nodes a : ℝ)) * (l0 : ℝ) +
        (B.nodes a : ℝ) * ((B.M : ℝ) - (B.nodes b : ℝ)) * (l1 : ℝ) +
        ((B.M : ℝ) - (B.nodes a : ℝ)) * ((B.M : ℝ) - (B.nodes b : ℝ)) * (l2 : ℝ)) *
        (B.M : ℝ) * (B.mDen : ℝ) * (B.loDen : ℝ) * (B.hiDen : ℝ) +
      (-2) * ((((B.nodes a : ℝ) * (B.mDen : ℝ) - (B.mNum : ℝ) * (B.M : ℝ)) * ((B.cols b).1 : ℝ) +
        ((B.nodes b : ℝ) * (B.mDen : ℝ) - (B.mNum : ℝ) * (B.M : ℝ)) * ((B.cols a).1 : ℝ)) *
        (B.M : ℝ) * (U : ℝ) * (B.loDen : ℝ) * (B.hiDen : ℝ)) +
      2 * (B.loNum : ℝ) * (((B.cols b).2.1 : ℝ) + ((B.cols a).2.1 : ℝ)) *
        (B.M : ℝ) * (B.M : ℝ) * (U : ℝ) * (B.mDen : ℝ) * (B.hiDen : ℝ) +
      (-2) * (B.hiNum : ℝ) * (((B.cols b).2.2 : ℝ) + ((B.cols a).2.2 : ℝ)) *
        (B.M : ℝ) * (B.M : ℝ) * (U : ℝ) * (B.mDen : ℝ) * (B.loDen : ℝ) := by
    exact_mod_cast hok
  -- Divide by `hdenom` and compare term-by-term with `cornerResidualAtNodes B C a b`!
  set r := (B.nodes b : ℝ) / (B.M : ℝ)
  set t := (B.nodes a : ℝ) / (B.M : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (div_le_one hMr).mpr (by exact_mod_cast hnodeB)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hMr).mpr (by exact_mod_cast hnodeA)
  -- Nonnegative coefficients of `binEnt t` and `binEnt r`:
  have hcoefA : 0 ≤ (5 / 2 : ℝ) - ((B.cols b).2.1 : ℝ) / (B.M : ℝ) + ((B.cols b).2.2 : ℝ) / (B.M : ℝ) := by
    have hL : 2 * ((B.cols b).2.1 : ℝ) ≤ 5 * (B.M : ℝ) := by exact_mod_cast hB.2.2.2.2.2.2.2.2.2.1 b
    have hN : (0 : ℝ) ≤ ((B.cols b).2.2 : ℝ) / (B.M : ℝ) := by positivity
    have hL' : ((B.cols b).2.1 : ℝ) / (B.M : ℝ) ≤ 5 / 2 := by
      rw [div_le_iff₀ hMr]; linarith
    linarith
  have hcoefB : 0 ≤ (5 / 2 : ℝ) - ((B.cols a).2.1 : ℝ) / (B.M : ℝ) + ((B.cols a).2.2 : ℝ) / (B.M : ℝ) := by
    have hL : 2 * ((B.cols a).2.1 : ℝ) ≤ 5 * (B.M : ℝ) := by exact_mod_cast hB.2.2.2.2.2.2.2.2.2.1 a
    have hN : (0 : ℝ) ≤ ((B.cols a).2.2 : ℝ) / (B.M : ℝ) := by positivity
    have hL' : ((B.cols a).2.1 : ℝ) / (B.M : ℝ) ≤ 5 / 2 := by
      rw [div_le_iff₀ hMr]; linarith
    linarith
  -- Collect coefficients of `binEnt t` and `binEnt r` in `cornerResidualAtNodes`:
  have hdecomp : cornerResidualAtNodes B C a b =
      ((5 / 2 : ℝ) - ((B.cols b).2.1 : ℝ) / (B.M : ℝ) + ((B.cols b).2.2 : ℝ) / (B.M : ℝ)) * FranklEntropy.binEnt t +
      ((5 / 2 : ℝ) - ((B.cols a).2.1 : ℝ) / (B.M : ℝ) + ((B.cols a).2.2 : ℝ) / (B.M : ℝ)) * FranklEntropy.binEnt r +
      (1 - r * t) * ((C.g : ℝ) / (B.M : ℝ)) +
      6 * (r * (1 - t) * Real.log (((C.s : ℝ) / (B.M : ℝ)) * ((C.a : ℝ) / (B.M : ℝ))) +
           t * (1 - r) * Real.log (((C.s : ℝ) / (B.M : ℝ)) * (1 - (C.a : ℝ) / (B.M : ℝ))) +
           (1 - r) * (1 - t) * Real.log (1 - (C.s : ℝ) / (B.M : ℝ))) -
      ((t - (B.mNum : ℝ) / (B.mDen : ℝ)) * ((B.cols b).1 : ℝ) +
       (r - (B.mNum : ℝ) / (B.mDen : ℝ)) * ((B.cols a).1 : ℝ)) / (B.M : ℝ) +
      ((B.loNum : ℝ) / (B.loDen : ℝ)) * (((B.cols b).2.1 : ℝ) + ((B.cols a).2.1 : ℝ)) / (B.M : ℝ) -
      ((B.hiNum : ℝ) / (B.hiDen : ℝ)) * (((B.cols b).2.2 : ℝ) + ((B.cols a).2.2 : ℝ)) / (B.M : ℝ) := by
    unfold cornerResidualAtNodes colTerm
    dsimp only
    simp only [r, t]
    ring
  have hlower :
      ((5 / 2 : ℝ) - ((B.cols b).2.1 : ℝ) / (B.M : ℝ) + ((B.cols b).2.2 : ℝ) / (B.M : ℝ)) * ((zLoA : ℝ) / (U : ℝ)) +
      ((5 / 2 : ℝ) - ((B.cols a).2.1 : ℝ) / (B.M : ℝ) + ((B.cols a).2.2 : ℝ) / (B.M : ℝ)) * ((zLoB : ℝ) / (U : ℝ)) +
      (1 - r * t) * ((C.g : ℝ) / (B.M : ℝ)) +
      6 * (r * (1 - t) * (-((l0 : ℝ) / (U : ℝ))) +
           t * (1 - r) * (-((l1 : ℝ) / (U : ℝ))) +
           (1 - r) * (1 - t) * (-((l2 : ℝ) / (U : ℝ)))) -
      ((t - (B.mNum : ℝ) / (B.mDen : ℝ)) * ((B.cols b).1 : ℝ) +
       (r - (B.mNum : ℝ) / (B.mDen : ℝ)) * ((B.cols a).1 : ℝ)) / (B.M : ℝ) +
      ((B.loNum : ℝ) / (B.loDen : ℝ)) * (((B.cols b).2.1 : ℝ) + ((B.cols a).2.1 : ℝ)) / (B.M : ℝ) -
      ((B.hiNum : ℝ) / (B.hiDen : ℝ)) * (((B.cols b).2.2 : ℝ) + ((B.cols a).2.2 : ℝ)) / (B.M : ℝ) ≤
      cornerResidualAtNodes B C a b := by
    rw [hdecomp]
    have h1 := mul_le_mul_of_nonneg_left hzA hcoefA
    have h2 := mul_le_mul_of_nonneg_left hzB hcoefB
    have h3 := mul_le_mul_of_nonneg_left hl0 (mul_nonneg hr0 (by linarith : 0 ≤ 1 - t))
    have h4 := mul_le_mul_of_nonneg_left hl1 (mul_nonneg ht0 (by linarith : 0 ≤ 1 - r))
    have h5 := mul_le_mul_of_nonneg_left hl2 (mul_nonneg (by linarith : 0 ≤ 1 - r) (by linarith : 0 ≤ 1 - t))
    linarith
  have hscale :
      ((5 / 2 : ℝ) - ((B.cols b).2.1 : ℝ) / (B.M : ℝ) + ((B.cols b).2.2 : ℝ) / (B.M : ℝ)) * ((zLoA : ℝ) / (U : ℝ)) +
      ((5 / 2 : ℝ) - ((B.cols a).2.1 : ℝ) / (B.M : ℝ) + ((B.cols a).2.2 : ℝ) / (B.M : ℝ)) * ((zLoB : ℝ) / (U : ℝ)) +
      (1 - r * t) * ((C.g : ℝ) / (B.M : ℝ)) +
      6 * (r * (1 - t) * (-((l0 : ℝ) / (U : ℝ))) +
           t * (1 - r) * (-((l1 : ℝ) / (U : ℝ))) +
           (1 - r) * (1 - t) * (-((l2 : ℝ) / (U : ℝ)))) -
      ((t - (B.mNum : ℝ) / (B.mDen : ℝ)) * ((B.cols b).1 : ℝ) +
       (r - (B.mNum : ℝ) / (B.mDen : ℝ)) * ((B.cols a).1 : ℝ)) / (B.M : ℝ) +
      ((B.loNum : ℝ) / (B.loDen : ℝ)) * (((B.cols b).2.1 : ℝ) + ((B.cols a).2.1 : ℝ)) / (B.M : ℝ) -
      ((B.hiNum : ℝ) / (B.hiDen : ℝ)) * (((B.cols b).2.2 : ℝ) + ((B.cols a).2.2 : ℝ)) / (B.M : ℝ) =
      (((5 * (B.M : ℝ) - 2 * ((B.cols b).2.1 : ℝ) + 2 * ((B.cols b).2.2 : ℝ)) * (zLoA : ℝ) +
        (5 * (B.M : ℝ) - 2 * ((B.cols a).2.1 : ℝ) + 2 * ((B.cols a).2.2 : ℝ)) * (zLoB : ℝ)) *
          (B.M : ℝ) * (B.mDen : ℝ) * (B.loDen : ℝ) * (B.hiDen : ℝ) * (B.M : ℝ) +
       2 * ((B.M : ℝ) * (B.M : ℝ) - (B.nodes a : ℝ) * (B.nodes b : ℝ)) * (C.g : ℝ) *
          (U : ℝ) * (B.mDen : ℝ) * (B.loDen : ℝ) * (B.hiDen : ℝ) +
       (-12) * ((B.nodes b : ℝ) * ((B.M : ℝ) - (B.nodes a : ℝ)) * (l0 : ℝ) +
          (B.nodes a : ℝ) * ((B.M : ℝ) - (B.nodes b : ℝ)) * (l1 : ℝ) +
          ((B.M : ℝ) - (B.nodes a : ℝ)) * ((B.M : ℝ) - (B.nodes b : ℝ)) * (l2 : ℝ)) *
          (B.M : ℝ) * (B.mDen : ℝ) * (B.loDen : ℝ) * (B.hiDen : ℝ) +
       (-2) * ((((B.nodes a : ℝ) * (B.mDen : ℝ) - (B.mNum : ℝ) * (B.M : ℝ)) * ((B.cols b).1 : ℝ) +
          ((B.nodes b : ℝ) * (B.mDen : ℝ) - (B.mNum : ℝ) * (B.M : ℝ)) * ((B.cols a).1 : ℝ)) *
          (B.M : ℝ) * (U : ℝ) * (B.loDen : ℝ) * (B.hiDen : ℝ)) +
       2 * (B.loNum : ℝ) * (((B.cols b).2.1 : ℝ) + ((B.cols a).2.1 : ℝ)) *
          (B.M : ℝ) * (B.M : ℝ) * (U : ℝ) * (B.mDen : ℝ) * (B.hiDen : ℝ) +
       (-2) * (B.hiNum : ℝ) * (((B.cols b).2.2 : ℝ) + ((B.cols a).2.2 : ℝ)) *
          (B.M : ℝ) * (B.M : ℝ) * (U : ℝ) * (B.mDen : ℝ) * (B.loDen : ℝ)) /
      (2 * (B.M : ℝ) ^ 3 * (U : ℝ) * (B.mDen : ℝ) * (B.loDen : ℝ) * (B.hiDen : ℝ)) := by
    simp only [r, t]
    field_simp [hMr.ne', hUr.ne', hmDr.ne', hloDr.ne', hhiDr.ne']
    ring
  have hpos : 0 < _ / (2 * (B.M : ℝ) ^ 3 * (U : ℝ) * (B.mDen : ℝ) * (B.loDen : ℝ) * (B.hiDen : ℝ)) :=
    div_pos hreal_pos hdenom
  linarith

/-! ### Section 5: Band-Level Boolean Checkers & Soundness Bridges -/

/-- Helper: check predicate `p` for all `i : ℕ` with `i < m` via simple structural recursion. -/
def allBelow : (m : ℕ) → (∀ i : ℕ, i < m → Bool) → Bool
  | 0, _ => true
  | m + 1, p => p m (Nat.lt_succ_self m) && allBelow m (fun i hi => p i (Nat.lt_succ_of_lt hi))

theorem allBelow_sound : ∀ (m : ℕ) (p : ∀ i : ℕ, i < m → Bool),
    allBelow m p = true → ∀ (i : ℕ) (hi : i < m), p i hi = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, p, h, i, hi => by
    unfold allBelow at h
    simp only [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact allBelow_sound m (fun j hj => p j (Nat.lt_succ_of_lt hj)) h.2 i hlt
    · exact h.1

/-- Pure Boolean checker for `BandWellFormed B`. -/
def checkBandWellFormed (B : BandSpec) : Bool :=
  (0 < B.M) && (B.M % 2 == 0) && (0 < B.mDen) && (0 < B.loDen) && (0 < B.hiDen) &&
  (0 < B.n) &&
  (B.nodes 0 == 0) && (B.nodes (Fin.last B.n) == B.M) &&
  allBelow B.n (fun i hi => decide (B.nodes ⟨i, Nat.lt_succ_of_lt hi⟩ < B.nodes ⟨i + 1, Nat.succ_lt_succ hi⟩)) &&
  allBelow (B.n + 1) (fun i hi => decide (2 * (B.cols ⟨i, hi⟩).2.1 ≤ 5 * B.M)) &&
  allBelow B.recCount (fun r hr => checkRecordWellFormed B.M (B.recs ⟨r, hr⟩))

theorem checkBandWellFormed_sound {B : BandSpec} (h : checkBandWellFormed B = true) :
    BandWellFormed B := by
  unfold checkBandWellFormed at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, h2M⟩, hmD⟩, hloD⟩, hhiD⟩, hn⟩, h0⟩, hlast⟩, hmono⟩, hcol⟩, hrec⟩
  refine ⟨hM, Nat.dvd_of_mod_eq_zero h2M, hmD, hloD, hhiD, hn, h0, hlast, ?_, ?_, ?_⟩
  · intro i
    have hi := allBelow_sound B.n _ hmono i.val i.isLt
    simp only [decide_eq_true_eq] at hi
    exact hi
  · intro i
    have hi := allBelow_sound (B.n + 1) _ hcol i.val i.isLt
    simp only [decide_eq_true_eq] at hi
    exact hi
  · intro r
    exact checkRecordWellFormed_sound (allBelow_sound B.recCount _ hrec r.val r.isLt)

/-- Node bound `B.nodes a ≤ B.M` directly from `BandWellFormed B`. -/
private lemma nodes_le_M_wf {B : BandSpec} (hB : BandWellFormed B) (a : Fin (B.n + 1)) :
    B.nodes a ≤ B.M := by
  have hmono : StrictMono B.nodes := Fin.strictMono_iff_lt_succ.mpr hB.2.2.2.2.2.2.2.2.1
  have hle : a ≤ Fin.last B.n := Fin.le_last a
  rw [← hB.2.2.2.2.2.2.2.1]
  exact hmono.monotone hle

/-- Check certified lower bounds `zLo a / U ≤ binEnt (nodes a / M)` for ALL nodes in band `B`. -/
def checkAllNodeEnts (B : BandSpec) (U prec : ℕ) (zLo : Fin (B.n + 1) → ℕ) : Bool :=
  (0 < U) && allBelow (B.n + 1) (fun a ha => checkNodeEntLo B.M U prec (B.nodes ⟨a, ha⟩) (zLo ⟨a, ha⟩))

theorem checkAllNodeEnts_sound {B : BandSpec} (hB : BandWellFormed B) {U prec : ℕ}
    {zLo : Fin (B.n + 1) → ℕ} (h : checkAllNodeEnts B U prec zLo = true) :
    0 < U ∧ ∀ a : Fin (B.n + 1),
      (zLo a : ℝ) / (U : ℝ) ≤ FranklEntropy.binEnt ((B.nodes a : ℝ) / (B.M : ℝ)) := by
  unfold checkAllNodeEnts at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun a => ?_⟩
  exact checkNodeEntLo_sound hB.1 h.1 (nodes_le_M_wf hB a)
    (allBelow_sound (B.n + 1) _ h.2 a.val a.isLt)

/-- Check all 3 certified log lower bounds for one record `C` at scale `M`, `U`, `prec`! -/
def checkRecLogs (M U prec : ℕ) (C : BandRecord) (l : ℕ × ℕ × ℕ) : Bool :=
  checkLogNegHi U prec (C.s * C.a) (M * M) l.1 &&
  checkLogNegHi U prec (C.s * (M - C.a)) (M * M) l.2.1 &&
  checkLogNegHi U prec (M - C.s) M l.2.2

/-- Soundness bridge: converts `checkRecLogs` directly into the exact 3 `Real.log` hypotheses of `checkCornerInt_sound`! -/
theorem checkRecLogs_sound {M U prec : ℕ} (hM : 0 < M) {C : BandRecord} (hC : RecordWellFormed M C)
    {l : ℕ × ℕ × ℕ} (h : checkRecLogs M U prec C l = true) :
    -((l.1 : ℝ) / (U : ℝ)) ≤ Real.log (((C.s : ℝ) / (M : ℝ)) * ((C.a : ℝ) / (M : ℝ))) ∧
    -((l.2.1 : ℝ) / (U : ℝ)) ≤ Real.log (((C.s : ℝ) / (M : ℝ)) * (1 - (C.a : ℝ) / (M : ℝ))) ∧
    -((l.2.2 : ℝ) / (U : ℝ)) ≤ Real.log (1 - (C.s : ℝ) / (M : ℝ)) := by
  unfold checkRecLogs at h
  simp only [Bool.and_eq_true] at h
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hl0 := checkLogNegHi_sound h.1.1
  have hl1 := checkLogNegHi_sound h.1.2
  have hl2 := checkLogNegHi_sound h.2
  have heq0 : ((C.s * C.a : ℕ) : ℝ) / ((M * M : ℕ) : ℝ) = ((C.s : ℝ) / (M : ℝ)) * ((C.a : ℝ) / (M : ℝ)) := by
    push_cast; field_simp [hMr.ne']
  have heq1 : ((C.s * (M - C.a) : ℕ) : ℝ) / ((M * M : ℕ) : ℝ) =
      ((C.s : ℝ) / (M : ℝ)) * (1 - (C.a : ℝ) / (M : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_sub hC.2.2.2.1.le, Nat.cast_mul]
    field_simp [hMr.ne']
  have heq2 : ((M - C.s : ℕ) : ℝ) / (M : ℝ) = 1 - (C.s : ℝ) / (M : ℝ) := by
    rw [Nat.cast_sub hC.2.1.le]
    field_simp [hMr.ne']
  rw [heq0] at hl0
  rw [heq1] at hl1
  rw [heq2] at hl2
  exact ⟨hl0, hl1, hl2⟩

/-- Check all 3 certified log lower bounds for EVERY record `r : Fin B.recCount` in band `B`. -/
def checkAllRecLogs (B : BandSpec) (U prec : ℕ) (recLogs : Fin B.recCount → ℕ × ℕ × ℕ) : Bool :=
  allBelow B.recCount (fun r hr => checkRecLogs B.M U prec (B.recs ⟨r, hr⟩) (recLogs ⟨r, hr⟩))

theorem checkAllRecLogs_sound {B : BandSpec} (hB : BandWellFormed B) {U prec : ℕ}
    {recLogs : Fin B.recCount → ℕ × ℕ × ℕ} (h : checkAllRecLogs B U prec recLogs = true) :
    ∀ r : Fin B.recCount,
      -(((recLogs r).1 : ℝ) / (U : ℝ)) ≤ Real.log ((((B.recs r).s : ℝ) / (B.M : ℝ)) * (((B.recs r).a : ℝ) / (B.M : ℝ))) ∧
      -(((recLogs r).2.1 : ℝ) / (U : ℝ)) ≤ Real.log ((((B.recs r).s : ℝ) / (B.M : ℝ)) * (1 - ((B.recs r).a : ℝ) / (B.M : ℝ))) ∧
      -(((recLogs r).2.2 : ℝ) / (U : ℝ)) ≤ Real.log (1 - ((B.recs r).s : ℝ) / (B.M : ℝ)) := fun r =>
  checkRecLogs_sound hB.1 (hB.2.2.2.2.2.2.2.2.2.2 r)
    (allBelow_sound B.recCount _ h r.val r.isLt)

/-- Check all 4 corners of grid rectangle `(i, j)` using pure signed-integer `checkCornerInt`. -/
def checkRectCorners (B : BandSpec) (U : ℕ) (zLo : Fin (B.n + 1) → ℕ)
    (recLogs : Fin B.recCount → ℕ × ℕ × ℕ) (i j : Fin B.n) : Bool :=
  let rIdx := B.rectRec i j
  let gRec := (B.recs rIdx).g
  let l := recLogs rIdx
  let i0 := i.castSucc
  let i1 := i.succ
  let j0 := j.castSucc
  let j1 := j.succ
  checkCornerInt B.M U B.mNum B.mDen B.loNum B.loDen B.hiNum B.hiDen
    (B.nodes i0) (B.nodes j0) (zLo i0) (zLo j0) (B.cols i0) (B.cols j0) gRec l.1 l.2.1 l.2.2 &&
  checkCornerInt B.M U B.mNum B.mDen B.loNum B.loDen B.hiNum B.hiDen
    (B.nodes i0) (B.nodes j1) (zLo i0) (zLo j1) (B.cols i0) (B.cols j1) gRec l.1 l.2.1 l.2.2 &&
  checkCornerInt B.M U B.mNum B.mDen B.loNum B.loDen B.hiNum B.hiDen
    (B.nodes i1) (B.nodes j0) (zLo i1) (zLo j0) (B.cols i1) (B.cols j0) gRec l.1 l.2.1 l.2.2 &&
  checkCornerInt B.M U B.mNum B.mDen B.loNum B.loDen B.hiNum B.hiDen
    (B.nodes i1) (B.nodes j1) (zLo i1) (zLo j1) (B.cols i1) (B.cols j1) gRec l.1 l.2.1 l.2.2

/-- Structural predicate: all rectangles `(i, j)` with `iStart ≤ i < iStop` and `i ≤ j < B.n` have
strictly positive residual at all 4 corners! -/
def CornerRowsValid (B : BandSpec) (iStart iStop : ℕ) : Prop :=
  ∀ (i j : Fin B.n), iStart ≤ i.val → i.val < iStop → i ≤ j →
    0 < cornerResidualAtNodes B (B.recs (B.rectRec i j)) i.castSucc j.castSucc ∧
    0 < cornerResidualAtNodes B (B.recs (B.rectRec i j)) i.castSucc j.succ ∧
    0 < cornerResidualAtNodes B (B.recs (B.rectRec i j)) i.succ j.castSucc ∧
    0 < cornerResidualAtNodes B (B.recs (B.rectRec i j)) i.succ j.succ

/-- Check all rectangles `(i, j)` with `i ≤ j < B.n` for a single row `i`, stepping `count` times from `j`. -/
def checkCornerRowLoop (B : BandSpec) (U : ℕ) (zLo : Fin (B.n + 1) → ℕ)
    (recLogs : Fin B.recCount → ℕ × ℕ × ℕ) (i : Fin B.n) : (j count : ℕ) → Bool
  | _, 0 => true
  | j, count + 1 =>
    if hj : j < B.n then
      checkRectCorners B U zLo recLogs i ⟨j, hj⟩ &&
      checkCornerRowLoop B U zLo recLogs i (j + 1) count
    else false

/-- Check rows `iStart .. iStart + rowCount - 1` of band `B`'s corner matrix. -/
def checkCornerRows (B : BandSpec) (U : ℕ) (zLo : Fin (B.n + 1) → ℕ)
    (recLogs : Fin B.recCount → ℕ × ℕ × ℕ) : (iStart rowCount : ℕ) → Bool
  | _, 0 => true
  | iStart, rowCount + 1 =>
    if hi : iStart < B.n then
      checkCornerRowLoop B U zLo recLogs ⟨iStart, hi⟩ iStart (B.n - iStart) &&
      checkCornerRows B U zLo recLogs (iStart + 1) rowCount
    else false

private lemma checkCornerRowLoop_sound {B : BandSpec} (hB : BandWellFormed B) {U : ℕ} (hU : 0 < U)
    {zLo : Fin (B.n + 1) → ℕ} {recLogs : Fin B.recCount → ℕ × ℕ × ℕ}
    (hz : ∀ a : Fin (B.n + 1), (zLo a : ℝ) / (U : ℝ) ≤ FranklEntropy.binEnt ((B.nodes a : ℝ) / (B.M : ℝ)))
    (hl : ∀ r : Fin B.recCount,
      -(((recLogs r).1 : ℝ) / (U : ℝ)) ≤ Real.log ((((B.recs r).s : ℝ) / (B.M : ℝ)) * (((B.recs r).a : ℝ) / (B.M : ℝ))) ∧
      -(((recLogs r).2.1 : ℝ) / (U : ℝ)) ≤ Real.log ((((B.recs r).s : ℝ) / (B.M : ℝ)) * (1 - ((B.recs r).a : ℝ) / (B.M : ℝ))) ∧
      -(((recLogs r).2.2 : ℝ) / (U : ℝ)) ≤ Real.log (1 - ((B.recs r).s : ℝ) / (B.M : ℝ)))
    (i : Fin B.n) :
    ∀ (j0 count : ℕ), checkCornerRowLoop B U zLo recLogs i j0 count = true →
      ∀ (j : Fin B.n), j0 ≤ j.val → j.val < j0 + count →
        0 < cornerResidualAtNodes B (B.recs (B.rectRec i j)) i.castSucc j.castSucc ∧
        0 < cornerResidualAtNodes B (B.recs (B.rectRec i j)) i.castSucc j.succ ∧
        0 < cornerResidualAtNodes B (B.recs (B.rectRec i j)) i.succ j.castSucc ∧
        0 < cornerResidualAtNodes B (B.recs (B.rectRec i j)) i.succ j.succ
  | _, 0, _, _, hge, hlt => by omega
  | j0, count + 1, hok, j, hge, hlt => by
    unfold checkCornerRowLoop at hok
    by_cases hj0 : j0 < B.n
    · simp only [hj0, ↓reduceDIte, Bool.and_eq_true] at hok
      rcases eq_or_lt_of_le hge with hEq | hgt
      · have hj_eq : j = ⟨j0, hj0⟩ := Fin.ext hEq.symm
        subst hj_eq
        have hrc := hok.1
        unfold checkRectCorners at hrc
        simp only [Bool.and_eq_true] at hrc
        set rIdx := B.rectRec i ⟨j0, hj0⟩
        have hC := hB.2.2.2.2.2.2.2.2.2.2 rIdx
        have hlr := hl rIdx
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact checkCornerInt_sound hB hU hC (hz _) (hz _) hlr.1 hlr.2.1 hlr.2.2
            (nodes_le_M_wf hB _) (nodes_le_M_wf hB _) hrc.1.1.1
        · exact checkCornerInt_sound hB hU hC (hz _) (hz _) hlr.1 hlr.2.1 hlr.2.2
            (nodes_le_M_wf hB _) (nodes_le_M_wf hB _) hrc.1.1.2
        · exact checkCornerInt_sound hB hU hC (hz _) (hz _) hlr.1 hlr.2.1 hlr.2.2
            (nodes_le_M_wf hB _) (nodes_le_M_wf hB _) hrc.1.2
        · exact checkCornerInt_sound hB hU hC (hz _) (hz _) hlr.1 hlr.2.1 hlr.2.2
            (nodes_le_M_wf hB _) (nodes_le_M_wf hB _) hrc.2
      · exact checkCornerRowLoop_sound hB hU hz hl i (j0 + 1) count hok.2 j hgt (by omega)
    · simp [hj0] at hok

/-- Soundness of `checkCornerRows`: proves `CornerRowsValid B iStart (iStart + rowCount)`! -/
theorem checkCornerRows_sound {B : BandSpec} (hB : BandWellFormed B) {U : ℕ} (hU : 0 < U)
    {zLo : Fin (B.n + 1) → ℕ} {recLogs : Fin B.recCount → ℕ × ℕ × ℕ}
    (hz : ∀ a : Fin (B.n + 1), (zLo a : ℝ) / (U : ℝ) ≤ FranklEntropy.binEnt ((B.nodes a : ℝ) / (B.M : ℝ)))
    (hl : ∀ r : Fin B.recCount,
      -(((recLogs r).1 : ℝ) / (U : ℝ)) ≤ Real.log ((((B.recs r).s : ℝ) / (B.M : ℝ)) * (((B.recs r).a : ℝ) / (B.M : ℝ))) ∧
      -(((recLogs r).2.1 : ℝ) / (U : ℝ)) ≤ Real.log ((((B.recs r).s : ℝ) / (B.M : ℝ)) * (1 - ((B.recs r).a : ℝ) / (B.M : ℝ))) ∧
      -(((recLogs r).2.2 : ℝ) / (U : ℝ)) ≤ Real.log (1 - ((B.recs r).s : ℝ) / (B.M : ℝ))) :
    ∀ (iStart rowCount : ℕ), checkCornerRows B U zLo recLogs iStart rowCount = true →
      CornerRowsValid B iStart (iStart + rowCount)
  | _, 0, _ => fun _ _ hge hlt _ => by omega
  | iStart, rowCount + 1, hok => by
    unfold checkCornerRows at hok
    by_cases hi : iStart < B.n
    · simp only [hi, ↓reduceDIte, Bool.and_eq_true] at hok
      have hrow := checkCornerRowLoop_sound hB hU hz hl ⟨iStart, hi⟩ iStart (B.n - iStart) hok.1
      have hrest := checkCornerRows_sound hB hU hz hl (iStart + 1) rowCount hok.2
      intro i j hge hlt hij
      rcases eq_or_lt_of_le hge with hEq | hgt
      · have hi_eq : i = ⟨iStart, hi⟩ := Fin.ext hEq.symm
        subst hi_eq
        exact hrow j hij (by have := j.isLt; omega)
      · exact hrest i j hgt (by omega) hij
    · simp [hi] at hok

lemma cornerRowsValid_append {B : BandSpec} {a b c : ℕ}
    (h1 : CornerRowsValid B a b) (h2 : CornerRowsValid B b c) :
    CornerRowsValid B a c := by
  intro i j ha hc hij
  by_cases hib : i.val < b
  · exact h1 i j ha hib hij
  · exact h2 i j (by omega) hc hij

lemma bandCornersValid_of_rows {B : BandSpec} (h : CornerRowsValid B 0 B.n) :
    BandCornersValid B :=
  fun i j hij => h i j (Nat.zero_le _) i.isLt hij

end YZCertCheck

end
