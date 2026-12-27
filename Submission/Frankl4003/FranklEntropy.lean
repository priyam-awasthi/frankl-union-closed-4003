module
-- Adapted from lukeivers/frankl-union-closed-4002-lean4 @ 5a66e6cc (Apache-2.0): imports renamed to Submission.Frankl4003.*.

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

/-
Frankl's Union-Closed Sets Conjecture — Lean 4.36.0 Certification Library
Layer 1: `FranklEntropy.lean`
Self-contained finite Shannon entropy toolkit, Gibbs variational / cross-fibre union transport
inequality, generalized 2-copy / 2-distribution / k-copy union-closed master reduction theorems,
and a complete end-to-end kernel-verified proof of the Gilmer–Sawin–AHS–Chase–Lovett–Pebody–Boppana
`(3 - √5)/2` lower bound for Frankl's Union-Closed Sets Conjecture.
Zero `sorry`, zero `native_decide`, zero calculus/derivative imports, standard axioms only.
-/

@[expose] public section

open Finset BigOperators

namespace FranklEntropy

/-! ### Section 1: Union-Closed Set Families -/

/-- A finite family `F` of finite sets is **union-closed** if `A ∪ B ∈ F` for all `A, B ∈ F`. -/
def IsUnionClosed {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- A family `F` contains at least one nonempty set. -/
def HasNonemptySet {α : Type*} (F : Finset (Finset α)) : Prop :=
  ∃ S ∈ F, S.Nonempty

/-- The frequency (uniform probability) of an element `x` in a finite family `F`. -/
noncomputable def elementFreq {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (x : α) : ℝ :=
  ((F.filter (fun S => x ∈ S)).card : ℝ) / (F.card : ℝ)

lemma card_pos_of_hasNonemptySet {α : Type*} {F : Finset (Finset α)} (hne : HasNonemptySet F) :
    0 < F.card := by
  obtain ⟨S, hSF, _⟩ := hne
  exact Finset.card_pos.mpr ⟨S, hSF⟩

lemma elementFreq_nonneg {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (x : α) :
    0 ≤ elementFreq F x := by
  unfold elementFreq
  positivity

lemma elementFreq_le_one {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (x : α) :
    elementFreq F x ≤ 1 := by
  unfold elementFreq
  rcases Nat.eq_zero_or_pos F.card with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast Finset.card_filter_le F (fun S => x ∈ S)

/-! ### Section 2: Self-Contained Finite Shannon Entropy & Gibbs Variational Toolkit -/

/-- The single-term Shannon entropy function `-p * log p` (with `0 * log 0 = 0`, in nats). -/
noncomputable def entTerm (p : ℝ) : ℝ :=
  if p = 0 then 0 else -p * Real.log p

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

/-- Binary Shannon entropy `h(p) = -p log p - (1 - p) log (1 - p)` (in nats). -/
noncomputable def binEnt (p : ℝ) : ℝ :=
  entTerm p + entTerm (1 - p)

lemma binEnt_zero : binEnt 0 = 0 := by simp [binEnt, entTerm_zero, entTerm_one]

lemma binEnt_one : binEnt 1 = 0 := by simp [binEnt, entTerm_zero, entTerm_one]

lemma binEnt_symm (p : ℝ) : binEnt (1 - p) = binEnt p := by
  unfold binEnt
  ring_nf

lemma binEnt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEnt p :=
  add_nonneg (entTerm_nonneg hp0 hp1) (entTerm_nonneg (by linarith) (by linarith))

lemma binEnt_eq_of_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binEnt p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  unfold binEnt
  rw [entTerm_eq_of_pos hp0, entTerm_eq_of_pos (by linarith)]
  ring

/-- Nonnegative weights on `s` summing to one. Values outside `s` are unrestricted. -/
def IsProbDist {ι : Type*} (s : Finset ι) (w : ι → ℝ) : Prop :=
  (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1

/-- Finite Shannon entropy `H(w) = ∑_{i ∈ s} entTerm (w i)` (in nats). -/
noncomputable def entropy {ι : Type*} (s : Finset ι) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ s, entTerm (w i)

lemma entropy_nonneg {ι : Type*} {s : Finset ι} {w : ι → ℝ} (hw : IsProbDist s w) :
    0 ≤ entropy s w := by
  apply Finset.sum_nonneg
  intro i hi
  have hle : w i ≤ 1 := by
    rw [← hw.2]
    exact Finset.single_le_sum hw.1 hi
  exact entTerm_nonneg (hw.1 i hi) hle

lemma entropy_congr {ι : Type*} {s : Finset ι} {w₁ w₂ : ι → ℝ}
    (h : ∀ i ∈ s, w₁ i = w₂ i) : entropy s w₁ = entropy s w₂ :=
  Finset.sum_congr rfl (fun i hi => by rw [h i hi])

/-- **Gibbs' Inequality (`KL(w ‖ q) ≥ 0`)**:
For any distribution `w` on `s` and sub-probability `q` (`q ≥ 0`, `∑ q ≤ 1`) covering `supp w`,
`H(w) ≤ ∑_{i ∈ s} (if w i = 0 then 0 else -w i * log (q i))`. -/
theorem gibbs_ineq {ι : Type*} (s : Finset ι) (w q : ι → ℝ)
    (hw : IsProbDist s w) (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq_sum : ∑ i ∈ s, q i ≤ 1)
    (habs : ∀ i ∈ s, 0 < w i → 0 < q i) :
    entropy s w ≤ ∑ i ∈ s, (if w i = 0 then 0 else -w i * Real.log (q i)) := by
  have hdiff : ∑ i ∈ s, (entTerm (w i) - (if w i = 0 then 0 else -w i * Real.log (q i))) ≤ 0 := by
    calc
      ∑ i ∈ s, (entTerm (w i) - (if w i = 0 then 0 else -w i * Real.log (q i)))
          ≤ ∑ i ∈ s, (q i - w i) := by
            apply Finset.sum_le_sum
            intro i hi
            by_cases hwi : w i = 0
            · simp [entTerm, hwi, hq0 i hi]
            · have hwpos : 0 < w i := lt_of_le_of_ne (hw.1 i hi) (Ne.symm hwi)
              have hqpos : 0 < q i := habs i hi hwpos
              simp only [entTerm, hwi, ↓reduceIte]
              have hrew : -w i * Real.log (w i) - -w i * Real.log (q i) =
                  w i * Real.log (q i / w i) := by
                rw [Real.log_div hqpos.ne' hwpos.ne']
                ring
              rw [hrew]
              have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hwpos)
              have hmul := mul_le_mul_of_nonneg_left hlog hwpos.le
              have hsimp : w i * (q i / w i - 1) = q i - w i := by
                field_simp [hwpos.ne']
              linarith
      _ = ∑ i ∈ s, q i - ∑ i ∈ s, w i := Finset.sum_sub_distrib _ _
      _ ≤ 0 := by linarith [hw.2, hq_sum]
  rw [Finset.sum_sub_distrib] at hdiff
  unfold entropy
  linarith

/-- **Maximum Entropy Bound**: `H(w) ≤ log |s|` for any probability distribution `w` on `s`. -/
theorem entropy_le_log_card {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : IsProbDist s w) :
    entropy s w ≤ Real.log (s.card : ℝ) := by
  rcases Finset.eq_empty_or_nonempty s with rfl | hne
  · simp [IsProbDist] at hw
  · have hcard : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hne
    have hgibbs := gibbs_ineq s w (fun _ => (s.card : ℝ)⁻¹) hw
      (fun _ _ => inv_nonneg.mpr hcard.le)
      (by simp [hcard.ne'])
      (fun _ _ _ => inv_pos.mpr hcard)
    have hrhs : ∑ i ∈ s, (if w i = 0 then 0 else -w i * Real.log (s.card : ℝ)⁻¹) =
        Real.log (s.card : ℝ) := by
      have hterm : ∀ i ∈ s,
          (if w i = 0 then 0 else -w i * Real.log (s.card : ℝ)⁻¹) =
          w i * Real.log (s.card : ℝ) := by
        intro i _
        by_cases h0 : w i = 0
        · simp [h0]
        · simp [h0, Real.log_inv]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hw.2, one_mul]
    linarith

/-- Uniform distribution on a nonempty `Finset s` has entropy exactly `log |s|`. -/
theorem entropy_uniform {ι : Type*} (s : Finset ι) (hne : s.Nonempty) :
    entropy s (fun _ => (s.card : ℝ)⁻¹) = Real.log (s.card : ℝ) := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hne
  unfold entropy
  have hterm : ∀ i ∈ s, entTerm ((s.card : ℝ)⁻¹) = (s.card : ℝ)⁻¹ * Real.log (s.card : ℝ) := by
    intro i _
    rw [entTerm_eq_of_pos (inv_pos.mpr hcard), Real.log_inv]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard.ne']

/-- Uniform distribution satisfies `IsProbDist`. -/
lemma isProbDist_uniform {ι : Type*} (s : Finset ι) (hne : s.Nonempty) :
    IsProbDist s (fun _ => (s.card : ℝ)⁻¹) := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hne
  exact ⟨fun _ _ => inv_nonneg.mpr hcard.le, by simp [hcard.ne']⟩

/-- **Gibbs Variational Inequality (Blueprint §2)**:
For any probability distribution `ρ` on `s` and nonnegative weights `m : ι → ℝ` with total
`M = ∑ m > 0` and `m z > 0` wherever `ρ z > 0`:
`H(ρ) + ∑_{z ∈ s} ρ z * log (m z) ≤ log (∑_{z ∈ s} m z)`. -/
theorem gibbs_variational {ι : Type*} (s : Finset ι) (ρ m : ι → ℝ)
    (hρ : IsProbDist s ρ) (hm0 : ∀ z ∈ s, 0 ≤ m z) (hM : 0 < ∑ z ∈ s, m z)
    (hsupp : ∀ z ∈ s, 0 < ρ z → 0 < m z) :
    entropy s ρ + ∑ z ∈ s, ρ z * Real.log (m z) ≤ Real.log (∑ z ∈ s, m z) := by
  set M := ∑ z ∈ s, m z with hM_def
  let q : ι → ℝ := fun z => m z / M
  have hq0 : ∀ z ∈ s, 0 ≤ q z := fun z hz => div_nonneg (hm0 z hz) hM.le
  have hq_sum : ∑ z ∈ s, q z ≤ 1 := by
    have : ∑ z ∈ s, m z / M = (∑ z ∈ s, m z) / M := (Finset.sum_div s m M).symm
    rw [show (∑ z ∈ s, q z) = (∑ z ∈ s, m z) / M from this, ← hM_def, div_self hM.ne']
  have habs : ∀ z ∈ s, 0 < ρ z → 0 < q z := fun z hz hρz => div_pos (hsupp z hz hρz) hM
  have hg := gibbs_ineq s ρ q hρ hq0 hq_sum habs
  have hrhs : ∑ z ∈ s, (if ρ z = 0 then 0 else -ρ z * Real.log (q z)) =
      Real.log M - ∑ z ∈ s, ρ z * Real.log (m z) := by
    have hterm : ∀ z ∈ s,
        (if ρ z = 0 then 0 else -ρ z * Real.log (q z)) =
        ρ z * Real.log M - ρ z * Real.log (m z) := by
      intro z hz
      by_cases h0 : ρ z = 0
      · simp [h0]
      · have hρpos : 0 < ρ z := lt_of_le_of_ne (hρ.1 z hz) (Ne.symm h0)
        have hmpos : 0 < m z := hsupp z hz hρpos
        simp only [h0, ↓reduceIte, q, Real.log_div hmpos.ne' hM.ne']
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hρ.2, one_mul]
  linarith

/-- Equality case of Gibbs variational for the normalized fibre-size tilt `π u = m u / ∑ m`. -/
theorem gibbs_variational_eq_tilt {ι : Type*} (s : Finset ι) (m : ι → ℝ)
    (hm0 : ∀ u ∈ s, 0 ≤ m u) (hM : 0 < ∑ u ∈ s, m u) :
    let M := ∑ u ∈ s, m u
    let π := fun u => m u / M
    entropy s π + ∑ u ∈ s, π u * Real.log (m u) = Real.log M := by
  intro M π
  unfold entropy
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ u ∈ s, entTerm (π u) + π u * Real.log (m u) = π u * Real.log M := by
    intro u hu
    by_cases h0 : m u = 0
    · simp [π, h0, entTerm_zero]
    · have hmpos : 0 < m u := lt_of_le_of_ne (hm0 u hu) (Ne.symm h0)
      have hπpos : 0 < π u := div_pos hmpos hM
      rw [entTerm_eq_of_pos hπpos]
      change -(m u / M) * Real.log (m u / M) + m u / M * Real.log (m u) = m u / M * Real.log M
      rw [Real.log_div hmpos.ne' hM.ne']
      ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hsum : ∑ u ∈ s, π u = 1 := by
    change ∑ u ∈ s, m u / M = 1
    rw [← Finset.sum_div, div_self hM.ne']
  rw [hsum, one_mul]

/-! ### Section 3: Pushforward, Joint, Conditional Entropy, Chain Rule & Conditioning -/

/-- Pushforward mass of a distribution `w` on `s` through a map `f : α → β`. -/
def pushforward {α β : Type*} [DecidableEq β] (s : Finset α) (w : α → ℝ) (f : α → β) (b : β) : ℝ :=
  ∑ a ∈ s.filter (fun x => f x = b), w a

lemma pushforward_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {w : α → ℝ}
    (hw : ∀ a ∈ s, 0 ≤ w a) (f : α → β) (b : β) :
    0 ≤ pushforward s w f b :=
  Finset.sum_nonneg (fun a ha => hw a (Finset.mem_filter.mp ha).1)

/-- Summing a weighted function over a pushforward equals summing over the original support. -/
lemma sum_pushforward_mul {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (w : α → ℝ) (f : α → β) (g : β → ℝ)
    (hmaps : ∀ a ∈ s, w a ≠ 0 → f a ∈ t) :
    ∑ b ∈ t, pushforward s w f b * g b = ∑ a ∈ s, w a * g (f a) := by
  unfold pushforward
  calc
    ∑ b ∈ t, (∑ a ∈ s.filter (fun x => f x = b), w a) * g b
        = ∑ b ∈ t, ∑ a ∈ s, if f a = b then w a * g b else 0 := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.sum_mul, Finset.sum_filter]
    _ = ∑ a ∈ s, ∑ b ∈ t, if f a = b then w a * g b else 0 := Finset.sum_comm
    _ = ∑ a ∈ s, w a * g (f a) := by
          apply Finset.sum_congr rfl
          intro a ha
          by_cases hwa : w a = 0
          · simp [hwa]
          · have hmem : f a ∈ t := hmaps a ha hwa
            rw [Finset.sum_ite_eq t (f a) (fun b => w a * g b), ite_eq_left hmem]

lemma isProbDist_pushforward {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (w : α → ℝ) (f : α → β)
    (hw : IsProbDist s w) (hmaps : ∀ a ∈ s, w a ≠ 0 → f a ∈ t) :
    IsProbDist t (pushforward s w f) := by
  refine ⟨fun b _ => pushforward_nonneg hw.1 f b, ?_⟩
  have h := sum_pushforward_mul s t w f (fun _ => 1) hmaps
  simp only [mul_one] at h
  rw [h, hw.2]

/-- **Exact Cross-Fibre Union Transport Inequality (Blueprint §2)**:
Given fibre sizes `m : ι → ℝ` on a finite pattern set `s` (with `M = ∑ m > 0`, `π u = m u / M`),
any coupling `γ` on `s ×ˢ s`, a union map `op : ι → ι → ι` closing `s` on `supp γ` with pushforward
`ρ = pushforward (s ×ˢ s) γ (fun p => op p.1 p.2)`, and any cross-fibre expansion lower bound
`0 < K u v ≤ m (op u v)` on `supp γ`:
`H(ρ) - H(π) + E_γ[log K(u, v)] - E_π[log m_u] ≤ 0`. -/
theorem cross_fibre_union_transport {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m : ι → ℝ) (hm0 : ∀ u ∈ s, 0 ≤ m u) (hM : 0 < ∑ u ∈ s, m u)
    (op : ι → ι → ι) (γ : ι × ι → ℝ) (hγ : IsProbDist (s ×ˢ s) γ)
    (hclosed : ∀ p ∈ s ×ˢ s, 0 < γ p → op p.1 p.2 ∈ s)
    (K : ι → ι → ℝ)
    (hK_pos : ∀ p ∈ s ×ˢ s, 0 < γ p → 0 < K p.1 p.2)
    (hK_le : ∀ p ∈ s ×ˢ s, 0 < γ p → K p.1 p.2 ≤ m (op p.1 p.2)) :
    let M := ∑ u ∈ s, m u
    let π := fun u => m u / M
    let ρ := pushforward (s ×ˢ s) γ (fun p => op p.1 p.2)
    entropy s ρ - entropy s π +
      (∑ p ∈ s ×ˢ s, γ p * Real.log (K p.1 p.2)) -
      (∑ u ∈ s, π u * Real.log (m u)) ≤ 0 := by
  intro M π ρ
  have hmaps : ∀ p ∈ s ×ˢ s, γ p ≠ 0 → op p.1 p.2 ∈ s := fun p hp hne =>
    hclosed p hp (lt_of_le_of_ne (hγ.1 p hp) (Ne.symm hne))
  have hρ : IsProbDist s ρ := isProbDist_pushforward (s ×ˢ s) s γ (fun p => op p.1 p.2) hγ hmaps
  have hsupp : ∀ z ∈ s, 0 < ρ z → 0 < m z := by
    intro z _ hρz
    have hex : ∃ p ∈ (s ×ˢ s).filter (fun p => op p.1 p.2 = z), 0 < γ p := by
      by_contra hall
      have hle : ρ z ≤ 0 := Finset.sum_nonpos (fun p hp => by
        by_contra hpos
        exact hall ⟨p, hp, not_le.mp hpos⟩)
      linarith
    obtain ⟨p, hp, hγp⟩ := hex
    have hp' := Finset.mem_filter.mp hp
    rw [← hp'.2]
    exact lt_of_lt_of_le (hK_pos p hp'.1 hγp) (hK_le p hp'.1 hγp)
  have hvar := gibbs_variational s ρ m hρ hm0 hM hsupp
  have htilt := gibbs_variational_eq_tilt s m hm0 hM
  have hK_exp : ∑ p ∈ s ×ˢ s, γ p * Real.log (K p.1 p.2) ≤
      ∑ z ∈ s, ρ z * Real.log (m z) := by
    rw [sum_pushforward_mul (s ×ˢ s) s γ (fun p => op p.1 p.2) (fun z => Real.log (m z)) hmaps]
    apply Finset.sum_le_sum
    intro p hp
    by_cases h0 : γ p = 0
    · simp [h0]
    · have hγp : 0 < γ p := lt_of_le_of_ne (hγ.1 p hp) (Ne.symm h0)
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (hK_pos p hp hγp) (hK_le p hp hγp)) hγp.le
  linarith

/-- Shannon entropy of a random variable `X : α → β` under distribution `w` on `s`. -/
noncomputable def rvEntropy {α β : Type*} [DecidableEq β]
    (s : Finset α) (w : α → ℝ) (X : α → β) : ℝ :=
  entropy (s.image X) (pushforward s w X)

lemma rvEntropy_eq_of_subset {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (w : α → ℝ) (X : α → β)
    (hsub : s.image X ⊆ t) :
    rvEntropy s w X = entropy t (pushforward s w X) := by
  unfold rvEntropy entropy
  apply Finset.sum_subset hsub
  intro b _ hb
  have hemp : s.filter (fun a => X a = b) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro a ha hXa
    exact hb (Finset.mem_image.mpr ⟨a, ha, hXa⟩)
  simp [pushforward, hemp, entTerm_zero]

/-- Conditional entropy `H(X | Y)` under distribution `w` on `s`:
`H(X | Y) = ∑_{y ∈ Y(s)} P(Y = y) * ∑_{x ∈ X(s)} entTerm (P(X = x, Y = y) / P(Y = y))`. -/
noncomputable def condEntropy {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (w : α → ℝ) (X : α → β) (Y : α → γ) : ℝ :=
  ∑ y ∈ s.image Y,
    let py := pushforward s w Y y
    if py = 0 then 0
    else py * ∑ x ∈ s.image X, entTerm (pushforward s w (fun a => (X a, Y a)) (x, y) / py)

lemma entTerm_mul_div {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    q * entTerm (p / q) = entTerm p + p * Real.log q := by
  by_cases hp0 : p = 0
  · simp [hp0, entTerm_zero]
  · have hppos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    rw [entTerm_eq_of_pos (div_pos hppos hq), entTerm_eq_of_pos hppos,
      Real.log_div hppos.ne' hq.ne']
    field_simp [hq.ne']
    ring

/-- **Chain Rule**: `H(X, Y) = H(Y) + H(X | Y)` for any distribution `w` on `s`. -/
theorem rvEntropy_pair_eq_add_condEntropy {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (w : α → ℝ) (X : α → β) (Y : α → γ)
    (hw : IsProbDist s w) :
    rvEntropy s w (fun a => (X a, Y a)) = rvEntropy s w Y + condEntropy s w X Y := by
  have hsub : s.image (fun a => (X a, Y a)) ⊆ (s.image X) ×ˢ (s.image Y) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem X ha, Finset.mem_image_of_mem Y ha⟩
  rw [rvEntropy_eq_of_subset s ((s.image X) ×ˢ (s.image Y)) w _ hsub]
  unfold rvEntropy condEntropy entropy
  rw [Finset.sum_product_right, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  set py := pushforward s w Y y with hpy_def
  have hpy_sum : ∑ x ∈ s.image X, pushforward s w (fun a => (X a, Y a)) (x, y) = py := by
    have h1 := sum_pushforward_mul (s.filter (fun a => Y a = y)) (s.image X) w X (fun _ => 1)
      (fun a ha _ => Finset.mem_image_of_mem X (Finset.mem_filter.mp ha).1)
    simp only [mul_one] at h1
    have hcongr : ∑ x ∈ s.image X, pushforward s w (fun a => (X a, Y a)) (x, y) =
        ∑ x ∈ s.image X, pushforward (s.filter (fun a => Y a = y)) w X x := by
      apply Finset.sum_congr rfl
      intro x _
      unfold pushforward
      congr 1
      ext a
      simp [Finset.mem_filter, Prod.mk.injEq, and_assoc]
      tauto
    rw [hcongr, h1, hpy_def]
    rfl
  by_cases hpy0 : py = 0
  · simp only [hpy0, entTerm_zero, ↓reduceIte, add_zero]
    apply Finset.sum_eq_zero
    intro x hx
    have hle : pushforward s w (fun a => (X a, Y a)) (x, y) ≤ 0 := by
      rw [← hpy0, ← hpy_sum]
      exact Finset.single_le_sum (fun x' _ => pushforward_nonneg hw.1 _ (x', y)) hx
    have hge := pushforward_nonneg hw.1 (fun a => (X a, Y a)) (x, y)
    have heq : pushforward s w (fun a => (X a, Y a)) (x, y) = 0 := le_antisymm hle hge
    simp [heq, entTerm_zero]
  · have hpy_pos : 0 < py := lt_of_le_of_ne (pushforward_nonneg hw.1 Y y) (Ne.symm hpy0)
    simp only [hpy0, ↓reduceIte]
    rw [Finset.mul_sum]
    have hterm : ∀ x ∈ s.image X,
        py * entTerm (pushforward s w (fun a => (X a, Y a)) (x, y) / py) =
        entTerm (pushforward s w (fun a => (X a, Y a)) (x, y)) +
        pushforward s w (fun a => (X a, Y a)) (x, y) * Real.log py := fun x _ =>
      entTerm_mul_div (pushforward_nonneg hw.1 _ (x, y)) hpy_pos
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hpy_sum,
      entTerm_eq_of_pos hpy_pos]
    ring

/-- **Data Processing / Subadditivity**: `H(X, Y) ≤ H(X) + H(Y)`, equivalently `H(X | Y) ≤ H(X)`. -/
theorem condEntropy_le_rvEntropy {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (w : α → ℝ) (X : α → β) (Y : α → γ)
    (hw : IsProbDist s w) :
    condEntropy s w X Y ≤ rvEntropy s w X := by
  have hchain := rvEntropy_pair_eq_add_condEntropy s w X Y hw
  suffices hsub : rvEntropy s w (fun a => (X a, Y a)) ≤ rvEntropy s w X + rvEntropy s w Y by
    linarith
  let t := (s.image X) ×ˢ (s.image Y)
  have hsub_t : s.image (fun a => (X a, Y a)) ⊆ t := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem X ha, Finset.mem_image_of_mem Y ha⟩
  rw [rvEntropy_eq_of_subset s t w _ hsub_t]
  let pXY := pushforward s w (fun a => (X a, Y a))
  let pX := pushforward s w X
  let pY := pushforward s w Y
  let q : β × γ → ℝ := fun p => pX p.1 * pY p.2
  have hpXY : IsProbDist t pXY := isProbDist_pushforward s t w _ hw
    (fun a ha _ => hsub_t (Finset.mem_image_of_mem _ ha))
  have hpX : IsProbDist (s.image X) pX := isProbDist_pushforward s (s.image X) w X hw
    (fun a ha _ => Finset.mem_image_of_mem X ha)
  have hpY : IsProbDist (s.image Y) pY := isProbDist_pushforward s (s.image Y) w Y hw
    (fun a ha _ => Finset.mem_image_of_mem Y ha)
  have hq0 : ∀ p ∈ t, 0 ≤ q p := fun p _ => mul_nonneg (pushforward_nonneg hw.1 X p.1)
    (pushforward_nonneg hw.1 Y p.2)
  have hq_sum : ∑ p ∈ t, q p ≤ 1 := by
    have : ∑ p ∈ t, pX p.1 * pY p.2 = (∑ x ∈ s.image X, pX x) * (∑ y ∈ s.image Y, pY y) := by
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      dsimp only
      rw [← Finset.mul_sum]
    change ∑ p ∈ t, pX p.1 * pY p.2 ≤ 1
    rw [this, hpX.2, hpY.2, mul_one]
  have habs : ∀ p ∈ t, 0 < pXY p → 0 < q p := by
    intro ⟨x, y⟩ _ hpos
    have hx : pXY (x, y) ≤ pX x := Finset.sum_le_sum_of_subset_of_nonneg
      (fun a ha => by
        simp only [Finset.mem_filter, Prod.mk.injEq] at ha ⊢
        exact ⟨ha.1, ha.2.1⟩)
      (fun a ha _ => hw.1 a (Finset.mem_filter.mp ha).1)
    have hy : pXY (x, y) ≤ pY y := Finset.sum_le_sum_of_subset_of_nonneg
      (fun a ha => by
        simp only [Finset.mem_filter, Prod.mk.injEq] at ha ⊢
        exact ⟨ha.1, ha.2.2⟩)
      (fun a ha _ => hw.1 a (Finset.mem_filter.mp ha).1)
    exact mul_pos (lt_of_lt_of_le hpos hx) (lt_of_lt_of_le hpos hy)
  have hg := gibbs_ineq t pXY q hpXY hq0 hq_sum habs
  have hrhs : ∑ p ∈ t, (if pXY p = 0 then 0 else -pXY p * Real.log (q p)) =
      rvEntropy s w X + rvEntropy s w Y := by
    have hsplit : ∀ p ∈ t,
        (if pXY p = 0 then 0 else -pXY p * Real.log (q p)) =
        (if pXY p = 0 then 0 else -pXY p * Real.log (pX p.1)) +
        (if pXY p = 0 then 0 else -pXY p * Real.log (pY p.2)) := by
      intro p hp
      by_cases h0 : pXY p = 0
      · simp [h0]
      · have hpos : 0 < pXY p := lt_of_le_of_ne (hpXY.1 p hp) (Ne.symm h0)
        have hqp := habs p hp hpos
        have hXpos : 0 < pX p.1 := by
          by_contra hle
          have h0' : pX p.1 = 0 := le_antisymm (not_lt.mp hle) (pushforward_nonneg hw.1 X p.1)
          simp [q, h0'] at hqp
        have hYpos : 0 < pY p.2 := by
          by_contra hle
          have h0' : pY p.2 = 0 := le_antisymm (not_lt.mp hle) (pushforward_nonneg hw.1 Y p.2)
          simp [q, h0'] at hqp
        simp only [h0, ↓reduceIte, q, Real.log_mul hXpos.ne' hYpos.ne']
        ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hX_marg : ∀ x ∈ s.image X, ∑ y ∈ s.image Y, pXY (x, y) = pX x := by
      intro x _
      have h1 := sum_pushforward_mul (s.filter (fun a => X a = x)) (s.image Y) w Y (fun _ => 1)
        (fun a ha _ => Finset.mem_image_of_mem Y (Finset.mem_filter.mp ha).1)
      simp only [mul_one] at h1
      have hc : ∑ y ∈ s.image Y, pXY (x, y) =
          ∑ y ∈ s.image Y, pushforward (s.filter (fun a => X a = x)) w Y y := by
        apply Finset.sum_congr rfl
        intro y _
        unfold pXY pushforward
        congr 1; ext a; simp [Finset.mem_filter, Prod.mk.injEq, and_assoc]
      rw [hc, h1]; rfl
    have hY_marg : ∀ y ∈ s.image Y, ∑ x ∈ s.image X, pXY (x, y) = pY y := by
      intro y _
      have h1 := sum_pushforward_mul (s.filter (fun a => Y a = y)) (s.image X) w X (fun _ => 1)
        (fun a ha _ => Finset.mem_image_of_mem X (Finset.mem_filter.mp ha).1)
      simp only [mul_one] at h1
      have hc : ∑ x ∈ s.image X, pXY (x, y) =
          ∑ x ∈ s.image X, pushforward (s.filter (fun a => Y a = y)) w X x := by
        apply Finset.sum_congr rfl
        intro x _
        unfold pXY pushforward
        congr 1; ext a; simp [Finset.mem_filter, Prod.mk.injEq, and_assoc]; tauto
      rw [hc, h1]; rfl
    have hsum1 : ∑ p ∈ t, (if pXY p = 0 then 0 else -pXY p * Real.log (pX p.1)) = rvEntropy s w X := by
      rw [Finset.sum_product]
      unfold rvEntropy entropy
      apply Finset.sum_congr rfl
      intro x hx
      dsimp only
      have hite : ∀ y ∈ s.image Y,
          (if pXY (x, y) = 0 then 0 else -pXY (x, y) * Real.log (pX x)) =
          pXY (x, y) * (-Real.log (pX x)) := by
        intro y _
        by_cases h0 : pXY (x, y) = 0
        · simp [h0]
        · rw [ite_eq_right h0]; ring
      rw [Finset.sum_congr rfl hite, ← Finset.sum_mul, hX_marg x hx]
      change pX x * -Real.log (pX x) = entTerm (pX x)
      by_cases h0 : pX x = 0
      · simp [h0, entTerm_zero]
      · simp only [entTerm, h0, ↓reduceIte]; ring
    have hsum2 : ∑ p ∈ t, (if pXY p = 0 then 0 else -pXY p * Real.log (pY p.2)) = rvEntropy s w Y := by
      rw [Finset.sum_product_right]
      unfold rvEntropy entropy
      apply Finset.sum_congr rfl
      intro y hy
      dsimp only
      have hite : ∀ x ∈ s.image X,
          (if pXY (x, y) = 0 then 0 else -pXY (x, y) * Real.log (pY y)) =
          pXY (x, y) * (-Real.log (pY y)) := by
        intro x _
        by_cases h0 : pXY (x, y) = 0
        · simp [h0]
        · rw [ite_eq_right h0]; ring
      rw [Finset.sum_congr rfl hite, ← Finset.sum_mul, hY_marg y hy]
      change pY y * -Real.log (pY y) = entTerm (pY y)
      by_cases h0 : pY y = 0
      · simp [h0, entTerm_zero]
      · simp only [entTerm, h0, ↓reduceIte]; ring
    rw [hsum1, hsum2]
  linarith

/-- Invariance of `rvEntropy` under injective post-composition. -/
lemma rvEntropy_comp_injective {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (w : α → ℝ) (X : α → β) (f : β → γ) (hf : Function.Injective f) :
    rvEntropy s w (f ∘ X) = rvEntropy s w X := by
  unfold rvEntropy entropy
  rw [← Finset.image_image, Finset.sum_image (fun a _ b _ h => hf h)]
  apply Finset.sum_congr rfl
  intro b _
  unfold pushforward
  congr 2
  ext a
  simp [Finset.mem_filter, hf.eq_iff]

/-- **Conditioning Reduces Entropy (`H(X | Z) ≤ H(X | Y)` whenever `Y = g ∘ Z`)**:
Adding information never increases conditional entropy! -/
theorem condEntropy_le_condEntropy_of_factor {α β γ δ : Type*}
    [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (s : Finset α) (w : α → ℝ) (X : α → β) (Y : α → γ) (Z : α → δ)
    (g : δ → γ) (hcomp : ∀ a ∈ s, Y a = g (Z a))
    (hw : IsProbDist s w) :
    condEntropy s w X Z ≤ condEntropy s w X Y := by
  -- Conditioning on `Z` is identical to conditioning on `(Y, Z)`; apply `condEntropy_le_rvEntropy`
  -- fiber-by-fiber on each slice `{a ∈ s | Y a = y}`!
  have hslice : ∀ y ∈ s.image Y,
      let sy := s.filter (fun a => Y a = y)
      let py := pushforward s w Y y
      py ≠ 0 →
      let wy : α → ℝ := fun a => w a / py
      IsProbDist sy wy := by
    intro y _ sy py hpy0 wy
    have hpy_pos : 0 < py := lt_of_le_of_ne (pushforward_nonneg hw.1 Y y) (Ne.symm hpy0)
    refine ⟨fun a ha => div_nonneg (hw.1 a (Finset.mem_filter.mp ha).1) hpy_pos.le, ?_⟩
    change ∑ a ∈ sy, w a / py = 1
    rw [← Finset.sum_div]
    exact div_self hpy0
  -- Rewrite `condEntropy s w X Y` and `condEntropy s w X Z` as weighted averages over `y ∈ s.image Y`
  have hLHS : condEntropy s w X Z =
      ∑ y ∈ s.image Y,
        let py := pushforward s w Y y
        if py = 0 then 0
        else py * condEntropy (s.filter (fun a => Y a = y)) (fun a => w a / py) X Z := by
    unfold condEntropy
    -- Partition `z ∈ s.image Z` by `g z ∈ s.image Y`
    have hmaps : ∀ z ∈ s.image Z, g z ∈ s.image Y := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
      rw [← hcomp a ha]
      exact Finset.mem_image_of_mem Y ha
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro y hy
    set sy := s.filter (fun a => Y a = y)
    set py := pushforward s w Y y
    have hsub_z : sy.image Z ⊆ (s.image Z).filter (fun z => g z = y) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
      have ha' := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Z ha'.1, (hcomp a ha'.1).symm.trans ha'.2⟩
    have hfib_eq : ∀ z, g z = y → s.filter (fun a => Z a = z) = sy.filter (fun a => Z a = z) := by
      intro z hz
      ext a
      simp only [sy, Finset.mem_filter]
      constructor
      · intro ⟨ha, hZa⟩
        exact ⟨⟨ha, (hcomp a ha).trans (by rw [hZa, hz])⟩, hZa⟩
      · intro ⟨⟨ha, _⟩, hZa⟩
        exact ⟨ha, hZa⟩
    by_cases hpy0 : py = 0
    · simp only [hpy0, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro z hz
      have hgz : g z = y := (Finset.mem_filter.mp hz).2
      have hpz_le : pushforward s w Z z ≤ py := by
        unfold pushforward
        rw [hfib_eq z hgz]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun a ha _ => hw.1 a (Finset.mem_filter.mp ha).1)
      have hpz0 : pushforward s w Z z = 0 :=
        le_antisymm (by linarith) (pushforward_nonneg hw.1 Z z)
      simp [hpz0]
    · simp only [hpy0, ↓reduceIte]
      have hpy_pos : 0 < py := lt_of_le_of_ne (pushforward_nonneg hw.1 Y y) (Ne.symm hpy0)
      rw [Finset.mul_sum]
      symm
      rw [← Finset.sum_subset hsub_z]
      · apply Finset.sum_congr rfl
        intro z hz
        have hgz : g z = y := by
          rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
          exact (hcomp a (Finset.mem_filter.mp ha).1).symm.trans (Finset.mem_filter.mp ha).2
        have hpz_eq : pushforward sy (fun a => w a / py) Z z = pushforward s w Z z / py := by
          unfold pushforward
          rw [← hfib_eq z hgz, ← Finset.sum_div]
        have hpxz_eq : ∀ x, pushforward sy (fun a => w a / py) (fun a => (X a, Z a)) (x, z) =
            pushforward s w (fun a => (X a, Z a)) (x, z) / py := by
          intro x
          unfold pushforward
          have hf : sy.filter (fun a => (X a, Z a) = (x, z)) =
              s.filter (fun a => (X a, Z a) = (x, z)) := by
            ext a
            simp only [sy, Finset.mem_filter, Prod.mk.injEq]
            constructor
            · intro ⟨⟨ha, _⟩, h1, h2⟩; exact ⟨ha, h1, h2⟩
            · intro ⟨ha, h1, h2⟩; exact ⟨⟨ha, (hcomp a ha).trans (by rw [h2, hgz])⟩, h1, h2⟩
          rw [hf, ← Finset.sum_div]
        by_cases hpz0 : pushforward s w Z z = 0
        · simp [hpz_eq, hpz0]
        · have hdiv0 : pushforward s w Z z / py ≠ 0 := div_ne_zero hpz0 hpy0
          simp only [hpz_eq, hdiv0, hpz0, ↓reduceIte]
          have hmul : py * (pushforward s w Z z / py) = pushforward s w Z z :=
            mul_div_cancel₀ _ hpy0
          rw [← mul_assoc, hmul]
          congr 1
          have hcongr_x :
              ∑ x ∈ sy.image X, entTerm (pushforward sy (fun a => w a / py) (fun a => (X a, Z a)) (x, z) /
                  (pushforward s w Z z / py)) =
              ∑ x ∈ sy.image X, entTerm (pushforward s w (fun a => (X a, Z a)) (x, z) / pushforward s w Z z) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [hpxz_eq x, div_div_div_cancel_right₀ hpy0]
          rw [hcongr_x]
          have hsub_x : sy.image X ⊆ s.image X := Finset.image_subset_image (Finset.filter_subset _ _)
          apply Finset.sum_subset hsub_x
          intro x _ hx_not
          have hemp : s.filter (fun a => (X a, Z a) = (x, z)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro a ha hXZ
            simp only [Prod.mk.injEq] at hXZ
            have hay : a ∈ sy := Finset.mem_filter.mpr
              ⟨ha, (hcomp a ha).trans (by rw [hXZ.2, hgz])⟩
            exact hx_not (Finset.mem_image.mpr ⟨a, hay, hXZ.1⟩)
          unfold pushforward
          rw [hemp, Finset.sum_empty, zero_div, entTerm_zero]
      · intro z hz hz_not
        have hgz : g z = y := (Finset.mem_filter.mp hz).2
        have hemp : sy.filter (fun a => Z a = z) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro a ha hZa
          exact hz_not (Finset.mem_image.mpr ⟨a, ha, hZa⟩)
        have hpz0 : pushforward s w Z z = 0 := by
          unfold pushforward
          rw [hfib_eq z hgz, hemp, Finset.sum_empty]
        simp [hpz0]
  have hRHS : condEntropy s w X Y =
      ∑ y ∈ s.image Y,
        let py := pushforward s w Y y
        if py = 0 then 0
        else py * rvEntropy (s.filter (fun a => Y a = y)) (fun a => w a / py) X := by
    unfold condEntropy
    apply Finset.sum_congr rfl
    intro y _
    set sy := s.filter (fun a => Y a = y)
    set py := pushforward s w Y y
    by_cases hpy0 : py = 0
    · simp [hpy0]
    · simp only [hpy0, ↓reduceIte]
      congr 1
      have hsub_x : sy.image X ⊆ s.image X := Finset.image_subset_image (Finset.filter_subset _ _)
      rw [rvEntropy_eq_of_subset sy (s.image X) (fun a => w a / py) X hsub_x]
      unfold entropy
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      unfold pushforward
      have hf : sy.filter (fun a => X a = x) = s.filter (fun a => (X a, Y a) = (x, y)) := by
        ext a
        simp only [sy, Finset.mem_filter, Prod.mk.injEq, and_assoc]
        tauto
      rw [hf, ← Finset.sum_div]
  rw [hLHS, hRHS]
  apply Finset.sum_le_sum
  intro y hy
  set py := pushforward s w Y y
  by_cases hpy0 : py = 0
  · simp [hpy0]
  · simp only [hpy0, ↓reduceIte]
    have hpy_pos : 0 < py := lt_of_le_of_ne (pushforward_nonneg hw.1 Y y) (Ne.symm hpy0)
    exact mul_le_mul_of_nonneg_left
      (condEntropy_le_rvEntropy _ _ X Z (hslice y hy hpy0)) hpy_pos.le

/-- For a Boolean random variable `X : α → Bool`, `rvEntropy s w X = binEnt (P(X = false))`. -/
theorem rvEntropy_bool_eq_binEnt {α : Type*} (s : Finset α) (w : α → ℝ) (X : α → Bool)
    (hw : IsProbDist s w) :
    rvEntropy s w X = binEnt (pushforward s w X false) := by
  have hsub : s.image X ⊆ ({false, true} : Finset Bool) := by
    intro b _; cases b <;> simp
  rw [rvEntropy_eq_of_subset s ({false, true} : Finset Bool) w X hsub]
  unfold entropy binEnt
  rw [Finset.sum_pair (by decide : false ≠ true)]
  have hsum : pushforward s w X false + pushforward s w X true = 1 := by
    have hpd := isProbDist_pushforward s ({false, true} : Finset Bool) w X hw
      (fun a ha _ => hsub (Finset.mem_image_of_mem X ha))
    simpa [Finset.sum_pair (by decide : false ≠ true)] using hpd.2
  have htrue : pushforward s w X true = 1 - pushforward s w X false := by linarith
  rw [htrue]

/-- Coordinate prefix of a `Finset (Fin n)`: elements strictly less than `k`. -/
def finPrefix {n : ℕ} (k : ℕ) (A : Finset (Fin n)) : Finset (Fin n) :=
  A.filter (fun j => j.val < k)

/-- **Iterated Coordinate Chain Rule on `Fin n`**:
For any distribution `w` on `F : Finset (Finset (Fin n))`,
`H(A) = ∑ i : Fin n, H(decide (i ∈ A) | finPrefix i.val A)`. -/
theorem entropy_finset_eq_sum_condEntropy {n : ℕ}
    (F : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ) (hw : IsProbDist F w) :
    entropy F w =
      ∑ i : Fin n, condEntropy F w (fun A => decide (i ∈ A)) (finPrefix i.val) := by
  -- Prove by induction on `k ≤ n` that `rvEntropy F w (finPrefix k) = ∑_{i < k} H(i ∈ A | A_{<i})`!
  have hind : ∀ k : ℕ, k ≤ n →
      rvEntropy F w (finPrefix k) =
        ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j.val < k),
          condEntropy F w (fun A => decide (i ∈ A)) (finPrefix i.val) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hfilt : (Finset.univ : Finset (Fin n)).filter (fun j => j.val < 0) = ∅ := by
        ext j; simp
      rw [hfilt, Finset.sum_empty]
      have hconst : ∀ A ∈ F, finPrefix 0 A = ∅ := by
        intro A _; ext j; simp [finPrefix]
      have hsub : F.image (finPrefix 0) ⊆ ({∅} : Finset (Finset (Fin n))) := by
        intro S hS
        rcases Finset.mem_image.mp hS with ⟨A, hA, rfl⟩
        simp [hconst A hA]
      rw [rvEntropy_eq_of_subset F {∅} w _ hsub]
      unfold entropy
      rw [Finset.sum_singleton]
      have hpf : pushforward F w (finPrefix 0) ∅ = 1 := by
        unfold pushforward
        have hf : F.filter (fun A => finPrefix 0 A = ∅) = F := by
          ext A; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hconst A
        rw [hf, hw.2]
      rw [hpf, entTerm_one]
    | succ k ih =>
      intro hk
      let idx : Fin n := ⟨k, hk⟩
      have hfilt : (Finset.univ : Finset (Fin n)).filter (fun j => j.val < k + 1) =
          insert idx ((Finset.univ : Finset (Fin n)).filter (fun j => j.val < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, idx, Fin.ext_iff]
        omega
      have hnotmem : idx ∉ (Finset.univ : Finset (Fin n)).filter (fun j => j.val < k) := by
        simp [idx]
      rw [hfilt, Finset.sum_insert hnotmem, ← ih (by omega)]
      -- `finPrefix (k + 1) A` is in bijection with `(decide (idx ∈ A), finPrefix k A)`!
      let pairFn : Finset (Fin n) → Bool × Finset (Fin n) :=
        fun A => (decide (idx ∈ A), finPrefix k A)
      let recon : Bool × Finset (Fin n) → Finset (Fin n) :=
        fun p => if p.1 then insert idx p.2 else p.2
      have hrec : ∀ A, recon (pairFn A) = finPrefix (k + 1) A := by
        intro A
        ext j
        simp only [recon, pairFn, finPrefix, idx]
        by_cases hmem : (⟨k, hk⟩ : Fin n) ∈ A
        · simp only [decide_eq_true_eq.mpr hmem, ↓reduceIte, Finset.mem_insert, Finset.mem_filter]
          constructor
          · rintro (rfl | ⟨hjA, hjk⟩)
            · exact ⟨hmem, Nat.lt_succ_self k⟩
            · exact ⟨hjA, Nat.lt_succ_of_lt hjk⟩
          · rintro ⟨hjA, hjk⟩
            by_cases hjeq : j.val = k
            · left; exact Fin.ext hjeq
            · right; exact ⟨hjA, by omega⟩
        · simp only [decide_eq_false hmem, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter]
          constructor
          · rintro ⟨hjA, hjk⟩; exact ⟨hjA, Nat.lt_succ_of_lt hjk⟩
          · rintro ⟨hjA, hjk⟩
            refine ⟨hjA, ?_⟩
            by_contra hge
            have hjeq : j = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
            rw [hjeq] at hjA
            exact hmem hjA
      have hpair_eq : rvEntropy F w (finPrefix (k + 1)) = rvEntropy F w pairFn := by
        let splitFn : Finset (Fin n) → Bool × Finset (Fin n) :=
          fun S => (decide (idx ∈ S), S.filter (fun j => j.val < k))
        have hcomp : splitFn ∘ finPrefix (k + 1) = pairFn := by
          funext A
          simp only [Function.comp_apply, splitFn, pairFn, finPrefix, idx, Prod.mk.injEq]
          constructor
          · congr 1
            simp only [Finset.mem_filter]
            exact propext ⟨fun h => h.1, fun h => ⟨h, Nat.lt_succ_self k⟩⟩
          · ext j
            simp only [Finset.mem_filter]
            exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Nat.lt_succ_of_lt h.2⟩, h.2⟩⟩
        have hbij : ∀ A B : Finset (Fin n), finPrefix (k + 1) A = finPrefix (k + 1) B ↔ pairFn A = pairFn B := by
          intro A B
          constructor
          · intro h
            have h1 : (splitFn ∘ finPrefix (k + 1)) A = (splitFn ∘ finPrefix (k + 1)) B :=
              congrArg splitFn h
            rwa [hcomp] at h1
          · intro h
            rw [← hrec A, ← hrec B, h]
        unfold rvEntropy entropy
        have himg : F.image (finPrefix (k + 1)) = (F.image pairFn).image recon := by
          rw [Finset.image_image]
          apply Finset.image_congr
          intro A _
          exact (hrec A).symm
        rw [himg, Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨A, _, rfl⟩
          unfold pushforward
          congr 2
          ext B
          simp only [Finset.mem_filter, hrec A, hbij B A]
        · intro p₁ hp₁ p₂ hp₂ heq
          rcases Finset.mem_image.mp hp₁ with ⟨A₁, _, rfl⟩
          rcases Finset.mem_image.mp hp₂ with ⟨A₂, _, rfl⟩
          rw [hrec A₁, hrec A₂] at heq
          exact (hbij A₁ A₂).mp heq
      rw [hpair_eq, rvEntropy_pair_eq_add_condEntropy F w (fun A => decide (idx ∈ A)) (finPrefix k) hw,
        add_comm]
  have hfull := hind n le_rfl
  have hall : (Finset.univ : Finset (Fin n)).filter (fun j => j.val < n) = Finset.univ := by
    ext j; simp
  rw [hall] at hfull
  have hpref_id : (@finPrefix n n) = id := by
    funext A; ext j; simp [finPrefix]
  rw [hpref_id] at hfull
  have hid : rvEntropy F w id = entropy F w := by
    unfold rvEntropy entropy
    rw [Finset.image_id]
    apply Finset.sum_congr rfl
    intro A hA
    unfold pushforward
    have hf : F.filter (fun x => id x = A) = {A} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, id_eq]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hA, h⟩⟩
    rw [hf, Finset.sum_singleton]
  rw [← hid, hfull]

/-! ### Section 4: Generalized Master Union-Closed Reduction Theorems (All Tracks) -/

/-- Product distribution `(P ⊗ Q)(A, B) = P(A) * Q(B)` on `F ×ˢ F`. -/
def prodDist {α : Type*} (P Q : Finset α → ℝ) (p : Finset α × Finset α) : ℝ :=
  P p.1 * Q p.2

lemma isProbDist_prodDist {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (P Q : Finset α → ℝ)
    (hP : IsProbDist F P) (hQ : IsProbDist F Q) :
    IsProbDist (F ×ˢ F) (prodDist P Q) := by
  refine ⟨fun p hp => mul_nonneg (hP.1 p.1 (Finset.mem_product.mp hp).1)
    (hQ.1 p.2 (Finset.mem_product.mp hp).2), ?_⟩
  unfold prodDist
  rw [Finset.sum_product]
  have : ∑ A ∈ F, ∑ B ∈ F, P A * Q B = (∑ A ∈ F, P A) * (∑ B ∈ F, Q B) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    rw [← Finset.mul_sum]
  rw [this, hP.2, hQ.2, mul_one]

/-- Distribution of the union `A ∪ B` for independent `A ~ P, B ~ Q` on `F`. -/
def unionDist {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (P Q : Finset α → ℝ) : Finset α → ℝ :=
  pushforward (F ×ˢ F) (prodDist P Q) (fun p => p.1 ∪ p.2)

lemma isProbDist_unionDist {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (huc : IsUnionClosed F)
    (P Q : Finset α → ℝ) (hP : IsProbDist F P) (hQ : IsProbDist F Q) :
    IsProbDist F (unionDist F P Q) :=
  isProbDist_pushforward (F ×ˢ F) F (prodDist P Q) (fun p => p.1 ∪ p.2)
    (isProbDist_prodDist F P Q hP hQ)
    (fun p hp _ => huc p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2)

/-- **Master 2-Distribution Union Entropy Upper Bound**:
For ANY two distributions `P, Q` on a union-closed family `F`, `H(A ∪ B) ≤ log |F|`. -/
theorem entropy_union_le_log_card {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (huc : IsUnionClosed F)
    (P Q : Finset α → ℝ) (hP : IsProbDist F P) (hQ : IsProbDist F Q) :
    entropy F (unionDist F P Q) ≤ Real.log (F.card : ℝ) :=
  entropy_le_log_card F (unionDist F P Q) (isProbDist_unionDist F huc P Q hP hQ)

/-- **Master `k`-Copy Union Entropy Upper Bound**:
For ANY `k ≥ 1` and ANY distribution `W` on `k`-tuples `Fin k → Finset α` supported on `F^k`,
the `k`-fold union `U_k = ⋃ j, A j` lies in `F`, hence `H(U_k) ≤ log |F|`. -/
theorem entropy_k_union_le_log_card {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (F : Finset (Finset α)) (huc : IsUnionClosed F)
    (S : Finset (Fin k → Finset α)) (W : (Fin k → Finset α) → ℝ)
    (hW : IsProbDist S W)
    (hsupp : ∀ t ∈ S, W t ≠ 0 → ∀ j : Fin k, t j ∈ F) :
    let unionK : (Fin k → Finset α) → Finset α := fun t => Finset.univ.biUnion t
    entropy F (pushforward S W unionK) ≤ Real.log (F.card : ℝ) := by
  intro unionK
  have hmaps : ∀ t ∈ S, W t ≠ 0 → unionK t ∈ F := by
    intro t ht hWt
    have hmem := hsupp t ht hWt
    have hbi : ∀ (s : Finset (Fin k)), s.Nonempty → s.biUnion t ∈ F := by
      intro s
      refine Finset.induction_on s (by simp) ?_
      intro a s' ha ih _
      rcases Finset.eq_empty_or_nonempty s' with rfl | hs'
      · simpa using hmem a
      · rw [Finset.biUnion_insert]
        exact huc (t a) (hmem a) (s'.biUnion t) (ih hs')
    have huniv : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact hbi Finset.univ huniv
  exact entropy_le_log_card F _ (isProbDist_pushforward S F W unionK hW hmaps)

/-- **Exact Coordinate Conditional Entropy of `A ∪ B` Given `(A_{<i}, B_{<i})`**:
For independent `A ~ P, B ~ Q` on `F : Finset (Finset (Fin n))`,
`H(i ∈ A ∪ B | (A_{<i}, B_{<i})) = ∑_{a, b} P(A_{<i}=a) Q(B_{<i}=b) binEnt (x_i(a) * y_i(b))`
where `x_i(a) = P(i ∉ A | A_{<i} = a)` and `y_i(b) = Q(i ∉ B | B_{<i} = b)`. -/
theorem condEntropy_union_coord_eq {n : ℕ}
    (F : Finset (Finset (Fin n))) (P Q : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (hQ : IsProbDist F Q) (i : Fin n) :
    let pref := finPrefix i.val
    let pA := pushforward F P pref
    let qB := pushforward F Q pref
    let xA := fun a => pushforward F P (fun A => (decide (i ∈ A), pref A)) (false, a) / pA a
    let yB := fun b => pushforward F Q (fun B => (decide (i ∈ B), pref B)) (false, b) / qB b
    condEntropy (F ×ˢ F) (prodDist P Q)
        (fun p => decide (i ∈ p.1 ∪ p.2)) (fun p => (pref p.1, pref p.2)) =
      ∑ a ∈ F.image pref, ∑ b ∈ F.image pref, pA a * qB b * binEnt (xA a * yB b) := by
  intro pref pA qB xA yB
  have hprod := isProbDist_prodDist F P Q hP hQ
  have himg : (F ×ˢ F).image (fun p => (pref p.1, pref p.2)) = (F.image pref) ×ˢ (F.image pref) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_product, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨A, B, ⟨hA, hB⟩, rfl, rfl⟩
      exact ⟨⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩⟩
    · rintro ⟨⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩⟩
      exact ⟨A, B, ⟨hA, hB⟩, rfl, rfl⟩
  -- Factorize joint pushforwards under `prodDist P Q`
  have hpf_pair : ∀ a b,
      pushforward (F ×ˢ F) (prodDist P Q) (fun p => (pref p.1, pref p.2)) (a, b) = pA a * qB b := by
    intro a b
    unfold pA qB pushforward prodDist
    have hf : (F ×ˢ F).filter (fun p => (pref p.1, pref p.2) = (a, b)) =
        (F.filter (fun A => pref A = a)) ×ˢ (F.filter (fun B => pref B = b)) := by
      ext ⟨A, B⟩; simp [Finset.mem_filter, Finset.mem_product, Prod.mk.injEq, and_assoc]; tauto
    rw [hf, Finset.sum_product, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    dsimp only
    rw [← Finset.mul_sum]
  have hpf_false : ∀ a b,
      pushforward (F ×ˢ F) (prodDist P Q)
        (fun p => (decide (i ∈ p.1 ∪ p.2), (pref p.1, pref p.2))) (false, (a, b)) =
      pushforward F P (fun A => (decide (i ∈ A), pref A)) (false, a) *
      pushforward F Q (fun B => (decide (i ∈ B), pref B)) (false, b) := by
    intro a b
    unfold pushforward prodDist
    have hf : (F ×ˢ F).filter (fun p => (decide (i ∈ p.1 ∪ p.2), (pref p.1, pref p.2)) = (false, (a, b))) =
        (F.filter (fun A => (decide (i ∈ A), pref A) = (false, a))) ×ˢ
        (F.filter (fun B => (decide (i ∈ B), pref B) = (false, b))) := by
      ext ⟨A, B⟩
      simp only [Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
        decide_eq_false_iff_not, Finset.mem_union, not_or]
      tauto
    rw [hf, Finset.sum_product, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    dsimp only
    rw [← Finset.mul_sum]
  unfold condEntropy
  rw [himg, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  dsimp only
  rw [hpf_pair a b]
  by_cases hab : pA a * qB b = 0
  · simp [hab]
  · simp only [hab, ↓reduceIte]
    congr 1
    have hsub : (F ×ˢ F).image (fun p => decide (i ∈ p.1 ∪ p.2)) ⊆ ({false, true} : Finset Bool) := by
      intro c _; cases c <;> simp
    have hsum_bool :
        ∑ c ∈ (F ×ˢ F).image (fun p => decide (i ∈ p.1 ∪ p.2)),
          entTerm (pushforward (F ×ˢ F) (prodDist P Q)
            (fun p => (decide (i ∈ p.1 ∪ p.2), (pref p.1, pref p.2))) (c, (a, b)) / (pA a * qB b)) =
        ∑ c ∈ ({false, true} : Finset Bool),
          entTerm (pushforward (F ×ˢ F) (prodDist P Q)
            (fun p => (decide (i ∈ p.1 ∪ p.2), (pref p.1, pref p.2))) (c, (a, b)) / (pA a * qB b)) := by
      apply Finset.sum_subset hsub
      intro c _ hc
      have hemp : (F ×ˢ F).filter (fun p => (decide (i ∈ p.1 ∪ p.2), (pref p.1, pref p.2)) = (c, (a, b))) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hpeq
        exact hc (Finset.mem_image.mpr ⟨p, hp, (Prod.mk.inj hpeq).1⟩)
      unfold pushforward
      rw [hemp]
      simp [entTerm_zero]
    rw [hsum_bool, Finset.sum_pair (by decide : false ≠ true)]
    have htot :
        pushforward (F ×ˢ F) (prodDist P Q)
          (fun p => (decide (i ∈ p.1 ∪ p.2), (pref p.1, pref p.2))) (false, (a, b)) +
        pushforward (F ×ˢ F) (prodDist P Q)
          (fun p => (decide (i ∈ p.1 ∪ p.2), (pref p.1, pref p.2))) (true, (a, b)) =
        pA a * qB b := by
      rw [← hpf_pair a b]
      unfold pushforward
      rw [← Finset.sum_union]
      · congr 1
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Prod.mk.injEq,
          decide_eq_false_iff_not, decide_eq_true_eq]
        tauto
      · rw [Finset.disjoint_filter]
        intro p _ h1 h2
        simp only [Prod.mk.injEq] at h1 h2
        exact Bool.false_ne_true (h1.1.symm.trans h2.1)
    have hratio_false :
        pushforward (F ×ˢ F) (prodDist P Q)
          (fun p => (decide (i ∈ p.1 ∪ p.2), (pref p.1, pref p.2))) (false, (a, b)) /
        (pA a * qB b) = xA a * yB b := by
      rw [hpf_false a b]
      simp only [xA, yB]
      ring
    have hratio_true :
        pushforward (F ×ˢ F) (prodDist P Q)
          (fun p => (decide (i ∈ p.1 ∪ p.2), (pref p.1, pref p.2))) (true, (a, b)) /
        (pA a * qB b) = 1 - xA a * yB b := by
      rw [← hratio_false]
      have : pushforward (F ×ˢ F) (prodDist P Q)
          (fun p => (decide (i ∈ p.1 ∪ p.2), (pref p.1, pref p.2))) (true, (a, b)) =
          pA a * qB b - pushforward (F ×ˢ F) (prodDist P Q)
            (fun p => (decide (i ∈ p.1 ∪ p.2), (pref p.1, pref p.2))) (false, (a, b)) := by
        linarith
      rw [this, sub_div, div_self hab]
    rw [hratio_false, hratio_true]
    rfl

/-- Exact coordinate conditional entropy of a single distribution `P` in terms of `binEnt (xA a)`. -/
lemma condEntropy_coord_eq_sum_binEnt {n : ℕ}
    (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ) (_hP : IsProbDist F P) (i : Fin n) :
    let pref := finPrefix i.val
    let pA := pushforward F P pref
    let xA := fun a => pushforward F P (fun A => (decide (i ∈ A), pref A)) (false, a) / pA a
    condEntropy F P (fun A => decide (i ∈ A)) pref =
      ∑ a ∈ F.image pref, pA a * binEnt (xA a) := by
  intro pref pA xA
  unfold condEntropy
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  change (if pA a = 0 then 0 else pA a * _) = pA a * binEnt (xA a)
  by_cases hpa : pA a = 0
  · simp [hpa]
  · simp only [hpa, ↓reduceIte]
    congr 1
    have hsub : F.image (fun A => decide (i ∈ A)) ⊆ ({false, true} : Finset Bool) := by
      intro c _; cases c <;> simp
    have hsum_bool :
        ∑ c ∈ F.image (fun A => decide (i ∈ A)),
          entTerm (pushforward F P (fun A => (decide (i ∈ A), pref A)) (c, a) / pA a) =
        ∑ c ∈ ({false, true} : Finset Bool),
          entTerm (pushforward F P (fun A => (decide (i ∈ A), pref A)) (c, a) / pA a) := by
      apply Finset.sum_subset hsub
      intro c _ hc
      have hemp : F.filter (fun A => (decide (i ∈ A), pref A) = (c, a)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro A hA hAe
        exact hc (Finset.mem_image.mpr ⟨A, hA, (Prod.mk.inj hAe).1⟩)
      unfold pushforward
      rw [hemp]
      simp [entTerm_zero]
    rw [hsum_bool, Finset.sum_pair (by decide : false ≠ true)]
    have htot :
        pushforward F P (fun A => (decide (i ∈ A), pref A)) (false, a) +
        pushforward F P (fun A => (decide (i ∈ A), pref A)) (true, a) = pA a := by
      unfold pA pushforward
      rw [← Finset.sum_union]
      · congr 1
        ext A
        simp only [Finset.mem_union, Finset.mem_filter, Prod.mk.injEq,
          decide_eq_false_iff_not, decide_eq_true_eq]
        tauto
      · rw [Finset.disjoint_filter]
        intro A _ h1 h2
        simp only [Prod.mk.injEq] at h1 h2
        exact Bool.false_ne_true (h1.1.symm.trans h2.1)
    have htrue : pushforward F P (fun A => (decide (i ∈ A), pref A)) (true, a) / pA a =
        1 - xA a := by
      simp only [xA]
      have : pushforward F P (fun A => (decide (i ∈ A), pref A)) (true, a) =
          pA a - pushforward F P (fun A => (decide (i ∈ A), pref A)) (false, a) := by linarith
      rw [this, sub_div, div_self hpa]
    rw [htrue]
    rfl

/-- **Coordinate-Level Union Entropy Lower Bound (`H(A ∪ B) ≥ ∑_i E[h(x_i(a) * y_i(b))]`)**:
Works for ANY two independent distributions `P, Q` on a union-closed family `F`
(uniform i.i.d. OR asymmetric tilted `P_0, P_β` from Blueprint §4!). -/
theorem entropy_union_ge_sum_expected_binEnt {n : ℕ}
    (F : Finset (Finset (Fin n))) (huc : IsUnionClosed F)
    (P Q : Finset (Fin n) → ℝ) (hP : IsProbDist F P) (hQ : IsProbDist F Q) :
    let pref := fun i : Fin n => finPrefix i.val
    let pA := fun i : Fin n => pushforward F P (pref i)
    let qB := fun i : Fin n => pushforward F Q (pref i)
    let xA := fun (i : Fin n) a =>
      pushforward F P (fun A => (decide (i ∈ A), pref i A)) (false, a) / pA i a
    let yB := fun (i : Fin n) b =>
      pushforward F Q (fun B => (decide (i ∈ B), pref i B)) (false, b) / qB i b
    ∑ i : Fin n, ∑ a ∈ F.image (pref i), ∑ b ∈ F.image (pref i),
        pA i a * qB i b * binEnt (xA i a * yB i b) ≤
      entropy F (unionDist F P Q) := by
  intro pref pA qB xA yB
  have hprod := isProbDist_prodDist F P Q hP hQ
  have hunion := isProbDist_unionDist F huc P Q hP hQ
  rw [entropy_finset_eq_sum_condEntropy F (unionDist F P Q) hunion]
  apply Finset.sum_le_sum
  intro i _
  -- Step 1: Identify `condEntropy F (unionDist F P Q) (i ∈ ·) (pref i)` with
  -- `condEntropy (F ×ˢ F) (prodDist P Q) (i ∈ p.1 ∪ p.2) (pref i (p.1 ∪ p.2))`
  have hpush_eq :
      condEntropy F (unionDist F P Q) (fun S => decide (i ∈ S)) (pref i) =
      condEntropy (F ×ˢ F) (prodDist P Q)
        (fun p => decide (i ∈ p.1 ∪ p.2)) (fun p => pref i (p.1 ∪ p.2)) := by
    have hmaps : ∀ p ∈ F ×ˢ F, prodDist P Q p ≠ 0 → p.1 ∪ p.2 ∈ F := fun p hp _ =>
      huc p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
    -- Use `rvEntropy_pair_eq_add_condEntropy` on both sides!
    have h1 := rvEntropy_pair_eq_add_condEntropy F (unionDist F P Q)
      (fun S => decide (i ∈ S)) (pref i) hunion
    have h2 := rvEntropy_pair_eq_add_condEntropy (F ×ˢ F) (prodDist P Q)
      (fun p => decide (i ∈ p.1 ∪ p.2)) (fun p => pref i (p.1 ∪ p.2)) hprod
    have hrv_eq : ∀ {β : Type} [DecidableEq β] (f : Finset (Fin n) → β),
        rvEntropy F (unionDist F P Q) f =
        rvEntropy (F ×ˢ F) (prodDist P Q) (fun p => f (p.1 ∪ p.2)) := by
      intro β _ f
      have hsub : (F ×ˢ F).image (fun p => f (p.1 ∪ p.2)) ⊆ F.image f := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
        exact Finset.mem_image_of_mem f (huc p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2)
      rw [rvEntropy_eq_of_subset (F ×ˢ F) (F.image f) (prodDist P Q) _ hsub]
      unfold rvEntropy entropy
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      have hpf := sum_pushforward_mul (F ×ˢ F) F (prodDist P Q) (fun p => p.1 ∪ p.2)
        (fun S => if f S = b then (1 : ℝ) else 0) hmaps
      have hL : pushforward F (unionDist F P Q) f b =
          ∑ S ∈ F, pushforward (F ×ˢ F) (prodDist P Q) (fun p => p.1 ∪ p.2) S * (if f S = b then 1 else 0) := by
        unfold unionDist
        rw [pushforward, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro S _; by_cases h : f S = b <;> simp [h]
      have hR : pushforward (F ×ˢ F) (prodDist P Q) (fun p => f (p.1 ∪ p.2)) b =
          ∑ p ∈ F ×ˢ F, prodDist P Q p * (if f (p.1 ∪ p.2) = b then 1 else 0) := by
        rw [pushforward, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro p _; by_cases h : f (p.1 ∪ p.2) = b <;> simp [h]
      rw [hL, hR, hpf]
    have hpair := hrv_eq (β := Bool × Finset (Fin n)) (fun S => (decide (i ∈ S), pref i S))
    have hbase := hrv_eq (β := Finset (Fin n)) (pref i)
    linarith
  rw [hpush_eq]
  -- Step 2: `pref i (p.1 ∪ p.2) = pref i p.1 ∪ pref i p.2`, so conditioning on `(pref i p.1, pref i p.2)` reduces entropy!
  have hfac : ∀ p ∈ F ×ˢ F, pref i (p.1 ∪ p.2) = pref i p.1 ∪ pref i p.2 := by
    intro p _
    ext j
    simp [pref, finPrefix, Finset.mem_filter, Finset.mem_union]
    tauto
  have hcond := condEntropy_le_condEntropy_of_factor (F ×ˢ F) (prodDist P Q)
    (fun p => decide (i ∈ p.1 ∪ p.2))
    (fun p => pref i (p.1 ∪ p.2))
    (fun p => (pref i p.1, pref i p.2))
    (fun q => q.1 ∪ q.2) hfac hprod
  rw [condEntropy_union_coord_eq F P Q hP hQ i] at hcond
  exact hcond

/-- Helper: expectation of `x_i(a) = P(i ∉ A | A_{<i} = a)` equals `P(i ∉ A)`. -/
lemma expected_absent_eq {n : ℕ}
    (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ) (hP : IsProbDist F P) (i : Fin n) :
    let pref := finPrefix i.val
    let pA := pushforward F P pref
    let xA := fun a => pushforward F P (fun A => (decide (i ∈ A), pref A)) (false, a) / pA a
    ∑ a ∈ F.image pref, pA a * xA a = pushforward F P (fun A => decide (i ∈ A)) false := by
  intro pref pA xA
  have hterm : ∀ a ∈ F.image pref,
      pA a * xA a = pushforward F P (fun A => (decide (i ∈ A), pref A)) (false, a) := by
    intro a _
    by_cases hpa : pA a = 0
    · simp only [hpa, zero_mul]
      have hle : pushforward F P (fun A => (decide (i ∈ A), pref A)) (false, a) ≤ pA a :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun A hA => by
            simp only [Finset.mem_filter, Prod.mk.injEq] at hA ⊢
            exact ⟨hA.1, hA.2.2⟩)
          (fun A hA _ => hP.1 A (Finset.mem_filter.mp hA).1)
      have hge := pushforward_nonneg hP.1 (fun A => (decide (i ∈ A), pref A)) (false, a)
      linarith
    · exact mul_div_cancel₀ _ hpa
  rw [Finset.sum_congr rfl hterm]
  have h1 := sum_pushforward_mul (F.filter (fun A => decide (i ∈ A) = false)) (F.image pref) P pref
    (fun _ => 1) (fun A hA _ => Finset.mem_image_of_mem pref (Finset.mem_filter.mp hA).1)
  simp only [mul_one] at h1
  have hcongr : ∑ a ∈ F.image pref, pushforward F P (fun A => (decide (i ∈ A), pref A)) (false, a) =
      ∑ a ∈ F.image pref, pushforward (F.filter (fun A => decide (i ∈ A) = false)) P pref a := by
    apply Finset.sum_congr rfl
    intro a _
    unfold pushforward
    congr 1; ext A; simp [Finset.mem_filter, Prod.mk.injEq, and_assoc]
  rw [hcongr, h1]
  rfl

/-- Under uniform distribution on `F`, `P(i ∉ A) = 1 - elementFreq F i`. -/
lemma pushforward_uniform_false_eq {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (hne : F.Nonempty) (i : α) :
    pushforward F (fun _ => (F.card : ℝ)⁻¹) (fun A => decide (i ∈ A)) false =
      1 - elementFreq F i := by
  have hcard : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr hne
  unfold pushforward elementFreq
  rw [Finset.sum_const, nsmul_eq_mul]
  have hpart : (F.filter (fun A => decide (i ∈ A) = false)).card +
      (F.filter (fun A => i ∈ A)).card = F.card := by
    have hdisj : Disjoint (F.filter (fun A => decide (i ∈ A) = false))
        (F.filter (fun A => i ∈ A)) := by
      rw [Finset.disjoint_filter]
      intro A _ h1 h2
      simp [h2] at h1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext A
    simp only [Finset.mem_union, Finset.mem_filter, decide_eq_false_iff_not]
    tauto
  have hpartR : ((F.filter (fun A => decide (i ∈ A) = false)).card : ℝ) +
      ((F.filter (fun A => i ∈ A)).card : ℝ) = (F.card : ℝ) := by exact_mod_cast hpart
  field_simp [hcard.ne']
  linarith

/-- Helper: conditional probability `xA a ∈ [0, 1]`. -/
lemma condProb_mem_Icc {n : ℕ}
    (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ) (hP : IsProbDist F P)
    (i : Fin n) (a : Finset (Fin n)) :
    let pref := finPrefix i.val
    let pA := pushforward F P pref
    let xA := pushforward F P (fun A => (decide (i ∈ A), pref A)) (false, a) / pA a
    0 ≤ xA ∧ xA ≤ 1 := by
  intro pref pA xA
  constructor
  · exact div_nonneg (pushforward_nonneg hP.1 _ (false, a)) (pushforward_nonneg hP.1 pref a)
  · by_cases hpa : pA a = 0
    · simp [xA, hpa]
    · have hpos : 0 < pA a := lt_of_le_of_ne (pushforward_nonneg hP.1 pref a) (Ne.symm hpa)
      rw [div_le_one hpos]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun A hA => by
          simp only [Finset.mem_filter, Prod.mk.injEq] at hA ⊢
          exact ⟨hA.1, hA.2.2⟩)
        (fun A hA _ => hP.1 A (Finset.mem_filter.mp hA).1)

/-- Lifting an arbitrary union-closed family on `{α}` with a nonempty set to `Fin n` preserves
`IsUnionClosed`, `HasNonemptySet`, and `elementFreq`. -/
lemma lift_to_fin_equiv {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (huc : IsUnionClosed F) (hne : HasNonemptySet F) :
    ∃ (n : ℕ) (_hn : 0 < n) (e : Fin n ↪ α) (F' : Finset (Finset (Fin n))),
      IsUnionClosed F' ∧ HasNonemptySet F' ∧ F'.card = F.card ∧
      ∀ i : Fin n, elementFreq F' i = elementFreq F (e i) := by
  let U : Finset α := F.biUnion id
  obtain ⟨S₀, hS₀F, x₀, hx₀S₀⟩ := hne
  have hU_ne : U.Nonempty := ⟨x₀, Finset.mem_biUnion.mpr ⟨S₀, hS₀F, hx₀S₀⟩⟩
  let n := U.card
  have hn : 0 < n := Finset.card_pos.mpr hU_ne
  let eqv : Fin n ≃ U := ((Fintype.equivFin U).trans (finCongr (Fintype.card_coe U))).symm
  let e : Fin n ↪ α := ⟨fun i => (eqv i).val, fun _ _ h => eqv.injective (Subtype.ext h)⟩
  let pull : Finset α → Finset (Fin n) := fun S => Finset.univ.filter (fun i => e i ∈ S)
  let F' : Finset (Finset (Fin n)) := F.image pull
  have hpull_inj : ∀ A ∈ F, ∀ B ∈ F, pull A = pull B → A = B := by
    intro A hA B hB hAB
    ext x
    constructor
    · intro hxA
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩
      let i := eqv.symm ⟨x, hxU⟩
      have hei : e i = x := by change (eqv (eqv.symm ⟨x, hxU⟩)).val = x; simp
      have hiA : i ∈ pull A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei.symm ▸ hxA⟩
      rw [hAB] at hiA
      exact hei ▸ (Finset.mem_filter.mp hiA).2
    · intro hxB
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩
      let i := eqv.symm ⟨x, hxU⟩
      have hei : e i = x := by change (eqv (eqv.symm ⟨x, hxU⟩)).val = x; simp
      have hiB : i ∈ pull B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei.symm ▸ hxB⟩
      rw [← hAB] at hiB
      exact hei ▸ (Finset.mem_filter.mp hiB).2
  have hpull_union : ∀ A B : Finset α, pull (A ∪ B) = pull A ∪ pull B := by
    intro A B; ext i; simp [pull, Finset.mem_filter, Finset.mem_union]
  refine ⟨n, hn, e, F', ?_, ?_, ?_, ?_⟩
  · intro A' hA' B' hB'
    rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    rw [← hpull_union]
    exact Finset.mem_image_of_mem pull (huc A hA B hB)
  · refine ⟨pull S₀, Finset.mem_image_of_mem pull hS₀F, ?_⟩
    have hx₀U : x₀ ∈ U := Finset.mem_biUnion.mpr ⟨S₀, hS₀F, hx₀S₀⟩
    refine ⟨eqv.symm ⟨x₀, hx₀U⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have he0 : e (eqv.symm ⟨x₀, hx₀U⟩) = x₀ := by change (eqv (eqv.symm ⟨x₀, hx₀U⟩)).val = x₀; simp
    rwa [he0]
  · exact Finset.card_image_of_injOn (fun A hA B hB h => hpull_inj A hA B hB h)
  · intro i
    unfold elementFreq
    have hcard_eq : F'.card = F.card :=
      Finset.card_image_of_injOn (fun A hA B hB h => hpull_inj A hA B hB h)
    have hfilt_eq : F'.filter (fun S' => i ∈ S') = (F.filter (fun S => e i ∈ S)).image pull := by
      ext S'
      simp only [F', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨S, hSF, rfl⟩, hiS⟩
        exact ⟨S, ⟨hSF, (Finset.mem_filter.mp hiS).2⟩, rfl⟩
      · rintro ⟨S, ⟨hSF, heiS⟩, rfl⟩
        exact ⟨⟨S, hSF, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ i, heiS⟩⟩
    rw [hcard_eq, hfilt_eq, Finset.card_image_of_injOn
      (fun A hA B hB h => hpull_inj A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 h)]

/-- **Master Reduction 1 (Product-Weighted Bivariate Entropy Inequality)**:
Covers Gilmer–Sawin–AHS–Chase–Lovett–Pebody–Boppana (`κ = φ/2`, `c = (3 - √5)/2`) and any
product-weighted single-coordinate improvement!
If `κ > 0`, `c ∈ (0, 1)`, `2 * κ * (1 - c) ≥ 1`, and
`∀ x y ∈ [0, 1], binEnt (x * y) ≥ κ * (y * binEnt x + x * binEnt y)`,
then every finite union-closed family `F` with a nonempty set has an element of frequency `≥ c`. -/
theorem master_product_weighted_reduction {α : Type*} [DecidableEq α]
    {κ c : ℝ} (hκ : 0 < κ) (hc1 : c ≤ 1) (hthresh : 1 ≤ 2 * κ * (1 - c))
    (hineq : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      κ * (y * binEnt x + x * binEnt y) ≤ binEnt (x * y))
    (F : Finset (Finset α)) (huc : IsUnionClosed F) (hne : HasNonemptySet F) :
    ∃ x, c ≤ elementFreq F x := by
  obtain ⟨n, _hn, e, F', huc', hne', _, hfreq⟩ := lift_to_fin_equiv F huc hne
  suffices hex : ∃ i : Fin n, c ≤ elementFreq F' i by
    obtain ⟨i, hi⟩ := hex
    exact ⟨e i, (hfreq i) ▸ hi⟩
  have hF'_ne : F'.Nonempty := by
    obtain ⟨S, hSF', _⟩ := hne'; exact ⟨S, hSF'⟩
  -- Handle `|F'| = 1`: the single nonempty set has an element with frequency `1 ≥ c`.
  by_cases hcard1 : F'.card ≤ 1
  · obtain ⟨S, hSF', i, hiS⟩ := hne'
    refine ⟨i, ?_⟩
    have hcard_eq : F'.card = 1 := le_antisymm hcard1 (Finset.card_pos.mpr hF'_ne)
    have hS_eq : F' = {S} := Finset.card_eq_one.mp hcard_eq |>.elim (fun T hT => by
      rw [hT] at hSF'; rw [Finset.mem_singleton.mp hSF']; exact hT)
    have hf : elementFreq F' i = 1 := by
      unfold elementFreq
      rw [hS_eq, Finset.filter_singleton, ite_eq_left hiS]
      simp
    linarith
  · -- `|F'| ≥ 2`, so `H(U) = log |F'| > 0`.
    have hcard2 : 2 ≤ F'.card := by omega
    by_contra hall
    have hlt : ∀ i : Fin n, elementFreq F' i < c := fun i => not_le.mp (fun h => hall ⟨i, h⟩)
    let U : Finset (Fin n) → ℝ := fun _ => (F'.card : ℝ)⁻¹
    have hU : IsProbDist F' U := isProbDist_uniform F' hF'_ne
    have hH_pos : 0 < entropy F' U := by
      rw [entropy_uniform F' hF'_ne]
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < F'.card))
    have hupper := entropy_union_le_log_card F' huc' U U hU hU
    have hlower := entropy_union_ge_sum_expected_binEnt F' huc' U U hU hU
    rw [← entropy_uniform F' hF'_ne] at hupper
    -- Bound each coordinate `i` from below by `2 * κ * (1 - elementFreq F' i) * H(A_i | A_{<i})`:
    have hcoord : ∀ i : Fin n,
        2 * κ * (1 - elementFreq F' i) *
          condEntropy F' U (fun A => decide (i ∈ A)) (finPrefix i.val) ≤
        ∑ a ∈ F'.image (finPrefix i.val), ∑ b ∈ F'.image (finPrefix i.val),
          pushforward F' U (finPrefix i.val) a * pushforward F' U (finPrefix i.val) b *
          binEnt ((pushforward F' U (fun A => (decide (i ∈ A), finPrefix i.val A)) (false, a) /
              pushforward F' U (finPrefix i.val) a) *
            (pushforward F' U (fun B => (decide (i ∈ B), finPrefix i.val B)) (false, b) /
              pushforward F' U (finPrefix i.val) b)) := by
      intro i
      let pref : Finset (Fin n) → Finset (Fin n) := finPrefix i.val
      let pA := pushforward F' U pref
      let xA := fun a => pushforward F' U (fun A => (decide (i ∈ A), pref A)) (false, a) / pA a
      have hexp := expected_absent_eq F' U hU i
      have hunif := pushforward_uniform_false_eq F' hF'_ne i
      have hcond_eq := condEntropy_coord_eq_sum_binEnt F' U hU i
      calc
        2 * κ * (1 - elementFreq F' i) *
            condEntropy F' U (fun A => decide (i ∈ A)) pref
            = 2 * κ * (∑ b ∈ F'.image pref, pA b * xA b) *
                (∑ a ∈ F'.image pref, pA a * binEnt (xA a)) := by
              rw [hcond_eq, ← hunif, ← hexp]
        _ = ∑ a ∈ F'.image pref, ∑ b ∈ F'.image pref,
              pA a * pA b * (κ * (xA b * binEnt (xA a) + xA a * binEnt (xA b))) := by
              have hsym : ∑ a ∈ F'.image pref, ∑ b ∈ F'.image pref,
                  pA a * pA b * (xA b * binEnt (xA a)) =
                  (∑ b ∈ F'.image pref, pA b * xA b) * (∑ a ∈ F'.image pref, pA a * binEnt (xA a)) := by
                rw [Finset.sum_mul]
                trans (∑ b ∈ F'.image pref, ∑ a ∈ F'.image pref, (pA b * xA b) * (pA a * binEnt (xA a)))
                · rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro b _
                  apply Finset.sum_congr rfl; intro a _; ring
                · apply Finset.sum_congr rfl; intro b _; rw [← Finset.mul_sum]
              have hsym2 : ∑ a ∈ F'.image pref, ∑ b ∈ F'.image pref,
                  pA a * pA b * (xA a * binEnt (xA b)) =
                  (∑ b ∈ F'.image pref, pA b * xA b) * (∑ a ∈ F'.image pref, pA a * binEnt (xA a)) := by
                rw [Finset.sum_comm]
                convert hsym using 2 with a _
                apply Finset.sum_congr rfl; intro b _; ring
              have hexp_sum : ∑ a ∈ F'.image pref, ∑ b ∈ F'.image pref,
                  pA a * pA b * (κ * (xA b * binEnt (xA a) + xA a * binEnt (xA b))) =
                  κ * ((∑ a ∈ F'.image pref, ∑ b ∈ F'.image pref, pA a * pA b * (xA b * binEnt (xA a))) +
                    (∑ a ∈ F'.image pref, ∑ b ∈ F'.image pref, pA a * pA b * (xA a * binEnt (xA b)))) := by
                rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro a _
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro b _; ring
              rw [hexp_sum, hsym, hsym2]
              ring
        _ ≤ ∑ a ∈ F'.image pref, ∑ b ∈ F'.image pref, pA a * pA b * binEnt (xA a * xA b) := by
              apply Finset.sum_le_sum; intro a _
              apply Finset.sum_le_sum; intro b _
              have hx := condProb_mem_Icc F' U hU i a
              have hy := condProb_mem_Icc F' U hU i b
              exact mul_le_mul_of_nonneg_left
                (hineq (xA a) (xA b) hx.1 hx.2 hy.1 hy.2)
                (mul_nonneg (pushforward_nonneg hU.1 pref a) (pushforward_nonneg hU.1 pref b))
    -- Now since `2 * κ * (1 - elementFreq F' i) > 1` for EVERY `i` and `∑_i H_i = H(U) > 0`,
    -- `∑_i 2 * κ * (1 - p_i) * H_i > H(U)`, contradicting `H(U ∪ U') ≤ H(U)`!
    have hH_sum := entropy_finset_eq_sum_condEntropy F' U hU
    have hterm_ge : ∀ i : Fin n,
        condEntropy F' U (fun A => decide (i ∈ A)) (finPrefix i.val) ≤
        2 * κ * (1 - elementFreq F' i) *
          condEntropy F' U (fun A => decide (i ∈ A)) (finPrefix i.val) := by
      intro i
      have hfactor : 1 < 2 * κ * (1 - elementFreq F' i) := by
        have := hlt i; nlinarith
      have hnn : 0 ≤ condEntropy F' U (fun A => decide (i ∈ A)) (finPrefix i.val) := by
        rw [condEntropy_coord_eq_sum_binEnt F' U hU i]
        apply Finset.sum_nonneg; intro a _
        have hx := condProb_mem_Icc F' U hU i a
        exact mul_nonneg (pushforward_nonneg hU.1 _ a) (binEnt_nonneg hx.1 hx.2)
      nlinarith
    have hex_pos : ∃ i : Fin n, 0 < condEntropy F' U (fun A => decide (i ∈ A)) (finPrefix i.val) := by
      by_contra hno
      have hle0 : entropy F' U ≤ 0 := by
        rw [hH_sum]
        exact Finset.sum_nonpos (fun i _ => by by_contra hp; exact hno ⟨i, not_le.mp hp⟩)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_pos
    have hstrict_i0 :
        condEntropy F' U (fun A => decide (i₀ ∈ A)) (finPrefix i₀.val) <
        2 * κ * (1 - elementFreq F' i₀) *
          condEntropy F' U (fun A => decide (i₀ ∈ A)) (finPrefix i₀.val) := by
      have hfactor : 1 < 2 * κ * (1 - elementFreq F' i₀) := by
        have := hlt i₀; nlinarith
      nlinarith
    have hstrict_sum :
        entropy F' U <
        ∑ i : Fin n, 2 * κ * (1 - elementFreq F' i) *
          condEntropy F' U (fun A => decide (i ∈ A)) (finPrefix i.val) := by
      rw [hH_sum]
      exact Finset.sum_lt_sum (fun i _ => hterm_ge i) ⟨i₀, Finset.mem_univ i₀, hstrict_i0⟩
    have htot := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hcoord i)
    linarith

/-! ### Section 4B: KL Divergence & Yang–Zhang (`hexagon:2612.01413v1`) Conditioned-Resampling Identity -/

/-- Relative entropy (KL divergence) `D(p ‖ q) = ∑_{i ∈ s, p i > 0} p i * log (p i / q i)` (in nats). -/
noncomputable def klDiv {ι : Type*} (s : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, if p i = 0 then 0 else p i * Real.log (p i / q i)

/-- **Non-negativity of KL Divergence (`D(p ‖ q) ≥ 0`)**, immediate from `gibbs_ineq`. -/
theorem klDiv_nonneg {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : IsProbDist s p) (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq_sum : ∑ i ∈ s, q i ≤ 1)
    (habs : ∀ i ∈ s, 0 < p i → 0 < q i) :
    0 ≤ klDiv s p q := by
  have hg := gibbs_ineq s p q hp hq0 hq_sum habs
  have heq : klDiv s p q = (∑ i ∈ s, if p i = 0 then 0 else -p i * Real.log (q i)) - entropy s p := by
    unfold klDiv entropy
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h0 : p i = 0
    · simp [h0, entTerm_zero]
    · have hppos : 0 < p i := lt_of_le_of_ne (hp.1 i hi) (Ne.symm h0)
      have hqpos : 0 < q i := habs i hi hppos
      simp only [h0, ↓reduceIte, entTerm_eq_of_pos hppos, Real.log_div hppos.ne' hqpos.ne']
      ring
  linarith

/-- Entropy of an independent product distribution is the sum of the marginal entropies:
`H(P ⊗ Q) = H(P) + H(Q)`. -/
theorem entropy_prod_eq_add {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (P : α → ℝ) (Q : β → ℝ)
    (hP : IsProbDist s P) (hQ : IsProbDist t Q) :
    entropy (s ×ˢ t) (fun p => P p.1 * Q p.2) = entropy s P + entropy t Q := by
  unfold entropy
  rw [Finset.sum_product]
  have hterm : ∀ a ∈ s, ∀ b ∈ t,
      entTerm (P a * Q b) = Q b * entTerm (P a) + P a * entTerm (Q b) := by
    intro a ha b hb
    by_cases hPa : P a = 0
    · simp [hPa, entTerm_zero]
    · by_cases hQb : Q b = 0
      · simp [hQb, entTerm_zero]
      · have hPa_pos : 0 < P a := lt_of_le_of_ne (hP.1 a ha) (Ne.symm hPa)
        have hQb_pos : 0 < Q b := lt_of_le_of_ne (hQ.1 b hb) (Ne.symm hQb)
        rw [entTerm_eq_of_pos (mul_pos hPa_pos hQb_pos), entTerm_eq_of_pos hPa_pos,
          entTerm_eq_of_pos hQb_pos, Real.log_mul hPa_pos.ne' hQb_pos.ne']
        ring
  calc
    ∑ a ∈ s, ∑ b ∈ t, entTerm (P a * Q b)
        = ∑ a ∈ s, ∑ b ∈ t, (Q b * entTerm (P a) + P a * entTerm (Q b)) :=
          Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hterm a ha b hb))
    _ = (∑ a ∈ s, ∑ b ∈ t, Q b * entTerm (P a)) + (∑ a ∈ s, ∑ b ∈ t, P a * entTerm (Q b)) := by
          simp_rw [Finset.sum_add_distrib]
    _ = (∑ a ∈ s, entTerm (P a)) + (∑ b ∈ t, entTerm (Q b)) := by
          congr 1
          · apply Finset.sum_congr rfl; intro a _
            rw [← Finset.sum_mul, hQ.2, one_mul]
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro b _
            rw [← Finset.sum_mul, hP.2, one_mul]

/-- If `Z = f ∘ X` is a deterministic function of `X`, then `H(X, Z) = H(X)`. -/
lemma rvEntropy_pair_of_deterministic {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (w : α → ℝ) (X : α → β) (f : β → γ) :
    rvEntropy s w (fun a => (X a, f (X a))) = rvEntropy s w X := by
  have hinj : Function.Injective (fun b : β => (b, f b)) := fun _ _ h => (Prod.mk.inj h).1
  exact rvEntropy_comp_injective s w X (fun b => (b, f b)) hinj

/-- **General `K`-Draw Conditional-Resampling Entropy Identity** (generalizes Yang–Zhang
`hexagon:2612.01413v1` Eq. (2.3) to arbitrary `K` independent conditional draws `D = (D_1, ..., D_K)`
from `L(X | Z, G)` where `Z = f(X)` and `Z' = f'(D)`):
If `(Z', G')` has the same entropy as `(f(X), G)` and `H(D | Z', G') = K * H(X | Z, G)`, then:
`H(D, G') = K * H(X) + K * H(G | X) - (K - 1) * H(Z) - (K - 1) * H(G | Z)`.
For Yang–Zhang (`K = 2`, `X = (X_1, X_2)` independent copies with `H(X) = 2 H(X_1)`), this gives
`H(A_1, A_2, B_1, B_2, G) = 4 H(X_1) + 2 H(G | X_1, X_2) - H(Z) - H(G | Z)`. -/
theorem entropy_cond_resampling_k {α β β' γ δ Ω : Type*}
    [DecidableEq β] [DecidableEq β'] [DecidableEq γ] [DecidableEq δ] [DecidableEq Ω]
    (s : Finset α) (w : α → ℝ) (hw : IsProbDist s w)
    (X : α → β) (G : α → γ) (f : β → δ)
    (s' : Finset Ω) (w' : Ω → ℝ) (hw' : IsProbDist s' w')
    (D : Ω → β') (G' : Ω → γ) (Z' : Ω → δ) (f' : β' → δ)
    (hZ'_det : ∀ ω ∈ s', Z' ω = f' (D ω))
    (K : ℝ)
    (hZG_same : rvEntropy s' w' (fun ω => (Z' ω, G' ω)) = rvEntropy s w (fun a => (f (X a), G a)))
    (hcond_k : condEntropy s' w' D (fun ω => (Z' ω, G' ω)) =
      K * condEntropy s w X (fun a => (f (X a), G a))) :
    rvEntropy s' w' (fun ω => (D ω, G' ω)) =
      K * rvEntropy s w X + K * condEntropy s w G X -
      (K - 1) * rvEntropy s w (fun a => f (X a)) -
      (K - 1) * condEntropy s w G (fun a => f (X a)) := by
  have hL1 : rvEntropy s' w' (fun ω => (D ω, (Z' ω, G' ω))) = rvEntropy s' w' (fun ω => (D ω, G' ω)) := by
    let g : β' × γ → β' × (δ × γ) := fun p => (p.1, (f' p.1, p.2))
    have hinj : Function.Injective g := by
      intro p₁ p₂ h
      simp only [g, Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.2
    have hcongr : rvEntropy s' w' (fun ω => (D ω, (Z' ω, G' ω))) =
        rvEntropy s' w' (g ∘ fun ω => (D ω, G' ω)) := by
      unfold rvEntropy entropy
      have himg : s'.image (fun ω => (D ω, (Z' ω, G' ω))) =
          s'.image (g ∘ fun ω => (D ω, G' ω)) := by
        apply Finset.image_congr
        intro ω hω
        simp [g, hZ'_det ω hω]
      rw [himg]
      apply Finset.sum_congr rfl
      intro p _
      unfold pushforward
      congr 2
      ext ω
      simp only [Finset.mem_filter, Function.comp_apply, g]
      constructor <;> rintro ⟨hω, heq⟩ <;> exact ⟨hω, by simpa [hZ'_det ω hω] using heq⟩
    rw [hcongr, rvEntropy_comp_injective s' w' (fun ω => (D ω, G' ω)) g hinj]
  have hL2 := rvEntropy_pair_eq_add_condEntropy s' w' D (fun ω => (Z' ω, G' ω)) hw'
  have hXG_pair : rvEntropy s w (fun a => (X a, (f (X a), G a))) = rvEntropy s w (fun a => (G a, X a)) := by
    let g : γ × β → β × (δ × γ) := fun p => (p.2, (f p.2, p.1))
    have hinj : Function.Injective g := by
      intro p₁ p₂ h; simp only [g, Prod.mk.injEq] at h; exact Prod.ext h.2.2 h.1
    exact rvEntropy_comp_injective s w (fun a => (G a, X a)) g hinj
  have hZG_swap : rvEntropy s w (fun a => (f (X a), G a)) = rvEntropy s w (fun a => (G a, f (X a))) :=
    rvEntropy_comp_injective s w (fun a => (G a, f (X a))) Prod.swap Prod.swap_injective
  have hR1 := rvEntropy_pair_eq_add_condEntropy s w X (fun a => (f (X a), G a)) hw
  have hR2 := rvEntropy_pair_eq_add_condEntropy s w G X hw
  have hR3 := rvEntropy_pair_eq_add_condEntropy s w G (fun a => f (X a)) hw
  have hcond_sub : condEntropy s w X (fun a => (f (X a), G a)) =
      rvEntropy s w X + condEntropy s w G X -
      (rvEntropy s w (fun a => f (X a)) + condEntropy s w G (fun a => f (X a))) := by
    linarith
  rw [← hL1, hL2, hZG_same, hcond_k, hcond_sub, hZG_swap, hR3]
  ring

/-- **Yang–Zhang (`hexagon:2612.01413v1`) Multi-Union Contradiction Master Reduction**:
For ANY finite union-closed family `F`, ANY `R` union distributions `U_1, ..., U_R` each supported
on `F`, and nonnegative weights `c : Fin R → ℝ`:
`(∑ r, c r) * log |F| < ∑ r, c r * H(U_r)` is impossible!
In particular, Yang–Zhang Eq. (1.1) `∑_{i,j} H(U_{ij}) + 3 H(Z) > 7 H(X)` forces a contradiction
for uniform `X` on `F` (`|F| ≥ 2`). -/
theorem master_multi_union_contradiction {α : Type*} [DecidableEq α] {R : ℕ}
    (F : Finset (Finset α)) (U : Fin R → Finset α → ℝ) (hU : ∀ r, IsProbDist F (U r))
    (c : Fin R → ℝ) (hc : ∀ r, 0 ≤ c r)
    (hstrict : (∑ r : Fin R, c r) * Real.log (F.card : ℝ) < ∑ r : Fin R, c r * entropy F (U r)) :
    False := by
  have hle : ∑ r : Fin R, c r * entropy F (U r) ≤ (∑ r : Fin R, c r) * Real.log (F.card : ℝ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro r _
    exact mul_le_mul_of_nonneg_left (entropy_le_log_card F (U r) (hU r)) (hc r)
  linarith

/-! ### Section 5: Zero-Calculus `atanh` Series & Concavity of `g(x) = h(x)/x` -/

/-- Elementary telescoping power-sum sandwich:
`(m + 1) * a^m ≤ (a + 1)^(m + 1) - a^(m + 1) ≤ (m + 1) * (a + 1)^m` for `a ≥ 0`. -/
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
        apply Finset.sum_le_sum
        intro r hr
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h1 : a ^ r ≤ (a + 1) ^ r := pow_le_pow_left₀ ha (by linarith) r
        have h2 : a ^ r * a ^ (m - r) = a ^ m := by
          rw [← pow_add, Nat.add_sub_cancel' hrm]
        have h3 : a ^ r * a ^ (m - r) ≤ (a + 1) ^ r * a ^ (m - r) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg ha _)
        linarith
  · calc
      ∑ r ∈ Finset.range (m + 1), (a + 1) ^ r * a ^ (m - r)
          ≤ ∑ _r ∈ Finset.range (m + 1), (a + 1) ^ m := by
            apply Finset.sum_le_sum
            intro r hr
            have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have h1 : a ^ (m - r) ≤ (a + 1) ^ (m - r) := pow_le_pow_left₀ ha (by linarith) _
            have h2 : (a + 1) ^ r * (a + 1) ^ (m - r) = (a + 1) ^ m := by
              rw [← pow_add, Nat.add_sub_cancel' hrm]
            have h3 : (a + 1) ^ r * a ^ (m - r) ≤ (a + 1) ^ r * (a + 1) ^ (m - r) :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) _)
            linarith
      _ = ((m + 1 : ℕ) : ℝ) * (a + 1) ^ m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Elementary Riemann-sum power integral bounds (zero calculus):
`∑_{k < M} (k/M)^m / M ≤ 1/(m+1) ≤ ∑_{k < M} ((k+1)/M)^m / M` for `M ≥ 1`. -/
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
    apply Finset.sum_le_sum
    intro k _
    have h := (pow_succ_sub_bounds (Nat.cast_nonneg k) m).1
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hhi : (M : ℝ) ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ m := by
    rw [← htelesc, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have h := (pow_succ_sub_bounds (Nat.cast_nonneg k) m).2
    simpa [Nat.cast_add, Nat.cast_one] using h
  constructor
  · have hrew : (∑ k ∈ Finset.range M, ((k : ℝ) / (M : ℝ)) ^ m) / (M : ℝ) =
        (∑ k ∈ Finset.range M, (k : ℝ) ^ m) / (M : ℝ) ^ (m + 1) := by
      simp_rw [div_pow]
      rw [← Finset.sum_div, div_div, ← pow_succ]
    rw [hrew, div_le_div_iff₀ (pow_pos hMr _) hmpos]
    linarith
  · have hrew : (∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ m) / (M : ℝ) =
        (∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ m) / (M : ℝ) ^ (m + 1) := by
      simp_rw [div_pow]
      rw [← Finset.sum_div, div_div, ← pow_succ]
    rw [hrew, div_le_div_iff₀ hmpos (pow_pos hMr _)]
    linarith

/-- **Zero-Calculus Universal `atanh` Series Theorem (powers both Layer 1 and Layer 2!)**:
For EVERY `K : ℕ` and EVERY `t ∈ [0, 1)`,
`2 * ∑_{j < K} t^(2j+1) / (2j+1) ≤ log ((1 + t) / (1 - t)) ≤ 2 * ∑_{j < K} t^(2j+1) / (2j+1) + 2 * t^(2K+1) / ((2K+1) * (1 - t^2))`. -/
theorem atanh_series_bounds (K : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (∑ j ∈ Finset.range K, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) ≤
      Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (∑ j ∈ Finset.range K, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) +
      2 * t ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - t ^ 2)) := by
  -- Step 1: For any `M ≥ 1`, sandwich `log ((1 + t) / (1 - t))` between Riemann sums of `2 / (1 - u^2)`!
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
      rw [← h]
      apply Finset.sum_congr rfl; intro k _; ring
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
          show 1 - a ^ 2 ≠ 0 by nlinarith]
        ring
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
          show 1 - b ^ 2 ≠ 0 by nlinarith]
        ring
      linarith
  -- Step 2: Expand `1 / (1 - u^2) = ∑_{j < K} u^(2j) + u^(2K) / (1 - u^2)` and let `M → ∞` via `le_of_forall_pos_le_add`!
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
    field_simp [hne]
    linarith
  constructor
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt ((t ^ 2 + 2 * (K : ℝ)) / ε + 1)
    have hMpos : 0 < M := by
      have : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
      exact_mod_cast this
    have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
    set d := t / (M : ℝ)
    have h1 := (hriemann M hMpos).1
    -- Each `2 * d / (1 - (k*d)^2) ≥ 2 * d * ∑_{j < K} (k*d)^(2j)`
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
    -- Swap sums and compare `∑_{k < M} (k/M)^(2j)` with `∑_{k < M} ((k+1)/M)^(2j) - 1`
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
          rw [hkd, mul_pow, pow_succ]
          simp only [d]; ring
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
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      have h2K : 2 * ((K : ℝ) / (M : ℝ)) = 2 * (K : ℝ) / (M : ℝ) := by ring
      linarith
    have hdsum : ∑ _k ∈ Finset.range M, d ^ 2 = t ^ 2 / (M : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp only [d]; field_simp [hMr.ne']
    rw [Finset.sum_sub_distrib, hdsum] at h1
    have hM_small : (t ^ 2 + 2 * (K : ℝ)) / (M : ℝ) ≤ ε := by
      rw [div_le_iff₀ hMr]
      have hgt : (t ^ 2 + 2 * (K : ℝ)) / ε < M := by linarith
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    have hcomb : (t ^ 2 + 2 * (K : ℝ)) / (M : ℝ) = t ^ 2 / (M : ℝ) + 2 * (K : ℝ) / (M : ℝ) := by ring
    linarith
  · apply le_of_forall_pos_le_add
    intro ε hε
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
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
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
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp only [d]; field_simp [hMr.ne']
    rw [Finset.sum_add_distrib, hdsum] at h1
    have hM_small : (t ^ 2 + 2 * (K : ℝ) + 2 / (1 - t ^ 2)) / (M : ℝ) ≤ ε := by
      rw [div_le_iff₀ hMr]
      have hgt : (t ^ 2 + 2 * (K : ℝ) + 2 / (1 - t ^ 2)) / ε < M := by linarith
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    have hcomb : (t ^ 2 + 2 * (K : ℝ) + 2 / (1 - t ^ 2)) / (M : ℝ) =
        t ^ 2 / (M : ℝ) + (2 * (K : ℝ) + 2 / (1 - t ^ 2)) / (M : ℝ) := by ring
    linarith

/-- Rational upper bound on `log s` for `0 < s ≤ 1`:
`log s ≤ 2*(s - 1)/(s + 1) + (2/3)*((s - 1)/(s + 1))^3` (from `atanh_series_bounds` with `K = 2`). -/
lemma log_ub_le_one {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Real.log s ≤ 2 * ((s - 1) / (s + 1)) + (2 / 3 : ℝ) * ((s - 1) / (s + 1)) ^ 3 := by
  set t := (1 - s) / (1 + s)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t < 1 := by
    rw [div_lt_one (by linarith : 0 < 1 + s)]; linarith
  have hrat : (1 + t) / (1 - t) = s⁻¹ := by
    simp only [t]; field_simp [show 1 + s ≠ 0 by linarith, hs0.ne']; ring
  have h := (atanh_series_bounds 2 ht0 ht1).1
  rw [hrat, Real.log_inv] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h
  have hneg : (s - 1) / (s + 1) = -t := by simp only [t]; ring
  rw [hneg]
  linarith

/-- Rational upper bound on `log s` for `1 ≤ s`:
`log s ≤ 2*(s - 1)/(s + 1) + (s - 1)^3 / (6 * s * (s + 1))` (from `atanh_series_bounds` with `K = 1`). -/
lemma log_ub_ge_one {s : ℝ} (hs1 : 1 ≤ s) :
    Real.log s ≤ 2 * ((s - 1) / (s + 1)) + (s - 1) ^ 3 / (6 * s * (s + 1)) := by
  set t := (s - 1) / (s + 1)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t < 1 := by
    rw [div_lt_one (by linarith : 0 < s + 1)]; linarith
  have hrat : (1 + t) / (1 - t) = s := by
    simp only [t]; field_simp [show s + 1 ≠ 0 by linarith]; ring
  have h := (atanh_series_bounds 1 ht0 ht1).2
  rw [hrat] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h
  have hrem : 2 * t ^ 3 / (3 * (1 - t ^ 2)) = (s - 1) ^ 3 / (6 * s * (s + 1)) := by
    simp only [t]
    have hs0 : s ≠ 0 := by linarith
    have hs1' : s + 1 ≠ 0 := by linarith
    have h1t : 1 - ((s - 1) / (s + 1)) ^ 2 = 4 * s / (s + 1) ^ 2 := by
      field_simp [hs1']; ring
    rw [h1t]
    field_simp [hs0, hs1']
    ring
  linarith

/-- **Zero-Calculus Geometric-Midpoint Concavity of `g(x) = binEnt x / x`**:
For all `a, b ∈ (0, 1)`, `binEnt (a ^ 2) / a ^ 2 + binEnt (b ^ 2) / b ^ 2 ≤ 2 * (binEnt (a * b) / (a * b))`.
Proved by elementary telescoping Riemann sums of `(1 - x) / (1 - u * x)` + the 1-line `ring` identity
`a^2/(1 - u a^2) + b^2/(1 - u b^2) - 2ab/(1 - u ab) = (a - b)^2 (1 + u ab) / ((1 - u a^2)(1 - u b^2)(1 - u ab)) ≥ 0`. -/
theorem g_midpoint_concave {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    binEnt (a ^ 2) / a ^ 2 + binEnt (b ^ 2) / b ^ 2 ≤ 2 * (binEnt (a * b) / (a * b)) := by
  have ha2_0 : 0 < a ^ 2 := sq_pos_of_pos ha0
  have ha2_1 : a ^ 2 < 1 := by nlinarith
  have hb2_0 : 0 < b ^ 2 := sq_pos_of_pos hb0
  have hb2_1 : b ^ 2 < 1 := by nlinarith
  have hab_0 : 0 < a * b := mul_pos ha0 hb0
  have hab_1 : a * b < 1 := by nlinarith
  rw [binEnt_eq_of_mem_Ioo ha2_0 ha2_1, binEnt_eq_of_mem_Ioo hb2_0 hb2_1,
    binEnt_eq_of_mem_Ioo hab_0 hab_1]
  -- Cancel the `-log` terms identically: `-log(a^2) - log(b^2) = -2 log(ab)`.
  have hlog_cancel :
      (-a ^ 2 * Real.log (a ^ 2) - (1 - a ^ 2) * Real.log (1 - a ^ 2)) / a ^ 2 +
      (-b ^ 2 * Real.log (b ^ 2) - (1 - b ^ 2) * Real.log (1 - b ^ 2)) / b ^ 2 -
      2 * ((-(a * b) * Real.log (a * b) - (1 - a * b) * Real.log (1 - a * b)) / (a * b)) =
      -((1 - a ^ 2) / a ^ 2) * Real.log (1 - a ^ 2) -
      ((1 - b ^ 2) / b ^ 2) * Real.log (1 - b ^ 2) +
      2 * ((1 - a * b) / (a * b)) * Real.log (1 - a * b) := by
    rw [Real.log_pow, Real.log_mul ha0.ne' hb0.ne', Real.log_pow]
    push_cast
    field_simp [ha0.ne', hb0.ne']
    ring
  suffices hgoal :
      -((1 - a ^ 2) / a ^ 2) * Real.log (1 - a ^ 2) +
      (-((1 - b ^ 2) / b ^ 2) * Real.log (1 - b ^ 2)) ≤
      2 * (-((1 - a * b) / (a * b)) * Real.log (1 - a * b)) by
    linarith
  -- Telescoping Riemann sandwich for `-((1 - x) / x) * log (1 - x)` on `x ∈ (0, 1)`!
  have hsand : ∀ x : ℝ, 0 < x → x < 1 → ∀ M : ℕ, 0 < M →
      (∑ k ∈ Finset.range M, (1 - x) / (1 - ((k : ℝ) / (M : ℝ)) * x)) / (M : ℝ) ≤
        -((1 - x) / x) * Real.log (1 - x) ∧
      -((1 - x) / x) * Real.log (1 - x) ≤
        (∑ k ∈ Finset.range M, (1 - x) / (1 - (((k + 1 : ℕ) : ℝ) / (M : ℝ)) * x)) / (M : ℝ) := by
    intro x hx0 hx1 M hM
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    set d := x / (M : ℝ)
    have htel : -Real.log (1 - x) =
        ∑ k ∈ Finset.range M, (Real.log (1 - (k : ℝ) * d) - Real.log (1 - ((k + 1 : ℕ) : ℝ) * d)) := by
      have h := Finset.sum_range_sub (fun k : ℕ => -Real.log (1 - (k : ℝ) * d)) M
      have hMd : (M : ℝ) * d = x := mul_div_cancel₀ x hMr.ne'
      simp only [Nat.cast_zero, zero_mul, sub_zero, Real.log_one, neg_zero, hMd] at h
      rw [← h]
      apply Finset.sum_congr rfl; intro k _; ring
    have hlo : ∑ k ∈ Finset.range M, d / (1 - (k : ℝ) * d) ≤ -Real.log (1 - x) := by
      rw [htel]
      apply Finset.sum_le_sum; intro k hk
      have hkM : (k + 1 : ℕ) ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hle : ((k + 1 : ℕ) : ℝ) * d ≤ x := by
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hkM
        calc ((k + 1 : ℕ) : ℝ) * d ≤ (M : ℝ) * d := mul_le_mul_of_nonneg_right h1 (div_nonneg hx0.le hMr.le)
          _ = x := mul_div_cancel₀ x hMr.ne'
      have hb1 : ((k + 1 : ℕ) : ℝ) * d < 1 := lt_of_le_of_lt hle hx1
      have hba : ((k + 1 : ℕ) : ℝ) * d = (k : ℝ) * d + d := by simp [Nat.cast_add, add_mul]
      have ha1 : (k : ℝ) * d < 1 := by linarith [div_nonneg hx0.le hMr.le]
      rw [← Real.log_div (by linarith) (by linarith)]
      have h := Real.one_sub_inv_le_log_of_pos
        (div_pos (by linarith : 0 < 1 - (k : ℝ) * d) (by linarith : 0 < 1 - ((k + 1 : ℕ) : ℝ) * d))
      have heq : 1 - ((1 - (k : ℝ) * d) / (1 - ((k + 1 : ℕ) : ℝ) * d))⁻¹ = d / (1 - (k : ℝ) * d) := by
        have hden1 : 1 - (k : ℝ) * d ≠ 0 := by linarith
        rw [inv_div, hba]
        field_simp [hden1]
        ring
      linarith
    have hhi : -Real.log (1 - x) ≤ ∑ k ∈ Finset.range M, d / (1 - ((k + 1 : ℕ) : ℝ) * d) := by
      rw [htel]
      apply Finset.sum_le_sum; intro k hk
      have hkM : (k + 1 : ℕ) ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hle : ((k + 1 : ℕ) : ℝ) * d ≤ x := by
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hkM
        calc ((k + 1 : ℕ) : ℝ) * d ≤ (M : ℝ) * d := mul_le_mul_of_nonneg_right h1 (div_nonneg hx0.le hMr.le)
          _ = x := mul_div_cancel₀ x hMr.ne'
      have hb1 : ((k + 1 : ℕ) : ℝ) * d < 1 := lt_of_le_of_lt hle hx1
      have hba : ((k + 1 : ℕ) : ℝ) * d = (k : ℝ) * d + d := by simp [Nat.cast_add, add_mul]
      have ha1 : (k : ℝ) * d < 1 := by linarith [div_nonneg hx0.le hMr.le]
      rw [← Real.log_div (by linarith) (by linarith)]
      have h := Real.log_le_sub_one_of_pos
        (div_pos (by linarith : 0 < 1 - (k : ℝ) * d) (by linarith : 0 < 1 - ((k + 1 : ℕ) : ℝ) * d))
      have heq : (1 - (k : ℝ) * d) / (1 - ((k + 1 : ℕ) : ℝ) * d) - 1 = d / (1 - ((k + 1 : ℕ) : ℝ) * d) := by
        set denom := 1 - ((k + 1 : ℕ) : ℝ) * d
        have hden2 : denom ≠ 0 := by simp only [denom]; linarith
        field_simp
        simp only [denom, hba]
        ring
      linarith
    have hcoeff : 0 ≤ (1 - x) / x := div_nonneg (by linarith) hx0.le
    constructor
    · have hm := mul_le_mul_of_nonneg_left hlo hcoeff
      have hL : (1 - x) / x * ∑ k ∈ Finset.range M, d / (1 - (k : ℝ) * d) =
          (∑ k ∈ Finset.range M, (1 - x) / (1 - ((k : ℝ) / (M : ℝ)) * x)) / (M : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl; intro k _
        have hkd : (k : ℝ) * d = ((k : ℝ) / (M : ℝ)) * x := by simp [d]; ring
        rw [hkd]; simp only [d]; field_simp [hx0.ne', hMr.ne']
      linarith
    · have hm := mul_le_mul_of_nonneg_left hhi hcoeff
      have hR : (1 - x) / x * ∑ k ∈ Finset.range M, d / (1 - ((k + 1 : ℕ) : ℝ) * d) =
          (∑ k ∈ Finset.range M, (1 - x) / (1 - (((k + 1 : ℕ) : ℝ) / (M : ℝ)) * x)) / (M : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl; intro k _
        have hkd : ((k + 1 : ℕ) : ℝ) * d = (((k + 1 : ℕ) : ℝ) / (M : ℝ)) * x := by simp [d]; ring
        rw [hkd]; simp only [d]; field_simp [hx0.ne', hMr.ne']
      linarith
  -- Pointwise key identity for every `u ∈ [0, 1]`:
  have hpt : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      (1 - a ^ 2) / (1 - u * a ^ 2) + (1 - b ^ 2) / (1 - u * b ^ 2) ≤
      2 * ((1 - a * b) / (1 - u * (a * b))) := by
    intro u hu0 hu1
    set d1 := 1 - u * a ^ 2
    set d2 := 1 - u * b ^ 2
    set d3 := 1 - u * (a * b)
    have hd1 : 0 < d1 := by simp only [d1]; nlinarith
    have hd2 : 0 < d2 := by simp only [d2]; nlinarith
    have hd3 : 0 < d3 := by simp only [d3]; nlinarith
    have hdiff :
        2 * ((1 - a * b) / d3) - ((1 - a ^ 2) / d1 + (1 - b ^ 2) / d2) =
        (1 - u) * (a - b) ^ 2 * (1 + u * (a * b)) / (d1 * d2 * d3) := by
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero hd1.ne' hd2.ne') hd3.ne')]
      have hd1n : d1 ≠ 0 := hd1.ne'
      have hd2n : d2 ≠ 0 := hd2.ne'
      have hd3n : d3 ≠ 0 := hd3.ne'
      field_simp
      simp only [d1, d2, d3]
      ring
    have hnn : 0 ≤ (1 - u) * (a - b) ^ 2 * (1 + u * (a * b)) / (d1 * d2 * d3) := by
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by nlinarith)
      · exact mul_nonneg (mul_nonneg hd1.le hd2.le) hd3.le
    linarith
  -- Let `M → ∞`: right Riemann sum minus left Riemann sum is `O(1/M)`!
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε + 1)
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
    exact_mod_cast this
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hA := (hsand (a ^ 2) ha2_0 ha2_1 M hMpos).2
  have hB := (hsand (b ^ 2) hb2_0 hb2_1 M hMpos).2
  have hAB := (hsand (a * b) hab_0 hab_1 M hMpos).1
  have hsum_pt :
      (∑ k ∈ Finset.range M, (1 - a ^ 2) / (1 - (((k + 1 : ℕ) : ℝ) / (M : ℝ)) * a ^ 2)) / (M : ℝ) +
      (∑ k ∈ Finset.range M, (1 - b ^ 2) / (1 - (((k + 1 : ℕ) : ℝ) / (M : ℝ)) * b ^ 2)) / (M : ℝ) ≤
      2 * ((∑ k ∈ Finset.range M, (1 - a * b) / (1 - (((k + 1 : ℕ) : ℝ) / (M : ℝ)) * (a * b))) / (M : ℝ)) := by
    rw [← add_div, ← Finset.sum_add_distrib, show 2 * ((∑ k ∈ Finset.range M,
      (1 - a * b) / (1 - (((k + 1 : ℕ) : ℝ) / (M : ℝ)) * (a * b))) / (M : ℝ)) =
      (∑ k ∈ Finset.range M, 2 * ((1 - a * b) / (1 - (((k + 1 : ℕ) : ℝ) / (M : ℝ)) * (a * b)))) / (M : ℝ) by
        rw [← Finset.mul_sum]; ring]
    apply div_le_div_of_nonneg_right _ hMr.le
    apply Finset.sum_le_sum; intro k hk
    have hkM : ((k + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    exact hpt (((k + 1 : ℕ) : ℝ) / (M : ℝ)) (by positivity) ((div_le_one hMr).mpr hkM)
  -- Telescope right minus left sum of `(1 - ab) / (1 - u ab)`: equals `(1 - (1 - ab)) / M = ab / M ≤ 1 / M`!
  have hgap :
      (∑ k ∈ Finset.range M, (1 - a * b) / (1 - (((k + 1 : ℕ) : ℝ) / (M : ℝ)) * (a * b))) / (M : ℝ) -
      (∑ k ∈ Finset.range M, (1 - a * b) / (1 - ((k : ℝ) / (M : ℝ)) * (a * b))) / (M : ℝ) ≤
      1 / (M : ℝ) := by
    rw [← sub_div, ← Finset.sum_sub_distrib]
    have ht := Finset.sum_range_sub (fun k : ℕ => (1 - a * b) / (1 - ((k : ℝ) / (M : ℝ)) * (a * b))) M
    have htop : (1 - a * b) / (1 - ((M : ℝ) / (M : ℝ)) * (a * b)) = 1 := by
      rw [div_self hMr.ne', one_mul, div_self (by linarith)]
    have hbot : (1 - a * b) / (1 - ((0 : ℕ) : ℝ) / (M : ℝ) * (a * b)) = 1 - a * b := by simp
    rw [ht, htop, hbot]
    exact div_le_div_of_nonneg_right (by linarith) hMr.le
  have h2M : 2 / (M : ℝ) ≤ ε := by
    rw [div_le_iff₀ hMr]
    have hgt : 2 / ε < M := by linarith
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  have h2M' : 2 * (1 / (M : ℝ)) ≤ ε := by
    linarith [h2M, show 2 * (1 / (M : ℝ)) = 2 / (M : ℝ) by ring]
  linarith

/-! ### Section 6: End-to-End Lean 4.36.0 Proof of the `(3 - √5)/2` Union-Closed Bound -/

/-- Golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma phi_pow_3 : phi ^ 3 = 2 * phi + 1 := by linear_combination (phi + 1) * phi_sq
private lemma phi_pow_4 : phi ^ 4 = 3 * phi + 2 := by linear_combination (phi ^ 2 + phi + 2) * phi_sq
private lemma phi_pow_5 : phi ^ 5 = 5 * phi + 3 := by linear_combination (phi ^ 3 + phi ^ 2 + 2 * phi + 3) * phi_sq
private lemma phi_pow_6 : phi ^ 6 = 8 * phi + 5 := by linear_combination (phi ^ 4 + phi ^ 3 + 2 * phi ^ 2 + 3 * phi + 5) * phi_sq
private lemma phi_pow_7 : phi ^ 7 = 13 * phi + 8 := by linear_combination (phi ^ 5 + phi ^ 4 + 2 * phi ^ 3 + 3 * phi ^ 2 + 5 * phi + 8) * phi_sq
private lemma phi_pow_8 : phi ^ 8 = 21 * phi + 13 := by linear_combination (phi ^ 6 + phi ^ 5 + 2 * phi ^ 4 + 3 * phi ^ 3 + 5 * phi ^ 2 + 8 * phi + 13) * phi_sq
private lemma phi_pow_9 : phi ^ 9 = 34 * phi + 21 := by linear_combination (phi ^ 7 + phi ^ 6 + 2 * phi ^ 5 + 3 * phi ^ 4 + 5 * phi ^ 3 + 8 * phi ^ 2 + 13 * phi + 21) * phi_sq
private lemma phi_pow_10 : phi ^ 10 = 55 * phi + 34 := by linear_combination (phi ^ 8 + phi ^ 7 + 2 * phi ^ 6 + 3 * phi ^ 5 + 5 * phi ^ 4 + 8 * phi ^ 3 + 13 * phi ^ 2 + 21 * phi + 34) * phi_sq

private lemma sqrt5_bounds : (2236 / 1000 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (2237 / 1000 : ℝ) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private lemma phi_bounds : (1618 / 1000 : ℝ) < phi ∧ phi < (16185 / 10000 : ℝ) := by
  have hs := sqrt5_bounds
  unfold phi
  constructor <;> linarith

private lemma log_phi_ge : (481 / 1000 : ℝ) ≤ Real.log phi := by
  set t := Real.sqrt 5 - 2
  have hs := sqrt5_bounds
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t < 1 := by linarith
  have hrat : (1 + t) / (1 - t) = phi := by
    unfold phi
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hden : 1 - t ≠ 0 := by linarith
    field_simp [hden]
    simp only [t]
    nlinarith
  have h := (atanh_series_bounds 3 ht0 ht1).1
  rw [hrat] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h
  have ht_lo : (236 / 1000 : ℝ) ≤ t := by linarith
  have ht3 : (236 / 1000 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht_lo 3
  have ht5 : (236 / 1000 : ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) ht_lo 5
  linarith

private lemma log_six_ge : (7 / 4 : ℝ) ≤ Real.log 6 := by
  have h := (atanh_series_bounds 4 (t := 5 / 7) (by norm_num) (by norm_num)).1
  have hrat : (1 + (5 / 7 : ℝ)) / (1 - (5 / 7 : ℝ)) = 6 := by norm_num
  rw [hrat] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h
  linarith

private lemma log_hundred_ge : (4 : ℝ) ≤ Real.log 100 := by
  have h := (atanh_series_bounds 3 (t := 9 / 11) (by norm_num) (by norm_num)).1
  have hrat : (1 + (9 / 11 : ℝ)) / (1 - (9 / 11 : ℝ)) = 10 := by norm_num
  rw [hrat] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h
  have h100 : Real.log 100 = 2 * Real.log 10 := by
    rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

private lemma log_two_le : Real.log 2 ≤ (7 / 10 : ℝ) := by
  have h := (atanh_series_bounds 2 (t := 1 / 3) (by norm_num) (by norm_num)).2
  have hrat : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
  rw [hrat] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h
  linarith

private noncomputable def polyQA (x : ℝ) : ℝ :=
  (15373 / 500 - 5013 / 250 * phi) +
  (-8903 / 250 + 2017 / 100 * phi) * x +
  (-897 / 100 + 49253 / 500 * phi) * x ^ 2 +
  (37523 / 500 + 11257 / 125 * phi) * x ^ 3 +
  (8524 / 125 + 26179 / 500 * phi) * x ^ 4 +
  (-8187 / 100 - 6067 / 500 * phi) * x ^ 5 +
  (-3829 / 100 - 18009 / 250 * phi) * x ^ 6 +
  (-3693 / 250 - 13329 / 500 * phi) * x ^ 7 +
  (-1 - 2 * phi) * x ^ 8

private noncomputable def polyQB (x : ℝ) : ℝ :=
  (-1599 / 100 + 1373 / 100 * phi) +
  (6057 / 100 - 1643 / 50 * phi) * x +
  (583 / 125 + 22363 / 250 * phi) * x ^ 2 +
  (-777 / 10 - 38223 / 250 * phi) * x ^ 3 +
  (25601 / 500 + 11329 / 125 * phi) * x ^ 4 +
  (-1136 / 125 - 8259 / 500 * phi) * x ^ 5

private lemma regime2A_num_eq {x : ℝ} (hx_pos : 0 < x) (hx_lt1 : x < 1) :
    let s1 := phi * x
    let s2 := (phi + 1) * (1 - x)
    let s3 := (phi - 1) * (1 + x)
    let D₀ := 6 * (phi + 1) * (s1 + 1) ^ 3 * (s2 + 1) * (s3 + 1) ^ 3
    D₀ * ((phi * x - 1) ^ 2 * (481 / 1000 : ℝ) -
      (2 - phi) * x ^ 2 * (2 * ((s1 - 1) / (s1 + 1)) + (2 / 3) * ((s1 - 1) / (s1 + 1)) ^ 3) -
      (1 - x) * (1 + x - phi * x) * (2 * ((s2 - 1) / (s2 + 1)) + (s2 - 1) ^ 3 / (6 * s2 * (s2 + 1))) -
      (1 - x ^ 2) * (2 * ((s3 - 1) / (s3 + 1)) + (2 / 3) * ((s3 - 1) / (s3 + 1)) ^ 3)) =
    (phi * x - 1) ^ 2 * polyQA x := by
  intro s1 s2 s3 D₀
  have hphib := phi_bounds
  have hs1p : s1 + 1 ≠ 0 := by simp only [s1]; nlinarith
  have hs2p : s2 + 1 ≠ 0 := by simp only [s2]; nlinarith
  have hs3p : s3 + 1 ≠ 0 := by simp only [s3]; nlinarith
  have hphi1 : phi + 1 ≠ 0 := by linarith
  have h1mx : 1 - x ≠ 0 := by linarith
  have hc2s2 : (1 - x) * (1 + x - phi * x) * (2 * ((s2 - 1) / (s2 + 1)) + (s2 - 1) ^ 3 / (6 * s2 * (s2 + 1))) =
      (1 - x) * (1 + x - phi * x) * (2 * ((s2 - 1) / (s2 + 1))) +
      (1 + x - phi * x) * (s2 - 1) ^ 3 / (6 * (phi + 1) * (s2 + 1)) := by
    simp only [s2] at hs2p ⊢; field_simp
  rw [hc2s2]
  simp only [D₀]
  field_simp
  simp only [s1, s2, s3, polyQA]
  ring_nf
  simp only [phi_sq, phi_pow_3, phi_pow_4, phi_pow_5, phi_pow_6, phi_pow_7, phi_pow_8, phi_pow_9, phi_pow_10]
  ring

private lemma regime2A_poly_nonneg {x : ℝ} (hx_lo : 1 / 6 ≤ x) (hx_hi : x ≤ phi - 1) :
    0 ≤ polyQA x := by
  have hphib := phi_bounds
  have hp8_pos : 0 < (phi - 7 / 6) ^ 8 := pow_pos (by linarith) 8
  suffices hQA_mul : 0 ≤ (phi - 7 / 6) ^ 8 * polyQA x by
    exact nonneg_of_mul_nonneg_right hQA_mul hp8_pos
  have hp8_eq : (phi - 7 / 6) ^ 8 = (125094577 / 1679616 : ℝ) - (402661 / 8748 : ℝ) * phi := by
    ring_nf; simp only [phi_sq, phi_pow_3, phi_pow_4, phi_pow_5, phi_pow_6, phi_pow_7, phi_pow_8]; ring
  set u := x - 1 / 6
  set v := (phi - 1) - x
  have hu : 0 ≤ u := by simp only [u]; linarith
  have hv : 0 ≤ v := by simp only [v]; linarith
  have hbern :
      (phi - 7 / 6) ^ 8 * polyQA x =
        (1047666773 / 41990400 - 1133734987 / 83980800 * phi) * v ^ 8 +
        (41660939 / 139968 - 4189558589 / 27993600 * phi) * u * v ^ 7 +
        (14790230147 / 11664000 - 409826749 / 729000 * phi) * u ^ 2 * v ^ 6 +
        (20732797 / 7776 - 889986073 / 972000 * phi) * u ^ 3 * v ^ 5 +
        (22770851 / 8100 - 26989553 / 81000 * phi) * u ^ 4 * v ^ 4 +
        (12148729 / 6750 + 232373 / 450 * phi) * u ^ 5 * v ^ 3 +
        (17300 / 9 - 70162 / 1125 * phi) * u ^ 6 * v ^ 2 +
        (249816 / 125 - 303776 / 375 * phi) * u ^ 7 * v +
        (94176 / 125 - 49824 / 125 * phi) * u ^ 8 := by
    rw [hp8_eq]
    simp only [polyQA, u, v]
    ring_nf
    simp only [phi_sq, phi_pow_3, phi_pow_4, phi_pow_5, phi_pow_6, phi_pow_7, phi_pow_8, phi_pow_9, phi_pow_10]
    ring
  rw [hbern]
  have hb0 : 0 ≤ (1047666773 / 41990400 - 1133734987 / 83980800 * phi) := by linarith
  have hb1 : 0 ≤ (41660939 / 139968 - 4189558589 / 27993600 * phi) := by linarith
  have hb2 : 0 ≤ (14790230147 / 11664000 - 409826749 / 729000 * phi) := by linarith
  have hb3 : 0 ≤ (20732797 / 7776 - 889986073 / 972000 * phi) := by linarith
  have hb4 : 0 ≤ (22770851 / 8100 - 26989553 / 81000 * phi) := by linarith
  have hb5 : 0 ≤ (12148729 / 6750 + 232373 / 450 * phi) := by linarith
  have hb6 : 0 ≤ (17300 / 9 - 70162 / 1125 * phi) := by linarith
  have hb7 : 0 ≤ (249816 / 125 - 303776 / 375 * phi) := by linarith
  have hb8 : 0 ≤ (94176 / 125 - 49824 / 125 * phi) := by linarith
  positivity

private lemma regime2B_num_eq {x : ℝ} (hx_pos : 0 < x) (hx_lt1 : x < 1) :
    let s1 := phi * x
    let s2 := (phi + 1) * (1 - x)
    let s3 := (phi - 1) * (1 + x)
    let D₀ := 6 * phi * (s1 + 1) * (s2 + 1) ^ 3 * (s3 + 1)
    D₀ * ((phi * x - 1) ^ 2 * (481 / 1000 : ℝ) -
      (2 - phi) * x ^ 2 * (2 * ((s1 - 1) / (s1 + 1)) + (s1 - 1) ^ 3 / (6 * s1 * (s1 + 1))) -
      (1 - x) * (1 + x - phi * x) * (2 * ((s2 - 1) / (s2 + 1)) + (2 / 3) * ((s2 - 1) / (s2 + 1)) ^ 3) -
      (1 - x ^ 2) * (2 * ((s3 - 1) / (s3 + 1)) + (s3 - 1) ^ 3 / (6 * s3 * (s3 + 1)))) =
    (phi * x - 1) ^ 2 * polyQB x := by
  intro s1 s2 s3 D₀
  have hphib := phi_bounds
  have hs1p : s1 + 1 ≠ 0 := by simp only [s1]; nlinarith
  have hs2p : s2 + 1 ≠ 0 := by simp only [s2]; nlinarith
  have hs3p : s3 + 1 ≠ 0 := by simp only [s3]; nlinarith
  have hphi_ne : phi ≠ 0 := by linarith
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have h1px : 1 + x ≠ 0 := by linarith
  have hphim1 : phi - 1 ≠ 0 := by linarith
  have hc1s1 : (2 - phi) * x ^ 2 * (2 * ((s1 - 1) / (s1 + 1)) + (s1 - 1) ^ 3 / (6 * s1 * (s1 + 1))) =
      (2 - phi) * x ^ 2 * (2 * ((s1 - 1) / (s1 + 1))) +
      (2 - phi) * x * (s1 - 1) ^ 3 / (6 * phi * (s1 + 1)) := by
    simp only [s1] at hs1p ⊢; field_simp
  have hc3s3 : (1 - x ^ 2) * (2 * ((s3 - 1) / (s3 + 1)) + (s3 - 1) ^ 3 / (6 * s3 * (s3 + 1))) =
      (1 - x ^ 2) * (2 * ((s3 - 1) / (s3 + 1))) +
      phi ^ 2 * (1 - x) * (s3 - 1) ^ 3 / (6 * phi * (s3 + 1)) := by
    rw [mul_add]; congr 1
    simp only [s3] at hs3p ⊢
    field_simp
    ring_nf
    simp only [phi_sq, phi_pow_3, phi_pow_4, phi_pow_5, phi_pow_6]
    ring
  rw [hc1s1, hc3s3]
  simp only [D₀]
  field_simp
  simp only [s1, s2, s3, polyQB]
  ring_nf
  simp only [phi_sq, phi_pow_3, phi_pow_4, phi_pow_5, phi_pow_6, phi_pow_7, phi_pow_8, phi_pow_9, phi_pow_10]
  ring

private lemma regime2B_poly_nonneg {x : ℝ} (hx_ge : phi - 1 ≤ x) (hx_hi : x ≤ 99 / 100) :
    0 ≤ polyQB x := by
  have hphib := phi_bounds
  have hp6_pos : 0 < (199 / 100 - phi) ^ 6 := pow_pos (by linarith) 6
  suffices hQB_mul : 0 ≤ (199 / 100 - phi) ^ 6 * polyQB x by
    exact nonneg_of_mul_nonneg_right hQB_mul hp6_pos
  have hp6_eq : (199 / 100 - phi) ^ 6 = (227710740748801 / 1000000000000 : ℝ) - (703656702247 / 5000000000 : ℝ) * phi := by
    ring_nf; simp only [phi_sq, phi_pow_3, phi_pow_4, phi_pow_5, phi_pow_6]; ring
  set u := x - (phi - 1)
  set v := 99 / 100 - x
  have hu : 0 ≤ u := by simp only [u]; linarith
  have hv : 0 ≤ v := by simp only [v]; linarith
  have hbern :
      (199 / 100 - phi) ^ 6 * polyQB x =
        (-288 + 23544 / 125 * phi) * v ^ 6 +
        (-2478157 / 3125 + 342323 / 625 * phi) * u * v ^ 5 +
        (-2825878 / 3125 + 106926343 / 156250 * phi) * u ^ 2 * v ^ 4 +
        (-5683941053 / 12500000 + 25923330999 / 62500000 * phi) * u ^ 3 * v ^ 3 +
        (-317780345687 / 25000000000 + 976592118049 / 12500000000 * phi) * u ^ 4 * v ^ 2 +
        (70535554803811 / 1250000000000 - 99051484570041 / 5000000000000 * phi) * u ^ 5 * v +
        (17118866788161 / 1250000000000 - 40640827869641 / 5000000000000 * phi) * u ^ 6 := by
    rw [hp6_eq]
    simp only [polyQB, u, v]
    ring_nf
    simp only [phi_sq, phi_pow_3, phi_pow_4, phi_pow_5, phi_pow_6, phi_pow_7, phi_pow_8]
    ring
  rw [hbern]
  have hb0 : 0 ≤ (-288 + 23544 / 125 * phi) := by linarith
  have hb1 : 0 ≤ (-2478157 / 3125 + 342323 / 625 * phi) := by linarith
  have hb2 : 0 ≤ (-2825878 / 3125 + 106926343 / 156250 * phi) := by linarith
  have hb3 : 0 ≤ (-5683941053 / 12500000 + 25923330999 / 62500000 * phi) := by linarith
  have hb4 : 0 ≤ (-317780345687 / 25000000000 + 976592118049 / 12500000000 * phi) := by linarith
  have hb5 : 0 ≤ (70535554803811 / 1250000000000 - 99051484570041 / 5000000000000 * phi) := by linarith
  have hb6 : 0 ≤ (17118866788161 / 1250000000000 - 40640827869641 / 5000000000000 * phi) := by linarith
  positivity

/-- **Key 1D Inequality (`h(x^2) ≥ φ * x * h(x)` for all `x ∈ [0, 1]`)**:
Proved completely elementarily (zero derivatives, zero calculus) via 4 regimes:
`(0, 1/6]` and `[99/100, 1)` in 3 lines from `log t ≤ t - 1`, and `[1/6, 1/φ]` / `[1/φ, 99/100]`
via exact `(φ*x - 1)^2`-factored positive Bernstein certificates. -/
theorem binEnt_sq_ge_phi_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    phi * x * binEnt x ≤ binEnt (x ^ 2) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [binEnt_zero]
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
  · simp [binEnt_one]
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hx2_lt1 : x ^ 2 < 1 := by nlinarith
  rw [binEnt_eq_of_mem_Ioo hx_pos hx_lt1, binEnt_eq_of_mem_Ioo hx2_pos hx2_lt1]
  have hphi2 : phi ^ 2 = phi + 1 := phi_sq
  have hphib := phi_bounds
  have hphi_pos : 0 < phi := by linarith
  -- Rewrite LHS and RHS cleanly using `log(x^2) = 2 log x` and `log(1 - x^2) = log(1 - x) + log(1 + x)`:
  have hdiff_eq :
      (-x ^ 2 * Real.log (x ^ 2) - (1 - x ^ 2) * Real.log (1 - x ^ 2)) -
      phi * x * (-x * Real.log x - (1 - x) * Real.log (1 - x)) =
      -(2 - phi) * x ^ 2 * Real.log x -
      (1 - x) * (1 + x - phi * x) * Real.log (1 - x) -
      (1 - x ^ 2) * Real.log (1 + x) := by
    rw [Real.log_pow, show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
      Real.log_mul (by linarith) (by linarith)]
    push_cast; ring
  suffices hmain :
      0 ≤ -(2 - phi) * x ^ 2 * Real.log x -
        (1 - x) * (1 + x - phi * x) * Real.log (1 - x) -
        (1 - x ^ 2) * Real.log (1 + x) by
    linarith
  -- Regime 1: `x ∈ (0, 1/6]`
  by_cases h1 : x ≤ 1 / 6
  · have hlogx : -Real.log x ≥ 7 / 4 := by
      have hle : Real.log x ≤ Real.log (1 / 6) := Real.log_le_log hx_pos h1
      rw [one_div, Real.log_inv] at hle
      linarith [log_six_ge]
    have hlog1x2 : -Real.log (1 - x ^ 2) ≥ x ^ 2 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 1 - x ^ 2 by nlinarith)
      linarith
    have hlog1x : (1 - x) * Real.log (1 - x) ≥ -x := by
      have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
      have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - x by linarith)
      have hsimp : (1 - x) * (1 - (1 - x)⁻¹) = -x := by
        field_simp [show 1 - x ≠ 0 by linarith]; ring
      linarith
    have hcomb :
        -(2 - phi) * x ^ 2 * Real.log x -
        (1 - x) * (1 + x - phi * x) * Real.log (1 - x) -
        (1 - x ^ 2) * Real.log (1 + x) =
        (2 - phi) * x ^ 2 * (-Real.log x) +
        (1 - x ^ 2) * (-Real.log (1 - x ^ 2)) +
        phi * x * ((1 - x) * Real.log (1 - x)) := by
      rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, Real.log_mul (by linarith) (by linarith)]
      ring
    rw [hcomb]
    have ht1 : (2 - phi) * x ^ 2 * (7 / 4) ≤ (2 - phi) * x ^ 2 * (-Real.log x) :=
      mul_le_mul_of_nonneg_left hlogx (by nlinarith)
    have ht2 : (1 - x ^ 2) * x ^ 2 ≤ (1 - x ^ 2) * (-Real.log (1 - x ^ 2)) :=
      mul_le_mul_of_nonneg_left hlog1x2 (by nlinarith)
    have ht3 : phi * x * (-x) ≤ phi * x * ((1 - x) * Real.log (1 - x)) :=
      mul_le_mul_of_nonneg_left hlog1x (by nlinarith)
    have hpoly : 0 ≤ x ^ 2 * ((2 - phi) * (7 / 4) + (1 - x ^ 2) - phi) := by
      apply mul_nonneg (sq_nonneg x)
      nlinarith
    linarith
  -- Regime 3: `x ∈ [99/100, 1)`
  by_cases h3 : 99 / 100 ≤ x
  · have hlogx : Real.log x ≤ 0 := Real.log_nonpos hx_pos.le hx_lt1.le
    have hlog1x : -Real.log (1 - x) ≥ 4 := by
      have hle : Real.log (1 - x) ≤ Real.log (1 / 100) := Real.log_le_log (by linarith) (by linarith)
      rw [one_div, Real.log_inv] at hle
      linarith [log_hundred_ge]
    have hlog1px : Real.log (1 + x) ≤ 7 / 10 :=
      le_trans (Real.log_le_log (by linarith) (by linarith : 1 + x ≤ 2)) log_two_le
    have ht1 : 0 ≤ -(2 - phi) * x ^ 2 * Real.log x := by
      have hpos : 0 ≤ (2 - phi) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
      have := mul_nonneg hpos (show 0 ≤ -Real.log x by linarith)
      linarith
    have hcoeff2 : (2 - phi) ≤ 1 + x - phi * x := by nlinarith
    have ht2 : (1 - x) * (2 - phi) * 4 ≤ -(1 - x) * (1 + x - phi * x) * Real.log (1 - x) := by
      have hpos2 : 0 ≤ (1 - x) * (1 + x - phi * x) := mul_nonneg (by linarith) (by nlinarith)
      have ha := mul_le_mul_of_nonneg_left hlog1x hpos2
      have hb : (1 - x) * (2 - phi) * 4 ≤ (1 - x) * (1 + x - phi * x) * 4 := by nlinarith
      linarith
    have ht3 : (1 - x ^ 2) * Real.log (1 + x) ≤ (1 - x) * 2 * (7 / 10) := by
      have h1 : (1 - x ^ 2) * Real.log (1 + x) ≤ (1 - x ^ 2) * (7 / 10) :=
        mul_le_mul_of_nonneg_left hlog1px (by nlinarith)
      have h2 : 1 - x ^ 2 ≤ (1 - x) * 2 := by nlinarith
      linarith
    nlinarith
  -- Middle regimes: `x ∈ (1/6, 99/100)` — exact `(φ*x - 1)^2` log-shift identity!
  have hx_lo : 1 / 6 ≤ x := le_of_not_ge h1
  have hx_hi : x ≤ 99 / 100 := le_of_not_ge h3
  set s1 := phi * x
  set s2 := (phi + 1) * (1 - x)
  set s3 := (phi - 1) * (1 + x)
  have hs1_pos : 0 < s1 := mul_pos hphi_pos hx_pos
  have hs2_pos : 0 < s2 := mul_pos (by linarith) (by linarith)
  have hs3_pos : 0 < s3 := mul_pos (by linarith) (by linarith)
  have hlog_shift :
      -(2 - phi) * x ^ 2 * Real.log x -
      (1 - x) * (1 + x - phi * x) * Real.log (1 - x) -
      (1 - x ^ 2) * Real.log (1 + x) =
      (phi * x - 1) ^ 2 * Real.log phi -
      (2 - phi) * x ^ 2 * Real.log s1 -
      (1 - x) * (1 + x - phi * x) * Real.log s2 -
      (1 - x ^ 2) * Real.log s3 := by
    have h1x : Real.log s1 = Real.log phi + Real.log x := Real.log_mul hphi_pos.ne' hx_pos.ne'
    have h2x : Real.log s2 = 2 * Real.log phi + Real.log (1 - x) := by
      have : s2 = phi ^ 2 * (1 - x) := by simp only [s2, hphi2]
      rw [this, Real.log_mul (pow_pos hphi_pos 2).ne' (by linarith), Real.log_pow]; push_cast; ring
    have h3x : Real.log s3 = -Real.log phi + Real.log (1 + x) := by
      have hinv : phi - 1 = phi⁻¹ := by field_simp [hphi_pos.ne']; linarith [hphi2]
      have : s3 = phi⁻¹ * (1 + x) := by simp only [s3, hinv]
      rw [this, Real.log_mul (inv_pos.mpr hphi_pos).ne' (by linarith), Real.log_inv]
    rw [h1x, h2x, h3x]
    linear_combination -(x ^ 2 * Real.log phi) * hphi2
  rw [hlog_shift]
  have hL_ge : (phi * x - 1) ^ 2 * (481 / 1000 : ℝ) ≤ (phi * x - 1) ^ 2 * Real.log phi :=
    mul_le_mul_of_nonneg_left log_phi_ge (sq_nonneg _)
  -- Regime 2A: `x ∈ [1/6, phi - 1]` (so `s1 ≤ 1, s2 ≥ 1, s3 ≤ 1`)
  by_cases h2 : x ≤ phi - 1
  · have hs1_le : s1 ≤ 1 := by simp only [s1]; nlinarith only [h2, hphi2, hphi_pos]
    have hs2_ge : 1 ≤ s2 := by simp only [s2]; nlinarith only [h2, hphi2, hphi_pos]
    have hs3_le : s3 ≤ 1 := by simp only [s3]; nlinarith only [h2, hphi2, hphi_pos]
    have hl1 := log_ub_le_one hs1_pos hs1_le
    have hl2 := log_ub_ge_one hs2_ge
    have hl3 := log_ub_le_one hs3_pos hs3_le
    have hc1_nn : 0 ≤ (2 - phi) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
    have hc2_nn : 0 ≤ (1 - x) * (1 + x - phi * x) :=
      mul_nonneg (by linarith) (by nlinarith only [hx_pos, hx_lt1, hphib.1, hphib.2])
    have hc3_nn : 0 ≤ 1 - x ^ 2 := by nlinarith only [hx_pos, hx_lt1]
    have hcomb :
        (phi * x - 1) ^ 2 * (481 / 1000 : ℝ) -
        (2 - phi) * x ^ 2 * (2 * ((s1 - 1) / (s1 + 1)) + (2 / 3) * ((s1 - 1) / (s1 + 1)) ^ 3) -
        (1 - x) * (1 + x - phi * x) * (2 * ((s2 - 1) / (s2 + 1)) + (s2 - 1) ^ 3 / (6 * s2 * (s2 + 1))) -
        (1 - x ^ 2) * (2 * ((s3 - 1) / (s3 + 1)) + (2 / 3) * ((s3 - 1) / (s3 + 1)) ^ 3) ≤
        (phi * x - 1) ^ 2 * Real.log phi -
        (2 - phi) * x ^ 2 * Real.log s1 -
        (1 - x) * (1 + x - phi * x) * Real.log s2 -
        (1 - x ^ 2) * Real.log s3 := by
      have hm1 := mul_le_mul_of_nonneg_left hl1 hc1_nn
      have hm2 := mul_le_mul_of_nonneg_left hl2 hc2_nn
      have hm3 := mul_le_mul_of_nonneg_left hl3 hc3_nn
      linarith only [hL_ge, hm1, hm2, hm3]
    suffices hrat_nn :
        0 ≤ (phi * x - 1) ^ 2 * (481 / 1000 : ℝ) -
          (2 - phi) * x ^ 2 * (2 * ((s1 - 1) / (s1 + 1)) + (2 / 3) * ((s1 - 1) / (s1 + 1)) ^ 3) -
          (1 - x) * (1 + x - phi * x) * (2 * ((s2 - 1) / (s2 + 1)) + (s2 - 1) ^ 3 / (6 * s2 * (s2 + 1))) -
          (1 - x ^ 2) * (2 * ((s3 - 1) / (s3 + 1)) + (2 / 3) * ((s3 - 1) / (s3 + 1)) ^ 3) by
      linarith only [hcomb, hrat_nn]
    -- Multiply by positive denominator `D₀ = 6 * (phi + 1) * (s1 + 1)^3 * (s2 + 1) * (s3 + 1)^3`!
    set D₀ := 6 * (phi + 1) * (s1 + 1) ^ 3 * (s2 + 1) * (s3 + 1) ^ 3
    have hD₀_pos : 0 < D₀ := by positivity
    suffices hnum_nn : 0 ≤ D₀ *
        ((phi * x - 1) ^ 2 * (481 / 1000 : ℝ) -
          (2 - phi) * x ^ 2 * (2 * ((s1 - 1) / (s1 + 1)) + (2 / 3) * ((s1 - 1) / (s1 + 1)) ^ 3) -
          (1 - x) * (1 + x - phi * x) * (2 * ((s2 - 1) / (s2 + 1)) + (s2 - 1) ^ 3 / (6 * s2 * (s2 + 1))) -
          (1 - x ^ 2) * (2 * ((s3 - 1) / (s3 + 1)) + (2 / 3) * ((s3 - 1) / (s3 + 1)) ^ 3)) by
      exact nonneg_of_mul_nonneg_right hnum_nn hD₀_pos
    rw [regime2A_num_eq hx_pos hx_lt1]
    exact mul_nonneg (sq_nonneg _) (regime2A_poly_nonneg hx_lo h2)
  -- Regime 2B: `x ∈ (phi - 1, 99/100]` (so `s1 ≥ 1, s2 ≤ 1, s3 ≥ 1`)
  · have hx_ge : phi - 1 ≤ x := le_of_not_ge h2
    have hs1_ge : 1 ≤ s1 := by simp only [s1]; nlinarith only [hx_ge, hphi2, hphi_pos]
    have hs2_le : s2 ≤ 1 := by simp only [s2]; nlinarith only [hx_ge, hphi2, hphi_pos]
    have hs3_ge : 1 ≤ s3 := by simp only [s3]; nlinarith only [hx_ge, hphi2, hphi_pos]
    have hl1 := log_ub_ge_one hs1_ge
    have hl2 := log_ub_le_one hs2_pos hs2_le
    have hl3 := log_ub_ge_one hs3_ge
    have hc1_nn : 0 ≤ (2 - phi) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
    have hc2_nn : 0 ≤ (1 - x) * (1 + x - phi * x) :=
      mul_nonneg (by linarith) (by nlinarith only [hx_pos, hx_lt1, hphib.1, hphib.2])
    have hc3_nn : 0 ≤ 1 - x ^ 2 := by nlinarith only [hx_pos, hx_lt1]
    have hcomb :
        (phi * x - 1) ^ 2 * (481 / 1000 : ℝ) -
        (2 - phi) * x ^ 2 * (2 * ((s1 - 1) / (s1 + 1)) + (s1 - 1) ^ 3 / (6 * s1 * (s1 + 1))) -
        (1 - x) * (1 + x - phi * x) * (2 * ((s2 - 1) / (s2 + 1)) + (2 / 3) * ((s2 - 1) / (s2 + 1)) ^ 3) -
        (1 - x ^ 2) * (2 * ((s3 - 1) / (s3 + 1)) + (s3 - 1) ^ 3 / (6 * s3 * (s3 + 1))) ≤
        (phi * x - 1) ^ 2 * Real.log phi -
        (2 - phi) * x ^ 2 * Real.log s1 -
        (1 - x) * (1 + x - phi * x) * Real.log s2 -
        (1 - x ^ 2) * Real.log s3 := by
      have hm1 := mul_le_mul_of_nonneg_left hl1 hc1_nn
      have hm2 := mul_le_mul_of_nonneg_left hl2 hc2_nn
      have hm3 := mul_le_mul_of_nonneg_left hl3 hc3_nn
      linarith only [hL_ge, hm1, hm2, hm3]
    suffices hrat_nn :
        0 ≤ (phi * x - 1) ^ 2 * (481 / 1000 : ℝ) -
          (2 - phi) * x ^ 2 * (2 * ((s1 - 1) / (s1 + 1)) + (s1 - 1) ^ 3 / (6 * s1 * (s1 + 1))) -
          (1 - x) * (1 + x - phi * x) * (2 * ((s2 - 1) / (s2 + 1)) + (2 / 3) * ((s2 - 1) / (s2 + 1)) ^ 3) -
          (1 - x ^ 2) * (2 * ((s3 - 1) / (s3 + 1)) + (s3 - 1) ^ 3 / (6 * s3 * (s3 + 1))) by
      linarith only [hcomb, hrat_nn]
    set D₀ := 6 * phi * (s1 + 1) * (s2 + 1) ^ 3 * (s3 + 1)
    have hD₀_pos : 0 < D₀ := by positivity
    suffices hnum_nn : 0 ≤ D₀ *
        ((phi * x - 1) ^ 2 * (481 / 1000 : ℝ) -
          (2 - phi) * x ^ 2 * (2 * ((s1 - 1) / (s1 + 1)) + (s1 - 1) ^ 3 / (6 * s1 * (s1 + 1))) -
          (1 - x) * (1 + x - phi * x) * (2 * ((s2 - 1) / (s2 + 1)) + (2 / 3) * ((s2 - 1) / (s2 + 1)) ^ 3) -
          (1 - x ^ 2) * (2 * ((s3 - 1) / (s3 + 1)) + (s3 - 1) ^ 3 / (6 * s3 * (s3 + 1)))) by
      exact nonneg_of_mul_nonneg_right hnum_nn hD₀_pos
    rw [regime2B_num_eq hx_pos hx_lt1]
    exact mul_nonneg (sq_nonneg _) (regime2B_poly_nonneg hx_ge hx_hi)

/-- **Exact Alweiss–Huang–Sellke / Chase–Lovett / Pebody / Boppana Bivariate Inequality**:
For all `x, y ∈ [0, 1]`, `binEnt (x * y) ≥ (phi / 2) * (y * binEnt x + x * binEnt y)`. -/
theorem boppana_ahs_ineq {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (phi / 2) * (y * binEnt x + x * binEnt y) ≤ binEnt (x * y) := by
  have hphi_pos : 0 < phi := by linarith [phi_bounds.1]
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [binEnt_zero]
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp [binEnt_zero]
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
  · simp only [one_mul, binEnt_one, mul_zero, zero_add]
    have hnn := binEnt_nonneg hy0 hy1
    have hlt : phi / 2 ≤ 1 := by linarith [phi_bounds.2]
    nlinarith
  rcases eq_or_lt_of_le hy1 with rfl | hy_lt1
  · simp only [mul_one, binEnt_one, mul_zero, add_zero]
    have hnn := binEnt_nonneg hx0 hx1
    have hlt : phi / 2 ≤ 1 := by linarith [phi_bounds.2]
    nlinarith
  -- Both `x, y ∈ (0, 1)`: combine `g_midpoint_concave` on `a = √x, b = √y` with `binEnt_sq_ge_phi_mul` on `√(x*y)`!
  set a := Real.sqrt x
  set b := Real.sqrt y
  have ha0 : 0 < a := Real.sqrt_pos.mpr hx_pos
  have hb0 : 0 < b := Real.sqrt_pos.mpr hy_pos
  have ha2 : a ^ 2 = x := Real.sq_sqrt hx0
  have hb2 : b ^ 2 = y := Real.sq_sqrt hy0
  have ha1 : a < 1 := by nlinarith
  have hb1 : b < 1 := by nlinarith
  have hconc := g_midpoint_concave ha0 ha1 hb0 hb1
  rw [ha2, hb2] at hconc
  have hab_nn : 0 ≤ a * b := mul_nonneg ha0.le hb0.le
  have hab_le : a * b ≤ 1 := by nlinarith
  have hsq := binEnt_sq_ge_phi_mul hab_nn hab_le
  have hab2 : (a * b) ^ 2 = x * y := by rw [mul_pow, ha2, hb2]
  rw [hab2] at hsq
  have h1 : (phi / 2) * (binEnt x / x + binEnt y / y) ≤ binEnt (x * y) / (x * y) := by
    have hdiv : phi * (binEnt (a * b) / (a * b)) ≤ binEnt (x * y) / (x * y) := by
      have hab_pos : 0 < a * b := mul_pos ha0 hb0
      have hxy_pos : 0 < x * y := mul_pos hx_pos hy_pos
      have hrew : phi * (binEnt (a * b) / (a * b)) = phi * (a * b) * binEnt (a * b) / (x * y) := by
        rw [← hab2]; field_simp [hab_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right hsq hxy_pos.le
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos hx_pos hy_pos).le
  have hL : x * y * ((phi / 2) * (binEnt x / x + binEnt y / y)) =
      (phi / 2) * (y * binEnt x + x * binEnt y) := by
    field_simp [hx_pos.ne', hy_pos.ne']
  have hR : x * y * (binEnt (x * y) / (x * y)) = binEnt (x * y) := by
    field_simp [hx_pos.ne', hy_pos.ne']
  linarith

/-- **Proof Milestone 1 (End-to-End Gilmer–Sawin–AHS–Chase–Lovett–Pebody–Boppana Theorem)**:
Every finite union-closed family `F` of finite sets containing at least one nonempty set
has an element belonging to at least `(3 - √5) / 2` (`≈ 0.381966011...`) of the sets in `F`. -/
theorem frankl_union_closed_golden_ratio {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (huc : IsUnionClosed F) (hne : HasNonemptySet F) :
    ∃ x, (3 - Real.sqrt 5) / 2 ≤ elementFreq F x := by
  have hphi_pos : 0 < phi / 2 := by linarith [phi_bounds.1]
  have hc1 : (3 - Real.sqrt 5) / 2 ≤ 1 := by linarith [sqrt5_bounds.1]
  have hthresh : 1 ≤ 2 * (phi / 2) * (1 - (3 - Real.sqrt 5) / 2) := by
    unfold phi
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact master_product_weighted_reduction hphi_pos hc1 hthresh
    (fun _ _ hx0 hx1 hy0 hy1 => boppana_ahs_ineq hx0 hx1 hy0 hy1) F huc hne

end FranklEntropy

end
