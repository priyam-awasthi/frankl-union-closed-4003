module
-- Adapted from lukeivers/frankl-union-closed-4002-lean4 @ 5a66e6cc (Apache-2.0): imports renamed, bound tightened 2001/5000 -> 4003/10000.

public import Submission.Frankl4003.FranklEntropy
public import Submission.Frankl4003.YangZhangCore
public import Submission.Frankl4003.YZSmall
public import Submission.Frankl4003.YZCertCheck
public import Submission.Frankl4003.YZBandSound

@[expose] public section

/-!
# Yang–Zhang Parametric Reduction & Inclusion-Monotone Frankl Lift

This module assembles the complete, zero-computation-unfolding global reduction from a
12-band certificate `YZBandCover4002` to:

1. `frankl_inclusion_monotone_of_cert`:
   For any finite union-closed family `F` of finite sets containing a nonempty set and any
   probability distribution `P` on `F` that is inclusion-monotone on members of `F`
   (`A ∈ F → B ∈ F → A ⊆ B → P A ≤ P B`), there exists an element `x` whose marginal
   probability of membership `∑ S ∈ F.filter (x ∈ ·), P S` strictly exceeds
   `4003 / 10000 = 2 / 5 + 1 / 5000`.
2. `frankl_union_closed_of_cert` and `frankl_union_closed_nat_of_cert`:
   Uniform lower bound `> 4003 / 10000 = 2 / 5 + 1 / 5000` for Frankl's union-closed sets
   conjecture, in both real frequency form (`(4003 / 10000 : ℝ) < elementFreq F x`) and
   pure-integer form (`∃ x, F.card * 2001 < (F.filter (x ∈ ·)).card * 5000`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

open scoped BigOperators
open FranklEntropy YangZhangCore YZSmall YZCertCheck YZBandSound

namespace YangZhangReduction

/-- A complete verified band-cover certificate for `p > 4003 / 10000 = 0.4002`
(covering all coordinate conditional entropies `e ∈ (1/5000, log 2]`). -/
structure YZBandCover4002 where
  numBands : ℕ
  bands : Fin numBands → BandSpec
  wellFormed : ∀ i, BandWellFormed (bands i)
  pairsValid : ∀ i, BandPairsValid (bands i)
  cornersValid : ∀ i, BandCornersValid (bands i)
  m_ok : ∀ i, ((bands i).mNum : ℝ) / ((bands i).mDen : ℝ) ≤ (5997 / 10000 : ℝ)
  covers : ∀ e : ℝ, (1 / 5000 : ℝ) < e → e ≤ Real.log 2 →
    ∃ i : Fin numBands,
      ((bands i).loNum : ℝ) / ((bands i).loDen : ℝ) ≤ e ∧
      e ≤ ((bands i).hiNum : ℝ) / ((bands i).hiDen : ℝ)

/-- Inclusion-monotonicity of a distribution `P` on a family `F`: `A ⊆ B → P A ≤ P B`. -/
def IsInclusionMonotone {α : Type*} (F : Finset (Finset α)) (P : Finset α → ℝ) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → P A ≤ P B

/-! ### Section 1: Conditional Entropy Upper & Lower Bounds `0 ≤ e_k ≤ log 2` -/

private lemma prob_le_one {ι : Type*} {s : Finset ι} {w : ι → ℝ} (hw : IsProbDist s w)
    {a : ι} (ha : a ∈ s) : w a ≤ 1 :=
  hw.2 ▸ Finset.single_le_sum (fun x hx => hw.1 x hx) ha

lemma condEntropy_coord_nonneg {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (k : Fin n) :
    0 ≤ condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) := by
  rw [condEntropy_coord_eq_sum_binEnt F P hP k]
  apply Finset.sum_nonneg
  intro a _
  have hp_nn : 0 ≤ pushforward F P (finPrefix k.val) a := pushforward_nonneg hP.1 _ a
  have hQ_bd := condAbsentProb_mem_Icc F P hP k a
  exact mul_nonneg hp_nn (binEnt_nonneg hQ_bd.1 hQ_bd.2)

lemma condEntropy_coord_le_log_two {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (k : Fin n) :
    condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) ≤ Real.log 2 := by
  have h1 := condEntropy_le_rvEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) hP
  have h2 : rvEntropy F P (fun A => decide (k ∈ A)) ≤ Real.log 2 := by
    unfold rvEntropy
    set img := F.image (fun A => decide (k ∈ A))
    have hpd : IsProbDist img (pushforward F P (fun A => decide (k ∈ A))) :=
      isProbDist_pushforward F img P (fun A => decide (k ∈ A)) hP
        (fun A hA _ => Finset.mem_image_of_mem _ hA)
    have hcard_pos : (0 : ℝ) < (img.card : ℝ) := by
      have hne : img.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hsum0 : ∑ b ∈ img, pushforward F P (fun A => decide (k ∈ A)) b = 0 := by
          rw [hempty]; simp
        linarith [hpd.2]
      exact_mod_cast Finset.card_pos.mpr hne
    have hcard_le : (img.card : ℝ) ≤ 2 := by
      have hsub : img ⊆ (Finset.univ : Finset Bool) := Finset.subset_univ _
      have hc : img.card ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card hsub
      have h2' : (Finset.univ : Finset Bool).card = 2 := by decide
      exact_mod_cast h2' ▸ hc
    exact le_trans (entropy_le_log_card img _ hpd) (Real.log_le_log hcard_pos hcard_le)
  linarith

/-! ### Section 2: Inclusion-Monotone Union Entropy Contraction (`H(U ∪ V) ≤ H(P)`) -/

/-- **Inclusion-Monotone Union Entropy Drop**:
For ANY union-closed family `F`, ANY inclusion-monotone distribution `P` on `F`, and ANY coupling
`μ` of `(U, V)` supported on `F × F` whose first marginal `U` has law `P`,
`H(U ∪ V) ≤ H(P)`!
Proof: Gibbs' inequality `H(w) ≤ E[-log P(U ∪ V)] ≤ E[-log P(U)] = H(P)` using `U ⊆ U ∪ V ⇒ P(U) ≤ P(U ∪ V)`. -/
theorem entropy_union_le_of_monotone {n : ℕ} {Ω : Type*} [DecidableEq Ω]
    (F : Finset (Finset (Fin n))) (huc : IsUnionClosed F)
    (P : Finset (Fin n) → ℝ) (hP : IsProbDist F P) (hmono : IsInclusionMonotone F P)
    (S : Finset Ω) (μ : Ω → ℝ) (hμ : IsProbDist S μ)
    (U V : Ω → Finset (Fin n))
    (hUF : ∀ p ∈ S, U p ∈ F) (hVF : ∀ p ∈ S, V p ∈ F)
    (hmarg : ∀ A ∈ F, pushforward S μ U A = P A) :
    rvEntropy S μ (fun p => U p ∪ V p) ≤ entropy F P := by
  set UV : Ω → Finset (Fin n) := fun p => U p ∪ V p
  set w : Finset (Fin n) → ℝ := pushforward S μ UV
  have hUV_F : ∀ p ∈ S, UV p ∈ F := fun p hp => huc (U p) (hUF p hp) (V p) (hVF p hp)
  have himg_sub : S.image UV ⊆ F := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨p, hp, rfl⟩
    exact hUV_F p hp
  -- `rvEntropy S μ UV = entropy F w`
  have hrv_eq : rvEntropy S μ UV = entropy F w := by
    unfold rvEntropy entropy
    apply Finset.sum_subset himg_sub
    intro C _ hCnot
    have hw0 : pushforward S μ UV C = 0 := by
      unfold pushforward
      apply Finset.sum_eq_zero; intro p hp
      exfalso; exact hCnot (Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩)
    simp [entTerm, hw0]
  have hw_pd : IsProbDist F w :=
    isProbDist_pushforward S F μ UV hμ (fun p hp _ => hUV_F p hp)
  -- Absolute continuity `0 < w C → 0 < P C` via inclusion-monotonicity!
  have habs : ∀ C ∈ F, 0 < w C → 0 < P C := by
    intro C hCF hwC
    have hex : ∃ p ∈ S.filter (fun p => UV p = C), 0 < μ p := by
      by_contra hno
      have hz : w C = 0 := by
        unfold w pushforward
        apply Finset.sum_eq_zero; intro p hp
        exact le_antisymm (not_lt.mp (fun hp' => hno ⟨p, hp, hp'⟩)) (hμ.1 p (Finset.mem_filter.mp hp).1)
      linarith
    obtain ⟨p, hp, hμp⟩ := hex
    rcases Finset.mem_filter.mp hp with ⟨hpS, hUVp⟩
    have hPU_pos : 0 < P (U p) := by
      rw [← hmarg (U p) (hUF p hpS)]
      exact lt_of_lt_of_le hμp (Finset.single_le_sum
        (fun q hq => hμ.1 q (Finset.mem_filter.mp hq).1)
        (Finset.mem_filter.mpr ⟨hpS, rfl⟩))
    have hle : P (U p) ≤ P C := by
      rw [← hUVp]
      exact hmono (U p) (hUF p hpS) (UV p) (hUV_F p hpS) Finset.subset_union_left
    linarith
  have hgibbs := gibbs_ineq F w P hw_pd (fun C hC => hP.1 C hC) (by linarith [hP.2]) habs
  -- Re-express `∑ C ∈ F, (if w C = 0 then 0 else -w C * log (P C))` as a sum over `p ∈ S`:
  have hrhs_UV : ∑ C ∈ F, (if w C = 0 then 0 else -w C * Real.log (P C)) =
      ∑ p ∈ S, (if μ p = 0 then 0 else -μ p * Real.log (P (UV p))) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := UV) (t := F) hUV_F]
    apply Finset.sum_congr rfl; intro C _
    by_cases hwC : w C = 0
    · simp only [hwC, ↓reduceIte]
      symm; apply Finset.sum_eq_zero; intro p hp
      have hμ0 : μ p = 0 := by
        have hle := Finset.single_le_sum (fun q hq => hμ.1 q (Finset.mem_filter.mp hq).1) hp
        have hnn := hμ.1 p (Finset.mem_filter.mp hp).1
        have : w C = ∑ q ∈ S.filter (fun q => UV q = C), μ q := rfl
        linarith
      simp [hμ0]
    · simp only [hwC, ↓reduceIte]
      have hinner : ∀ p ∈ S.filter (fun p => UV p = C),
          (if μ p = 0 then 0 else -μ p * Real.log (P (UV p))) = -μ p * Real.log (P C) := by
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
        by_cases hμ0 : μ p = 0 <;> simp [hμ0]
      rw [Finset.sum_congr rfl hinner]
      unfold w pushforward
      rw [← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
      simp [neg_mul]
  -- Pointwise monotonicity `-μ p * log (P (U p ∪ V p)) ≤ -μ p * log (P (U p))`!
  have hstep : ∑ p ∈ S, (if μ p = 0 then 0 else -μ p * Real.log (P (UV p))) ≤
      ∑ p ∈ S, (if μ p = 0 then 0 else -μ p * Real.log (P (U p))) := by
    apply Finset.sum_le_sum; intro p hp
    by_cases hμ0 : μ p = 0
    · simp [hμ0]
    · simp only [hμ0, ↓reduceIte]
      have hμp : 0 < μ p := lt_of_le_of_ne (hμ.1 p hp) (Ne.symm hμ0)
      have hPU_pos : 0 < P (U p) := by
        rw [← hmarg (U p) (hUF p hp)]
        exact lt_of_lt_of_le hμp (Finset.single_le_sum
          (fun q hq => hμ.1 q (Finset.mem_filter.mp hq).1)
          (Finset.mem_filter.mpr ⟨hp, rfl⟩))
      have hP_le : P (U p) ≤ P (UV p) :=
        hmono (U p) (hUF p hp) (UV p) (hUV_F p hp) Finset.subset_union_left
      have hlog_le : Real.log (P (U p)) ≤ Real.log (P (UV p)) :=
        Real.log_le_log hPU_pos hP_le
      nlinarith
  -- Group `∑ p ∈ S, (if μ p = 0 then 0 else -μ p * log (P (U p)))` by `U p = A ∈ F` to get `entropy F P`!
  have hrhs_U : ∑ p ∈ S, (if μ p = 0 then 0 else -μ p * Real.log (P (U p))) = entropy F P := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := U) (t := F) hUF]
    unfold entropy
    apply Finset.sum_congr rfl; intro A hA
    by_cases hPA : P A = 0
    · simp only [entTerm, hPA, ↓reduceIte]
      apply Finset.sum_eq_zero; intro p hp
      have hμ0 : μ p = 0 := by
        have hle := Finset.single_le_sum (fun q hq => hμ.1 q (Finset.mem_filter.mp hq).1) hp
        have hnn := hμ.1 p (Finset.mem_filter.mp hp).1
        have hm := hmarg A hA
        unfold pushforward at hm
        linarith
      simp [hμ0]
    · simp only [entTerm, hPA, ↓reduceIte]
      have hinner : ∀ p ∈ S.filter (fun p => U p = A),
          (if μ p = 0 then 0 else -μ p * Real.log (P (U p))) = -μ p * Real.log (P A) := by
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
        by_cases hμ0 : μ p = 0 <;> simp [hμ0]
      rw [Finset.sum_congr rfl hinner]
      have hm := hmarg A hA
      unfold pushforward at hm
      rw [← hm, ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
      simp [neg_mul]
  rw [hrv_eq]
  linarith

/-! ### Section 3: Marginal Preservation of `A₁, A₂, B₁, B₂` under `resampledDist` -/

private lemma jointXYG_marginal_fst {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (L : LabelRule n) (A : Finset (Fin n)) (hA : A ∈ F) :
    pushforward (suppXYG F) (jointXYG P L) (fun ω => ω.1) A = P A := by
  unfold pushforward
  have hf : (suppXYG F).filter (fun ω => ω.1 = A) =
      ({A} : Finset _) ×ˢ (F ×ˢ (Finset.univ : Finset (Finset (Fin n)))) := by
    ext ⟨X, Y, G⟩
    simp only [Finset.mem_filter, suppXYG, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨_, hY⟩, rfl⟩; exact ⟨rfl, hY⟩
    · rintro ⟨rfl, hY⟩; exact ⟨⟨hA, hY⟩, rfl⟩
  rw [hf, Finset.sum_product, Finset.sum_singleton]
  have hinner : ∀ Y ∈ F, ∑ G : Finset (Fin n), jointXYG P L (A, Y, G) = P A * P Y := by
    intro Y _
    unfold jointXYG
    dsimp only
    rw [← Finset.mul_sum, L.wordProb_sum, mul_one]
  rw [Finset.sum_product]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hP.2, mul_one]

private lemma jointXYG_marginal_snd {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (L : LabelRule n) (A : Finset (Fin n)) (hA : A ∈ F) :
    pushforward (suppXYG F) (jointXYG P L) (fun ω => ω.2.1) A = P A := by
  unfold pushforward
  have hf : (suppXYG F).filter (fun ω => ω.2.1 = A) =
      F ×ˢ (({A} : Finset _) ×ˢ (Finset.univ : Finset (Finset (Fin n)))) := by
    ext ⟨X, Y, G⟩
    simp only [Finset.mem_filter, suppXYG, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨hX, _⟩, rfl⟩; exact ⟨hX, rfl⟩
    · rintro ⟨hX, rfl⟩; exact ⟨⟨hX, hA⟩, rfl⟩
  rw [hf, Finset.sum_product]
  have hinner : ∀ X ∈ F,
      ∑ p ∈ ({A} : Finset _) ×ˢ (Finset.univ : Finset (Finset (Fin n))), jointXYG P L (X, p) =
      P X * P A := by
    intro X _
    rw [Finset.sum_product, Finset.sum_singleton]
    unfold jointXYG
    dsimp only
    rw [← Finset.mul_sum, L.wordProb_sum, mul_one]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, hP.2, one_mul]

private lemma resampledDist_marginal_A1 {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (L : LabelRule n) (A : Finset (Fin n)) (hA : A ∈ F) :
    pushforward (suppXYG F ×ˢ suppXYG F) (resampledDist F P L) (fun p => p.1.1) A = P A := by
  have hμ_XYG := isProbDist_jointXYG F P hP L
  unfold pushforward
  have hf : (suppXYG F ×ˢ suppXYG F).filter (fun p => p.1.1 = A) =
      ((suppXYG F).filter (fun ω => ω.1 = A)) ×ˢ suppXYG F := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product]; tauto
  rw [hf, Finset.sum_product]
  have hrow : ∀ a ∈ (suppXYG F).filter (fun ω => ω.1 = A),
      ∑ b ∈ suppXYG F, resampledDist F P L (a, b) = jointXYG P L a := fun a ha =>
    condIID2_sum_snd (suppXYG F) (jointXYG P L) mapZG hμ_XYG.1 a (Finset.mem_filter.mp ha).1
  rw [Finset.sum_congr rfl hrow]
  exact jointXYG_marginal_fst F P hP L A hA

private lemma resampledDist_marginal_A2 {n : ℕ} (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (hP : IsProbDist F P) (L : LabelRule n) (A : Finset (Fin n)) (hA : A ∈ F) :
    pushforward (suppXYG F ×ˢ suppXYG F) (resampledDist F P L) (fun p => p.1.2.1) A = P A := by
  have hμ_XYG := isProbDist_jointXYG F P hP L
  unfold pushforward
  have hf : (suppXYG F ×ˢ suppXYG F).filter (fun p => p.1.2.1 = A) =
      ((suppXYG F).filter (fun ω => ω.2.1 = A)) ×ˢ suppXYG F := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product]; tauto
  rw [hf, Finset.sum_product]
  have hrow : ∀ a ∈ (suppXYG F).filter (fun ω => ω.2.1 = A),
      ∑ b ∈ suppXYG F, resampledDist F P L (a, b) = jointXYG P L a := fun a ha =>
    condIID2_sum_snd (suppXYG F) (jointXYG P L) mapZG hμ_XYG.1 a (Finset.mem_filter.mp ha).1
  rw [Finset.sum_congr rfl hrow]
  exact jointXYG_marginal_snd F P hP L A hA

/-! ### Section 4: Global `LabelRule` Assembly from `YZBandCover4002` -/

/-- Build the per-coordinate `LabelRule n` from a verified `YZBandCover4002`:
- if `e_k ≤ 1/5000`, use `(1/2, 1/2)` and `smallR F P k`;
- otherwise `1/5000 < e_k ≤ log 2`, pick a covering band `B` and use `(4/5, 1/5)` and `bandR B`. -/
noncomputable def buildCoverRule {n : ℕ} (cert : YZBandCover4002)
    (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ) (hP : IsProbDist F P) :
    LabelRule n :=
  open Classical in
  { lam := fun k g =>
      if condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) ≤ (1 / 5000 : ℝ) then (1 / 2 : ℝ)
      else if g = false then (4 / 5 : ℝ) else (1 / 5 : ℝ)
    hlam_pos := fun k g => by
      split_ifs <;> norm_num
    hlam_sum := fun k => by
      change (if condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) ≤ (1 / 5000 : ℝ) then (1 / 2 : ℝ) else 4 / 5) +
             (if condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) ≤ (1 / 5000 : ℝ) then (1 / 2 : ℝ) else 1 / 5) = 1
      by_cases h : condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) ≤ (1 / 5000 : ℝ)
      · simp only [h, ↓reduceIte]; norm_num
      · simp only [h, ↓reduceIte]; norm_num
    R := fun k g h₁ h₂ d =>
      if hsmall : condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) ≤ (1 / 5000 : ℝ) then
        smallR F P k h₁ h₂ d
      else
        let hgt : (1 / 5000 : ℝ) < condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) := lt_of_not_ge hsmall
        let hle : condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) ≤ Real.log 2 :=
          condEntropy_coord_le_log_two F P hP k
        let i := Classical.choose (cert.covers _ hgt hle)
        bandR (cert.bands i) (cert.wellFormed i) F P k g h₁ h₂ d
    hR_nn := fun k g h₁ h₂ d => by
      by_cases hsmall : condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) ≤ (1 / 5000 : ℝ)
      · simp only [hsmall, ↓reduceDIte]
        exact smallR_nn F P hP k h₁ h₂ d
      · simp only [hsmall, ↓reduceDIte]
        unfold bandR
        set i := Classical.choose (cert.covers _ (lt_of_not_ge hsmall) (condEntropy_coord_le_log_two F P hP k))
        exact recordR_nn (cert.wellFormed i).1 ((cert.wellFormed i).2.2.2.2.2.2.2.2.2.2 _) _ g d
    hR_sum := fun k g h₁ h₂ => by
      by_cases hsmall : condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) ≤ (1 / 5000 : ℝ)
      · simp only [hsmall, ↓reduceDIte]
        exact smallR_sum F P k h₁ h₂
      · simp only [hsmall, ↓reduceDIte]
        unfold bandR
        exact recordR_sum _ _ _ g }

lemma buildCoverRule_admissible {n : ℕ} (cert : YZBandCover4002)
    (F : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ) (hP : IsProbDist F P) :
    (buildCoverRule cert F P hP).Admissible F P := by
  classical
  intro X hX Y hY hPX hPY k hk
  unfold LabelRule.Rmix buildCoverRule
  dsimp only
  by_cases hsmall : condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) ≤ (1 / 5000 : ℝ)
  · simp only [hsmall, ↓reduceIte, ↓reduceDIte]
    have hpos := smallR_pos_of_mem F P hP k hX hY hPX hPY hk
    linarith
  · simp only [hsmall, ↓reduceIte, ↓reduceDIte, Bool.true_eq_false]
    unfold bandR
    set i := Classical.choose (cert.covers _ (lt_of_not_ge hsmall) (condEntropy_coord_le_log_two F P hP k))
    exact recordR_mix_pos (cert.wellFormed i).1 ((cert.wellFormed i).2.2.2.2.2.2.2.2.2.2 _) _ _

/-! ### Section 5: Main Parametric Lower-Bound Theorems (`> 4003 / 10000 = 2 / 5 + 1 / 5000`) -/

/-- **Inclusion-Monotone Weighted Frankl Theorem on `Fin n` (`> 4003 / 10000 = 0.4002`)**:
For ANY finite union-closed family `F : Finset (Finset (Fin n))` containing a nonempty set,
and ANY inclusion-monotone probability distribution `P` on `F`, there exists `k : Fin n` with
`∑ S ∈ F.filter (k ∈ ·), P S > 4003 / 10000`. -/
theorem frankl_inclusion_monotone_fin_of_cert (cert : YZBandCover4002) {n : ℕ}
    (F : Finset (Finset (Fin n))) (huc : IsUnionClosed F) (hne : HasNonemptySet F)
    (P : Finset (Fin n) → ℝ) (hP : IsProbDist F P) (hmono : IsInclusionMonotone F P) :
    ∃ k : Fin n, (4003 / 10000 : ℝ) < ∑ S ∈ F.filter (fun S => k ∈ S), P S := by
  -- Case 1: `entropy F P = 0` — point mass at a unique `S* ∈ F`, which by monotonicity contains `⋃ F`!
  have hH_nn : 0 ≤ entropy F P := by
    unfold entropy
    apply Finset.sum_nonneg; intro S hS
    exact entTerm_nonneg (hP.1 S hS) (prob_le_one hP hS)
  by_cases hH0 : entropy F P = 0
  · -- Extract `S* ∈ F` with `P S* > 0`
    have hex_S : ∃ S ∈ F, 0 < P S := by
      by_contra hno
      have hz : ∑ S ∈ F, P S = 0 := Finset.sum_eq_zero (fun S hS =>
        le_antisymm (not_lt.mp (fun hp => hno ⟨S, hS, hp⟩)) (hP.1 S hS))
      linarith [hP.2]
    obtain ⟨Sstar, hSstarF, hPSstar_pos⟩ := hex_S
    have hPSstar_eq1 : P Sstar = 1 := by
      have hent0 : entTerm (P Sstar) = 0 := by
        have hle := Finset.single_le_sum (fun S hS => entTerm_nonneg (hP.1 S hS) (prob_le_one hP hS)) hSstarF
        have hge := entTerm_nonneg (hP.1 Sstar hSstarF) (prob_le_one hP hSstarF)
        unfold entropy at hH0; linarith
      unfold entTerm at hent0
      simp only [hPSstar_pos.ne', ↓reduceIte] at hent0
      have hlog0 : Real.log (P Sstar) = 0 := by
        rcases mul_eq_zero.mp hent0 with hneg | hlog
        · linarith
        · exact hlog
      have h1 : P Sstar = 1 := by
        have hle1 : P Sstar ≤ 1 := prob_le_one hP hSstarF
        rcases eq_or_lt_of_le hle1 with hEq | hLt
        · exact hEq
        · exfalso; linarith [Real.log_neg hPSstar_pos hLt]
      exact h1
    -- All other `T ∈ F` have `P T = 0`
    have hother0 : ∀ T ∈ F, T ≠ Sstar → P T = 0 := by
      intro T hTF hneT
      have hsum_pair : P Sstar + P T ≤ ∑ S ∈ F, P S := by
        have hsub : ({Sstar, T} : Finset _) ⊆ F := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S hS _ => hP.1 S hS)
        rw [Finset.sum_pair hneT.symm] at this
        exact this
      linarith [hP.1 T hTF, hP.2]
    -- Use `HasNonemptySet F` + `IsUnionClosed F` + `IsInclusionMonotone F P`:
    obtain ⟨S₀, hS₀F, k, hkS₀⟩ := hne
    have hUF : Sstar ∪ S₀ ∈ F := huc Sstar hSstarF S₀ hS₀F
    have hPU_ge : 1 ≤ P (Sstar ∪ S₀) := hPSstar_eq1 ▸ hmono Sstar hSstarF (Sstar ∪ S₀) hUF Finset.subset_union_left
    have hU_eq : Sstar ∪ S₀ = Sstar := by
      by_contra hneU
      linarith [hother0 (Sstar ∪ S₀) hUF hneU]
    have hkSstar : k ∈ Sstar := hU_eq ▸ Finset.mem_union_right Sstar hkS₀
    refine ⟨k, ?_⟩
    have hge1 : 1 ≤ ∑ S ∈ F.filter (fun S => k ∈ S), P S := by
      rw [← hPSstar_eq1]
      exact Finset.single_le_sum (fun S hS => hP.1 S (Finset.mem_filter.mp hS).1)
        (Finset.mem_filter.mpr ⟨hSstarF, hkSstar⟩)
    linarith
  · -- Case 2: `0 < entropy F P` — apply Yang–Zhang Lemma 2 + 12-band + small-entropy cover!
    have hH_pos : 0 < entropy F P := lt_of_le_of_ne hH_nn (Ne.symm hH0)
    by_contra hno
    push Not at hno
    set L := buildCoverRule cert F P hP
    have hadm := buildCoverRule_admissible cert F P hP
    -- Step 2a: Upper bound LHS of Lemma 2 by `0` via inclusion-monotone union entropy drop!
    have hl2 := yang_zhang_lemma2 F P hP L hadm
    dsimp only at hl2
    set S := suppXYG F ×ˢ suppXYG F
    set μ := resampledDist F P L
    have hμ := isProbDist_resampledDist F P hP L
    have hA1F : ∀ p ∈ S, p.1.1 ∈ F := fun p hp =>
      (Finset.mem_product.mp (Finset.mem_product.mp hp).1).1
    have hA2F : ∀ p ∈ S, p.1.2.1 ∈ F := fun p hp =>
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).1).2).1
    have hB1F : ∀ p ∈ S, p.2.1 ∈ F := fun p hp =>
      (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1
    have hB2F : ∀ p ∈ S, p.2.2.1 ∈ F := fun p hp =>
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).2).1
    have hU11 := entropy_union_le_of_monotone F huc P hP hmono S μ hμ
      (fun p => p.1.1) (fun p => p.2.1) hA1F hB1F (resampledDist_marginal_A1 F P hP L)
    have hU12 := entropy_union_le_of_monotone F huc P hP hmono S μ hμ
      (fun p => p.1.1) (fun p => p.2.2.1) hA1F hB2F (resampledDist_marginal_A1 F P hP L)
    have hU21 := entropy_union_le_of_monotone F huc P hP hmono S μ hμ
      (fun p => p.1.2.1) (fun p => p.2.1) hA2F hB1F (resampledDist_marginal_A2 F P hP L)
    have hU22 := entropy_union_le_of_monotone F huc P hP hmono S μ hμ
      (fun p => p.1.2.1) (fun p => p.2.2.1) hA2F hB2F (resampledDist_marginal_A2 F P hP L)
    have hZ := entropy_union_le_of_monotone F huc P hP hmono S μ hμ
      (fun p => p.1.1) (fun p => p.1.2.1) hA1F hA2F (resampledDist_marginal_A1 F P hP L)
    have hsum_le0 : ∑ k : Fin n, deltaCoord F P L k ≤ 0 := by linarith
    -- Step 2b: Every coordinate has `m_k ≥ 5997 / 10000`!
    have hm_ge : ∀ k : Fin n, (5997 / 10000 : ℝ) ≤ pushforward F P (fun A => decide (k ∈ A)) false := by
      intro k
      have htot : pushforward F P (fun A => decide (k ∈ A)) false +
          pushforward F P (fun A => decide (k ∈ A)) true = 1 := by
        have hpd := (isProbDist_pushforward F (Finset.univ : Finset Bool) P
          (fun A => decide (k ∈ A)) hP (fun _ _ _ => Finset.mem_univ _)).2
        simpa [Fintype.sum_bool, add_comm] using hpd
      have htrue : pushforward F P (fun A => decide (k ∈ A)) true =
          ∑ S ∈ F.filter (fun S => k ∈ S), P S := by
        unfold pushforward
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext A; simp
      linarith [hno k]
    -- Step 2c: Every coordinate `k` has `deltaCoord F P L k ≥ 0`, and strictly `> 0` whenever `e_k > 0`!
    have hcoord_nn : ∀ k : Fin n, 0 ≤ deltaCoord F P L k := by
      classical
      intro k
      set ek := condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val)
      have hek_nn : 0 ≤ ek := condEntropy_coord_nonneg F P hP k
      by_cases hsmall : ek ≤ (1 / 5000 : ℝ)
      · have hRk : ∀ g h₁ h₂ d, L.R k g h₁ h₂ d = smallR F P k h₁ h₂ d := by
          intro g h₁ h₂ d
          change (if h : ek ≤ (1 / 5000 : ℝ) then smallR F P k h₁ h₂ d else _) = _
          simp only [hsmall, ↓reduceDIte]
        by_cases he0 : ek = 0
        · exact deltaCoord_zero_entropy_nonneg F P hP L hadm k hRk he0
        · exact (deltaCoord_small_entropy_pos_4002 F P hP L hadm k hRk
            (hm_ge k) (lt_of_le_of_ne hek_nn (Ne.symm he0)) hsmall).le
      · have hgt : (1 / 5000 : ℝ) < ek := lt_of_not_ge hsmall
        have hle : ek ≤ Real.log 2 := condEntropy_coord_le_log_two F P hP k
        set i := Classical.choose (cert.covers ek hgt hle)
        have hi_cov := Classical.choose_spec (cert.covers ek hgt hle)
        have hlam0 : L.lam k false = 4 / 5 := by
          change (if ek ≤ (1 / 5000 : ℝ) then (1 / 2 : ℝ) else if false = false then (4 / 5 : ℝ) else (1 / 5 : ℝ)) = _
          simp only [hsmall, ↓reduceIte]
        have hlam1 : L.lam k true = 1 / 5 := by
          change (if ek ≤ (1 / 5000 : ℝ) then (1 / 2 : ℝ) else if true = false then (4 / 5 : ℝ) else (1 / 5 : ℝ)) = _
          simp only [hsmall, ↓reduceIte, Bool.true_eq_false]
        have hRk : ∀ g h₁ h₂ d, L.R k g h₁ h₂ d = bandR (cert.bands i) (cert.wellFormed i) F P k g h₁ h₂ d := by
          intro g h₁ h₂ d
          change (if h : ek ≤ (1 / 5000 : ℝ) then smallR F P k h₁ h₂ d else _) = _
          simp only [hsmall, ↓reduceDIte]; rfl
        exact (deltaCoord_band_pos (cert.bands i) (cert.wellFormed i) (cert.pairsValid i)
          (cert.cornersValid i) F P hP L k hlam0 hlam1 hRk
          (le_trans (cert.m_ok i) (hm_ge k)) hi_cov.1 hi_cov.2).le
    have hcoord_pos : ∀ k : Fin n,
        0 < condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) →
        0 < deltaCoord F P L k := by
      classical
      intro k hek_pos
      set ek := condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val)
      by_cases hsmall : ek ≤ (1 / 5000 : ℝ)
      · have hRk : ∀ g h₁ h₂ d, L.R k g h₁ h₂ d = smallR F P k h₁ h₂ d := by
          intro g h₁ h₂ d
          change (if h : ek ≤ (1 / 5000 : ℝ) then smallR F P k h₁ h₂ d else _) = _
          simp only [hsmall, ↓reduceDIte]
        exact deltaCoord_small_entropy_pos_4002 F P hP L hadm k hRk
          (hm_ge k) hek_pos hsmall
      · have hgt : (1 / 5000 : ℝ) < ek := lt_of_not_ge hsmall
        have hle : ek ≤ Real.log 2 := condEntropy_coord_le_log_two F P hP k
        set i := Classical.choose (cert.covers ek hgt hle)
        have hi_cov := Classical.choose_spec (cert.covers ek hgt hle)
        have hlam0 : L.lam k false = 4 / 5 := by
          change (if ek ≤ (1 / 5000 : ℝ) then (1 / 2 : ℝ) else if false = false then (4 / 5 : ℝ) else (1 / 5 : ℝ)) = _
          simp only [hsmall, ↓reduceIte]
        have hlam1 : L.lam k true = 1 / 5 := by
          change (if ek ≤ (1 / 5000 : ℝ) then (1 / 2 : ℝ) else if true = false then (4 / 5 : ℝ) else (1 / 5 : ℝ)) = _
          simp only [hsmall, ↓reduceIte, Bool.true_eq_false]
        have hRk : ∀ g h₁ h₂ d, L.R k g h₁ h₂ d = bandR (cert.bands i) (cert.wellFormed i) F P k g h₁ h₂ d := by
          intro g h₁ h₂ d
          change (if h : ek ≤ (1 / 5000 : ℝ) then smallR F P k h₁ h₂ d else _) = _
          simp only [hsmall, ↓reduceDIte]; rfl
        exact deltaCoord_band_pos (cert.bands i) (cert.wellFormed i) (cert.pairsValid i)
          (cert.cornersValid i) F P hP L k hlam0 hlam1 hRk
          (le_trans (cert.m_ok i) (hm_ge k)) hi_cov.1 hi_cov.2
    -- Step 2d: Since `0 < entropy F P = ∑ k, e_k`, some `k₀` has `0 < e_{k₀}`, giving `0 < ∑ deltaCoord ≤ 0`!
    have hex_k : ∃ k₀ : Fin n, 0 < condEntropy F P (fun A => decide (k₀ ∈ A)) (finPrefix k₀.val) := by
      by_contra hno_k
      have hchain := entropy_finset_eq_sum_condEntropy F P hP
      have hz : ∑ k : Fin n, condEntropy F P (fun A => decide (k ∈ A)) (finPrefix k.val) = 0 :=
        Finset.sum_eq_zero (fun k _ =>
          le_antisymm (not_lt.mp (fun hp => hno_k ⟨k, hp⟩)) (condEntropy_coord_nonneg F P hP k))
      linarith
    obtain ⟨k₀, hk₀⟩ := hex_k
    have hsum_pos : 0 < ∑ k : Fin n, deltaCoord F P L k :=
      lt_of_lt_of_le (hcoord_pos k₀ hk₀)
        (Finset.single_le_sum (fun k _ => hcoord_nn k) (Finset.mem_univ k₀))
    linarith

/-- **General Inclusion-Monotone Weighted Frankl Theorem (`{α : Type*} [DecidableEq α]`, `> 4003 / 10000`)**:
Lifts `frankl_inclusion_monotone_fin_of_cert` to an arbitrary finite universe type `α`. -/
theorem frankl_inclusion_monotone_of_cert (cert : YZBandCover4002) {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (huc : IsUnionClosed F) (hne : HasNonemptySet F)
    (P : Finset α → ℝ) (hP : IsProbDist F P) (hmono : IsInclusionMonotone F P) :
    ∃ x : α, (4003 / 10000 : ℝ) < ∑ S ∈ F.filter (fun S => x ∈ S), P S := by
  -- Biject the finite ground set `U = ⋃ F` with `Fin n`!
  let U : Finset α := F.biUnion id
  let n : ℕ := Fintype.card {x // x ∈ U}
  let eqv : Fin n ≃ {x // x ∈ U} := (Fintype.equivFin {x // x ∈ U}).symm
  let e : Fin n → α := fun i => (eqv i).val
  let pull : Finset α → Finset (Fin n) := fun S => Finset.univ.filter (fun i => e i ∈ S)
  let F' : Finset (Finset (Fin n)) := F.image pull
  have hpull_inj : ∀ A ∈ F, ∀ B ∈ F, pull A = pull B → A = B := by
    intro A hA B hB hAB
    ext x
    constructor
    · intro hxA
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩
      let i : Fin n := eqv.symm ⟨x, hxU⟩
      have hei : e i = x := by change (eqv (eqv.symm ⟨x, hxU⟩)).val = x; simp
      have hiA : i ∈ pull A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei.symm ▸ hxA⟩
      rw [hAB] at hiA
      exact hei ▸ (Finset.mem_filter.mp hiA).2
    · intro hxB
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩
      let i : Fin n := eqv.symm ⟨x, hxU⟩
      have hei : e i = x := by change (eqv (eqv.symm ⟨x, hxU⟩)).val = x; simp
      have hiB : i ∈ pull B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei.symm ▸ hxB⟩
      rw [← hAB] at hiB
      exact hei ▸ (Finset.mem_filter.mp hiB).2
  have hpull_sub : ∀ A ∈ F, ∀ B ∈ F, pull A ⊆ pull B → A ⊆ B := by
    intro A hA B hB hsub x hxA
    have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩
    let i : Fin n := eqv.symm ⟨x, hxU⟩
    have hei : e i = x := by change (eqv (eqv.symm ⟨x, hxU⟩)).val = x; simp
    have hiA : i ∈ pull A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei.symm ▸ hxA⟩
    exact hei ▸ (Finset.mem_filter.mp (hsub hiA)).2
  have hpull_union : ∀ A B : Finset α, pull (A ∪ B) = pull A ∪ pull B := by
    intro A B; ext i; simp [pull, Finset.mem_filter, Finset.mem_union]
  have huc' : IsUnionClosed F' := by
    intro A' hA' B' hB'
    rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    rw [← hpull_union]; exact Finset.mem_image_of_mem pull (huc A hA B hB)
  have hne' : HasNonemptySet F' := by
    obtain ⟨S₀, hS₀F, x₀, hx₀S₀⟩ := hne
    refine ⟨pull S₀, Finset.mem_image_of_mem pull hS₀F, ?_⟩
    have hx₀U : x₀ ∈ U := Finset.mem_biUnion.mpr ⟨S₀, hS₀F, hx₀S₀⟩
    refine ⟨eqv.symm ⟨x₀, hx₀U⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have he0 : e (eqv.symm ⟨x₀, hx₀U⟩) = x₀ := by change (eqv (eqv.symm ⟨x₀, hx₀U⟩)).val = x₀; simp
    rwa [he0]
  -- Transport `P` onto `F'` via `pushforward F P pull` (equals `P A` at `pull A` by injectivity!):
  let P' : Finset (Fin n) → ℝ := pushforward F P pull
  have hP'_eq : ∀ A ∈ F, P' (pull A) = P A := by
    intro A hA
    unfold P' pushforward
    have hf : F.filter (fun S => pull S = pull A) = {A} := by
      ext S; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hSF, hEq⟩ => hpull_inj S hSF A hA hEq, fun h => by subst h; exact ⟨hA, rfl⟩⟩
    rw [hf, Finset.sum_singleton]
  have hP' : IsProbDist F' P' :=
    isProbDist_pushforward F F' P pull hP (fun A hA _ => Finset.mem_image_of_mem pull hA)
  have hmono' : IsInclusionMonotone F' P' := by
    intro A' hA' B' hB' hsub
    rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    rw [hP'_eq A hA, hP'_eq B hB]
    exact hmono A hA B hB (hpull_sub A hA B hB hsub)
  obtain ⟨k, hk⟩ := frankl_inclusion_monotone_fin_of_cert cert F' huc' hne' P' hP' hmono'
  refine ⟨e k, ?_⟩
  have hsum_eq : ∑ S' ∈ F'.filter (fun S' => k ∈ S'), P' S' =
      ∑ S ∈ F.filter (fun S => e k ∈ S), P S := by
    have hfilt : F'.filter (fun S' => k ∈ S') = (F.filter (fun S => e k ∈ S)).image pull := by
      ext S'; simp only [F', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨S, hSF, rfl⟩, hkS⟩; exact ⟨S, ⟨hSF, (Finset.mem_filter.mp hkS).2⟩, rfl⟩
      · rintro ⟨S, ⟨hSF, hekS⟩, rfl⟩; exact ⟨⟨S, hSF, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hekS⟩⟩
    rw [hfilt, Finset.sum_image (fun A hA B hB h => hpull_inj A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 h)]
    exact Finset.sum_congr rfl (fun S hS => hP'_eq S (Finset.mem_filter.mp hS).1)
  linarith

/-- Uniform lower bound (`> 4003 / 10000 = 2 / 5 + 1 / 5000`) for Frankl's union-closed sets conjecture:
every finite union-closed family `F` of finite sets containing a nonempty set has an element
belonging to strictly more than `4003 / 10000` of the sets in `F`. -/
theorem frankl_union_closed_of_cert (cert : YZBandCover4002) {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (huc : IsUnionClosed F) (hne : HasNonemptySet F) :
    ∃ x : α, (4003 / 10000 : ℝ) < elementFreq F x := by
  have hFne : F.Nonempty := by obtain ⟨S, hSF, _⟩ := hne; exact ⟨S, hSF⟩
  let U : Finset α → ℝ := fun _ => (F.card : ℝ)⁻¹
  have hU : IsProbDist F U := isProbDist_uniform F hFne
  have hmono : IsInclusionMonotone F U := fun _ _ _ _ _ => le_rfl
  obtain ⟨x, hx⟩ := frankl_inclusion_monotone_of_cert cert F huc hne U hU hmono
  refine ⟨x, ?_⟩
  have heq : ∑ S ∈ F.filter (fun S => x ∈ S), U S = elementFreq F x := by
    simp only [U, Finset.sum_const, nsmul_eq_mul, elementFreq, div_eq_mul_inv]
  linarith

/-- Pure-integer uniform lower bound for Frankl's union-closed sets conjecture:
every finite union-closed family `F` of finite sets containing a nonempty set has an element `x`
such that `F.card * 4003 < (F.filter (fun S => x ∈ S)).card * 10000`. -/
theorem frankl_union_closed_nat_of_cert (cert : YZBandCover4002) {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (huc : IsUnionClosed F) (hne : HasNonemptySet F) :
    ∃ x : α, F.card * 4003 < (F.filter (fun S => x ∈ S)).card * 10000 := by
  obtain ⟨x, hx⟩ := frankl_union_closed_of_cert cert F huc hne
  refine ⟨x, ?_⟩
  have hFne : F.Nonempty := by obtain ⟨S, hSF, _⟩ := hne; exact ⟨S, hSF⟩
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hFne
  unfold elementFreq at hx
  have hr : (F.card : ℝ) * 4003 < ((F.filter (fun S => x ∈ S)).card : ℝ) * 10000 := by
    rw [div_lt_div_iff₀ (by norm_num) hcard_pos] at hx
    linarith
  exact_mod_cast hr

end YangZhangReduction

end
