-- Big O Speedrun submission (union-closed): c >= 4003/10000 = 0.4003.
-- Builds on lukeivers/frankl-union-closed-4002-lean4 @ 5a66e6cc (Apache-2.0) and
-- Yang & Zhang (hexagon:2612.01413v1), tightening the 12-band dual multipliers (`band01Cols..band12Cols`)
-- and threshold (`2999/5000 -> 5997/10000`) while keeping all 70,626 certified record pairs unchanged.
import Submission.UnionClosedStatement
import Submission.Frankl4003.YZCertificate4002

open Finset

theorem Race.bound {n : Type*} [DecidableEq n] {A : Finset (Finset n)}
    [Nonempty n]
    (h_ne_singleton_empty : A ≠ {∅})
    (h_union_closed : BigOSpeedrun.UnionClosed.IsUnionClosed A) :
    ∃ i : n, ((4003 : ℚ) / 10000) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_cases hA : A = ∅
  · subst hA
    exact ⟨Classical.arbitrary n, by simp⟩
  · have hne : FranklEntropy.HasNonemptySet A := by
      have hnonempty : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
      by_contra h
      push_neg at h
      apply h_ne_singleton_empty
      ext S
      simp only [Finset.mem_singleton]
      constructor
      · intro hS
        exact Finset.not_nonempty_iff_eq_empty.mp (by
          intro hS_ne
          exact h ⟨S, hS, hS_ne⟩)
      · rintro rfl
        obtain ⟨T, hT⟩ := hnonempty
        have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp (by
          intro hT_ne
          exact h ⟨T, hT, hT_ne⟩)
        exact hTe ▸ hT
    have huc : FranklEntropy.IsUnionClosed A := fun X hX Y hY => h_union_closed X hX Y hY
    obtain ⟨i, hi⟩ :=
      YangZhangReduction.frankl_union_closed_nat_of_cert YZCertificate4002.cert4002 A huc hne
    refine ⟨i, ?_⟩
    have hi_q : (#A : ℚ) * 4003 < (#{x ∈ A | i ∈ x} : ℚ) * 10000 := by exact_mod_cast hi
    linarith
