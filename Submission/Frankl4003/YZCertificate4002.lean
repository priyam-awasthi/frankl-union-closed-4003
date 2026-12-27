module
-- Adapted from lukeivers/frankl-union-closed-4002-lean4 @ 5a66e6cc (Apache-2.0): imports renamed to Submission.Frankl4003.*.

public import Submission.Frankl4003.YangZhangReduction
public import Submission.Frankl4003.YZCertificateData
public import Submission.Frankl4003.YZPairs01
public import Submission.Frankl4003.YZCorners01
public import Submission.Frankl4003.YZPairs02
public import Submission.Frankl4003.YZCorners02
public import Submission.Frankl4003.YZPairs03
public import Submission.Frankl4003.YZCorners03
public import Submission.Frankl4003.YZPairs04
public import Submission.Frankl4003.YZCorners04
public import Submission.Frankl4003.YZPairs05
public import Submission.Frankl4003.YZCorners05
public import Submission.Frankl4003.YZPairs06
public import Submission.Frankl4003.YZCorners06
public import Submission.Frankl4003.YZPairs07
public import Submission.Frankl4003.YZCorners07
public import Submission.Frankl4003.YZPairs08
public import Submission.Frankl4003.YZCorners08
public import Submission.Frankl4003.YZPairs09
public import Submission.Frankl4003.YZCorners09
public import Submission.Frankl4003.YZPairs10
public import Submission.Frankl4003.YZCorners10
public import Submission.Frankl4003.YZPairs11
public import Submission.Frankl4003.YZCorners11
public import Submission.Frankl4003.YZPairs12
public import Submission.Frankl4003.YZCorners12

@[expose] public section

open YZCertCheck YZCertificateData YangZhangReduction

namespace YZCertificate4002

def bands12 : Fin 12 → BandSpec
  | ⟨0, _⟩ => band01
  | ⟨1, _⟩ => band02
  | ⟨2, _⟩ => band03
  | ⟨3, _⟩ => band04
  | ⟨4, _⟩ => band05
  | ⟨5, _⟩ => band06
  | ⟨6, _⟩ => band07
  | ⟨7, _⟩ => band08
  | ⟨8, _⟩ => band09
  | ⟨9, _⟩ => band10
  | ⟨10, _⟩ => band11
  | ⟨11, _⟩ => band12

theorem cert4002_covers (e : ℝ) (hlo : (1 / 5000 : ℝ) < e) (hhi : e ≤ Real.log 2) :
    ∃ i : Fin 12,
      ((bands12 i).loNum : ℝ) / ((bands12 i).loDen : ℝ) ≤ e ∧
      e ≤ ((bands12 i).hiNum : ℝ) / ((bands12 i).hiDen : ℝ) := by
  have hlog2 : Real.log 2 < (7 / 10 : ℝ) := by
    have h := RationalLogCert.log2_bounds.2
    unfold RationalLogCert.log2Hi at h
    push_cast at h
    linarith
  by_cases h0 : e ≤ (800 / 1000000 : ℝ)
  · exact ⟨⟨0, by decide⟩, by simp [bands12, band01]; linarith, by simp [bands12, band01]; linarith⟩
  ·
    by_cases h1 : e ≤ (2700 / 1000000 : ℝ)
    · exact ⟨⟨1, by decide⟩, by simp [bands12, band02]; linarith, by simp [bands12, band02]; linarith⟩
    ·
      by_cases h2 : e ≤ (8000 / 1000000 : ℝ)
      · exact ⟨⟨2, by decide⟩, by simp [bands12, band03]; linarith, by simp [bands12, band03]; linarith⟩
      ·
        by_cases h3 : e ≤ (20000 / 1000000 : ℝ)
        · exact ⟨⟨3, by decide⟩, by simp [bands12, band04]; linarith, by simp [bands12, band04]; linarith⟩
        ·
          by_cases h4 : e ≤ (44000 / 1000000 : ℝ)
          · exact ⟨⟨4, by decide⟩, by simp [bands12, band05]; linarith, by simp [bands12, band05]; linarith⟩
          ·
            by_cases h5 : e ≤ (85000 / 1000000 : ℝ)
            · exact ⟨⟨5, by decide⟩, by simp [bands12, band06]; linarith, by simp [bands12, band06]; linarith⟩
            ·
              by_cases h6 : e ≤ (155000 / 1000000 : ℝ)
              · exact ⟨⟨6, by decide⟩, by simp [bands12, band07]; linarith, by simp [bands12, band07]; linarith⟩
              ·
                by_cases h7 : e ≤ (260000 / 1000000 : ℝ)
                · exact ⟨⟨7, by decide⟩, by simp [bands12, band08]; linarith, by simp [bands12, band08]; linarith⟩
                ·
                  by_cases h8 : e ≤ (350000 / 1000000 : ℝ)
                  · exact ⟨⟨8, by decide⟩, by simp [bands12, band09]; linarith, by simp [bands12, band09]; linarith⟩
                  ·
                    by_cases h9 : e ≤ (440000 / 1000000 : ℝ)
                    · exact ⟨⟨9, by decide⟩, by simp [bands12, band10]; linarith, by simp [bands12, band10]; linarith⟩
                    ·
                      by_cases h10 : e ≤ (555000 / 1000000 : ℝ)
                      · exact ⟨⟨10, by decide⟩, by simp [bands12, band11]; linarith, by simp [bands12, band11]; linarith⟩
                      ·
                        exact ⟨⟨11, by decide⟩, by simp [bands12, band12]; linarith, by simp [bands12, band12]; linarith⟩

def cert4002 : YZBandCover4002 where
  numBands := 12
  bands := bands12
  wellFormed := fun i => by
    fin_cases i
    · exact band01_wf
    · exact band02_wf
    · exact band03_wf
    · exact band04_wf
    · exact band05_wf
    · exact band06_wf
    · exact band07_wf
    · exact band08_wf
    · exact band09_wf
    · exact band10_wf
    · exact band11_wf
    · exact band12_wf
  pairsValid := fun i => by
    fin_cases i
    · exact YZPairs01.band01_pairs_valid
    · exact YZPairs02.band02_pairs_valid
    · exact YZPairs03.band03_pairs_valid
    · exact YZPairs04.band04_pairs_valid
    · exact YZPairs05.band05_pairs_valid
    · exact YZPairs06.band06_pairs_valid
    · exact YZPairs07.band07_pairs_valid
    · exact YZPairs08.band08_pairs_valid
    · exact YZPairs09.band09_pairs_valid
    · exact YZPairs10.band10_pairs_valid
    · exact YZPairs11.band11_pairs_valid
    · exact YZPairs12.band12_pairs_valid
  cornersValid := fun i => by
    fin_cases i
    · exact YZCorners01.band01_corners_valid
    · exact YZCorners02.band02_corners_valid
    · exact YZCorners03.band03_corners_valid
    · exact YZCorners04.band04_corners_valid
    · exact YZCorners05.band05_corners_valid
    · exact YZCorners06.band06_corners_valid
    · exact YZCorners07.band07_corners_valid
    · exact YZCorners08.band08_corners_valid
    · exact YZCorners09.band09_corners_valid
    · exact YZCorners10.band10_corners_valid
    · exact YZCorners11.band11_corners_valid
    · exact YZCorners12.band12_corners_valid
  m_ok := fun i => by
    fin_cases i <;> simp [bands12, band01, band02, band03, band04, band05, band06, band07, band08, band09, band10, band11, band12]
  covers := cert4002_covers

end YZCertificate4002

end
