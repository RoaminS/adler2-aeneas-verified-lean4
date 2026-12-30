module
public import VcAdler2Aeneas

@[expose] public section

theorem VcAdler2Aeneas.vc05_compute_total_and_rfc1950_equiv :
    VcAdler2Aeneas.Stmt1_ComputeTotalAndRfc1950 :=
  VcAdler2Aeneas.total

theorem VcAdler2Aeneas.vc05_adler32_slice_eq_rfc1950 :
    VcAdler2Aeneas.Stmt2_Adler32SliceEqRfc1950 :=
  VcAdler2Aeneas.sliceCorrect

theorem VcAdler2Aeneas.vc05_streaming_and_resume_homomorphism :
    VcAdler2Aeneas.Stmt3_StreamingResumeHom :=
  VcAdler2Aeneas.streaming

theorem VcAdler2Aeneas.vc05_nmax_5552_sharp_overflow_threshold :
    VcAdler2Aeneas.Stmt4_Nmax5552Sharp :=
  VcAdler2Aeneas.sharp

theorem VcAdler2Aeneas.vc05_bug_injection_and_wiki_cert :
    VcAdler2Aeneas.Stmt5_BugInjectionAndWikiCert :=
  VcAdler2Aeneas.mutations
