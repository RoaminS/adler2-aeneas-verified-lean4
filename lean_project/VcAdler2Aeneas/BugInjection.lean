module
public import VcAdler2Aeneas.Proofs

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
namespace VcAdler2Aeneas

theorem wiki (s : Slice Std.U8) (hs : s.val = wikipediaBytes) :
    adler2.adler32_slice s = ok 0x11E60398#u32 := by
  obtain ⟨x,h,hx⟩ := sliceCorrect s
  rw [hs] at hx
  exact h.trans (congrArg ok (UScalar.eq_of_val_eq
    (hx.trans (by decide : rfc1950Checksum wikipediaBytes = (0x11E60398#u32).val))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem mutations : Stmt5_BugInjectionAndWikiCert := by
  exact ⟨wiki,sharp.2 5553 le_rfl,by decide,by decide,by decide⟩
end VcAdler2Aeneas
