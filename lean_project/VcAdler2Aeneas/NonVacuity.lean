module
public import VcAdler2Aeneas.BugInjection

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
namespace VcAdler2Aeneas

def emptySlice : Bytes := Slice.from [] (by simp)
def fourSlice : Bytes := Slice.from [0#u8,0#u8,1#u8,0#u8] (by scalar_tac)
def wikiSlice : Bytes := Slice.from wikipediaBytes (by unfold wikipediaBytes; scalar_tac)
def maximumState : adler2.Adler32 := ⟨65535#u16,65535#u16⟩

theorem emptyExample : adler2.adler32_slice emptySlice = ok 1#u32 := by
  obtain ⟨x,h,hx⟩ := sliceCorrect emptySlice
  simp [emptySlice] at hx
  exact h.trans (congrArg ok (UScalar.eq_of_val_eq
    (hx.trans (by decide : rfc1950Checksum [] = (1#u32).val))))

theorem fourExample : adler2.adler32_slice fourSlice = ok 0x00060002#u32 := by
  obtain ⟨x,h,hx⟩ := sliceCorrect fourSlice
  simp only [fourSlice,Slice.from_val] at hx
  exact h.trans (congrArg ok (UScalar.eq_of_val_eq
    (hx.trans (by decide : rfc1950Checksum [0#u8,0#u8,1#u8,0#u8] = (0x00060002#u32).val))))

theorem wikiExample : adler2.adler32_slice wikiSlice = ok 0x11E60398#u32 :=
  wiki wikiSlice (by simp [wikiSlice])

theorem resumeExample :
    adler2.Adler32.from_checksum 0xffffffff#u32 = ok maximumState ∧
    adler2.Adler32.write_slice maximumState emptySlice = ok ⟨14#u16,14#u16⟩ := by
  have he : pack maximumState = 0xffffffff#u32 := by
    apply UScalar.eq_of_val_eq
    rw [packVal]
    decide
  constructor
  · rw [← he]
    exact resumePack _
  · obtain ⟨x,h,ha,hb,_,_⟩ := total maximumState emptySlice
    simp only [emptySlice,Slice.from_val] at ha hb
    exact h.trans (congrArg ok (stateEq _ _
      (ha.trans (by decide)) (hb.trans (by decide))))
end VcAdler2Aeneas
