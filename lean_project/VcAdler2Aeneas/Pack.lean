module
public import VcAdler2Aeneas.Ops

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
namespace VcAdler2Aeneas

open adler2.Adler32
def pack (s : adler2.Adler32) : Std.U32 :=
  ⟨((core.convert.num.FromU32U16.from s.b).bv <<< 16) ||| (core.convert.num.FromU32U16.from s.a).bv⟩

theorem checksumPack (s : adler2.Adler32) : checksum s = ok (pack s) := by
  have shift (x : Std.U32) : x <<< 16#i32 = ok (⟨x.bv <<< 16⟩ : Std.U32) := by
    change UScalar.shiftLeft_IScalar x 16#i32 = _
    unfold UScalar.shiftLeft_IScalar
    rw [ite_eq_left (by decide)]
    rfl
  simp [checksum,lift,shift,pack]
  rfl

theorem packVal (s : adler2.Adler32) : (pack s).val = s.b.val * 65536 + s.a.val := by
  have ha : s.a.val < 65536 := by scalar_tac
  have hb : s.b.val < 65536 := by scalar_tac
  have shift (x y : Std.U32) (hx : x.val < 65536) (hy : y.val < 65536) :
      ((x.bv <<< 16) ||| y.bv).toNat = x.val * 65536 + y.val := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft,UScalar.bv_toNat,UScalar.bv_toNat]
    change (x.val <<< 16) % 4294967296 ||| y.val = _
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : x.val <<< 16 < 4294967296),
      ← Nat.shiftLeft_add_eq_or_of_lt (i:=16) hy,Nat.shiftLeft_eq]
  unfold pack
  rw [widen16,widen16]
  have va := uv (by omega : s.a.val ≤ 4294967295)
  have vb := uv (by omega : s.b.val ≤ 4294967295)
  exact (shift (u s.b.val) (u s.a.val) (by omega) (by omega)).trans (by rw [va,vb])

theorem lowVal (x : Std.U32) : (UScalar.cast .U16 x).val = x.val % 65536 := by
  simp only [UScalar.cast,UScalar.val,BitVec.toNat_setWidth]
  rfl

theorem resumePack (s : adler2.Adler32) : from_checksum (pack s) = ok s := by
  have shift (x : Std.U32) : x >>> 16#i32 = ok (⟨x.bv >>> 16⟩ : Std.U32) := by
    change UScalar.shiftRight_IScalar x 16#i32 = _
    unfold UScalar.shiftRight_IScalar
    rw [ite_eq_left (by decide)]
    rfl
  have ha : s.a.val < 65536 := by scalar_tac
  have hb : s.b.val < 65536 := by scalar_tac
  have l : UScalar.cast .U16 (pack s) = s.a := by
    apply UScalar.eq_of_val_eq
    rw [lowVal,packVal]
    omega
  have r : UScalar.cast .U16 (⟨(pack s).bv >>> 16⟩ : Std.U32) = s.b := by
    apply UScalar.eq_of_val_eq
    rw [lowVal]
    change ((pack s).bv >>> 16).toNat % 65536 = _
    rw [BitVec.toNat_ushiftRight,UScalar.bv_toNat,packVal,Nat.shiftRight_eq_div_pow]
    omega
  simp [from_checksum,shift,lift,l,r]
end VcAdler2Aeneas
