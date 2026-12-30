module
public import VcAdler2Aeneas.Block

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
namespace VcAdler2Aeneas

open adler2.algo.Adler32 core.slice.iter
abbrev V := adler2.algo.U32X4
def Ready (a : Nat) (s : Nat × Nat) (out : Std.U32 × V × V) :=
  ∃ (b : Nat) (p q : Four), out = (u b, enc p, enc q) ∧ b ≤ 65535 ∧
    p.bounded 65520 ∧ q.bounded 65520 ∧ View a b p q s

/-- Processing the remaining full chunks from the represented state must produce the
fixed RFC target. One outer step removes a chunk and restores reduced lane bounds. -/
def OuterInv (a : Nat) (target : Nat × Nat) (st : Ch × Std.U32 × V × V) :=
  Sized 22208 st.1.chunks ∧ ∃ s, Ready a s st.2 ∧
    (flat st.1.chunks).foldl rfc1950Step s = target

theorem outer (it : Ch) (sz : Std.Usize) (hsize : sz.val = 22208)
    (hs : Sized 22208 it.chunks) (a b : Nat) (ha : a ≤ 65535) (hb : b ≤ 65535) :
    WP.spec (compute_loop0 sz it (u a) (u b) (enc zero4) (enc zero4))
      (Ready a ((flat it.chunks).foldl rfc1950Step (a%65521,b%65521))) := by
  unfold compute_loop0
  apply loop.spec_decr_nat (fun st => st.1.chunks.length)
    (OuterInv a ((flat it.chunks).foldl rfc1950Step (a%65521,b%65521)))
  · rintro ⟨⟨cs,r⟩,out⟩ ⟨hcs,s,⟨d,p,q,rfl,hd,hp,hq,hv⟩,hf⟩
    cases cs with
    | nil =>
      simp [compute_loop0.body,IteratorChunksExact.next,WP.spec_ok]
      change s = _ at hf
      rw [← hf]
      exact ⟨d,p,q,rfl,hd,hp,hq,hv⟩
    | cons c cs =>
      have hc : c.val.length = 22208 := hcs c (by simp)
      obtain ⟨j,t,v,hj,he,ht,hv',g⟩ := block c a d p q s (by omega) (by omega) hp hq hv
      have hh := productBound (n:=22208) (by decide) ha hd
      -- The inner block loop and the remainder loop are definitionally identical.
      have he' : compute_loop0_loop0 j (enc p) (enc q) = ok (enc t,enc v) := he
      rw [hc] at g
      have hcast : UScalar.cast .U32 sz = u 22208 := (cast32 sz (by omega)).trans (congrArg u hsize)
      simp [compute_loop0.body,IteratorChunksExact.next,hj,he',lift,hcast,
        mulU 22208 a (by decide) (by omega) (by omega), addU _ _ hh,
        vecMod _ ht,vecMod _ hv',(by rw [compute.MOD]; exact remU _ hh : u (d+22208*a) % compute.MOD = ok (u ((d+22208*a)%65521)))]
      refine ⟨fun x hx => hcs x (List.mem_cons_of_mem _ hx),c.val.foldl rfc1950Step s,?_,?_⟩
      · exact ⟨(d+22208*a)%65521,t.red,v.red,rfl,by omega,t.red_bound,v.red_bound,view_red g⟩
      · change (c.val ++ flat cs).foldl rfc1950Step s = _ at hf
        rw [List.foldl_append] at hf
        exact hf
  · refine ⟨hs,_,⟨b,zero4,zero4,rfl,hb,?_,?_,?_⟩,rfl⟩
    · simp [Four.bounded,zero4]
    · simp [Four.bounded,zero4]
    · simp [View,zero4,Four.sum,Four.weight]
end VcAdler2Aeneas
