module
public import VcAdler2Aeneas.LaneMath

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
namespace VcAdler2Aeneas

abbrev Bytes := Slice Std.U8
abbrev Ch := core.slice.iter.ChunksExact Std.U8
def flat (cs : List Bytes) := (cs.map Slice.val).flatten
def Sized (n : Nat) (cs : List Bytes) := ∀ c ∈ cs, c.val.length = n

theorem chunkFacts (n : Nat) (hn : 0 < n) (l : List Std.U8) :
    let r := List.toChunksExact n hn l
    r.1.flatten ++ r.2 = l ∧ r.2.length < n ∧
    r.2.length = l.length % n ∧ ∀ c ∈ r.1, c.length = n := by
  dsimp only
  rw [List.toChunksExact.eq_1]
  split
  · rename_i h
    simp [h, Nat.mod_eq_of_lt h]
  · rename_i h
    have ih := chunkFacts n hn (l.drop n)
    dsimp only at ih
    cases he : List.toChunksExact n hn (l.drop n) with
    | mk cs r =>
      rw [he] at ih
      dsimp only at ih
      simp only [List.flatten_cons,List.append_assoc,ih.1,List.take_append_drop,
        List.forall_mem_cons,List.length_take, Nat.min_eq_left (by omega : n ≤ l.length)]
      have ht := ih.2.2.1
      rw [List.length_drop, ← Nat.mod_eq_sub_mod (by omega : n ≤ l.length)] at ht
      exact ⟨trivial,ih.2.1,ht,trivial,ih.2.2.2⟩
termination_by l.length
decreasing_by simp; omega

theorem chunks (s : Bytes) (n : Std.Usize) (hn : 0 < n.val) :
    ∃ r : Ch, core.slice.Slice.chunks_exact s n = ok r ∧
    flat r.chunks ++ r.remainder.val = s.val ∧ r.remainder.val.length < n.val ∧
    r.remainder.val.length = s.val.length % n.val ∧ Sized n.val r.chunks := by
  unfold core.slice.Slice.chunks_exact
  rw [dite_eq_left hn]
  refine ⟨_,rfl,?_⟩
  have h := chunkFacts n.val hn s.val
  simp [flat, Sized, Function.comp_def] 
  exact h

theorem flatLen {cs : List Bytes} {n : Nat} (h : Sized n cs) : (flat cs).length = cs.length*n := by
  induction cs with
  | nil => simp [flat]
  | cons c cs ih =>
    have hc := h c (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    change (c.val ++ flat cs).length = (cs.length+1)*n
    rw [List.length_append,hc,ht,Nat.add_mul]
    omega
end VcAdler2Aeneas
