module
public import VcAdler2Aeneas.Ops

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
namespace VcAdler2Aeneas

open adler2.algo.Adler32 core.slice.iter
theorem nextNil {α : Type} (s : Slice α) (i : Nat) (h : s.val.drop i = []) :
    IteratorSliceIter.next ⟨s,i⟩ = ok (none,⟨s,i⟩) := by
  have hl := congrArg List.length h
  simp at hl
  simp [IteratorSliceIter.next]
  omega

theorem nextCons {α : Type} (s : Slice α) (i : Nat) (x : α) (xs : List α)
    (h : s.val.drop i = x::xs) :
    IteratorSliceIter.next ⟨s,i⟩ = ok (some x,⟨s,i+1⟩) ∧ s.val.drop (i+1) = xs := by
  have hl := congrArg List.length h
  simp only [List.length_drop,List.length_cons] at hl
  have hi : i < s.val.length := by omega
  rw [List.drop_eq_getElem_cons hi] at h
  obtain ⟨rfl,rfl⟩ := List.cons.inj h
  simp [IteratorSliceIter.next,hi]
  rfl

theorem sumLoop (s : Slice Std.U32) (i a : Nat) (xs : List Nat)
    (h : s.val.drop i = xs.map u) (ha : a+xs.sum ≤ 4294967295) :
    compute_loop2 ⟨s,i⟩ (u a) = ok (u (a+xs.sum)) := by
  induction xs generalizing i a with
  | nil =>
    unfold compute_loop2
    rw [loop.eq_1]
    simp [compute_loop2.body,nextNil s i h,List.sum_nil]
  | cons x xs ih =>
    obtain ⟨he,hd⟩ := nextCons s i (u x) (xs.map u) h
    rw [List.sum_cons,← Nat.add_assoc] at ha ⊢
    unfold compute_loop2
    rw [loop.eq_1]
    simp [compute_loop2.body,he,addU a x (by omega)]
    exact ih _ _ hd ha

theorem tailLoop (s : Slice Std.U8) (i a b : Nat) (xs : List Std.U8)
    (h : s.val.drop i = xs) (ha : a+xs.length*255 ≤ 400000)
    (hb : b+xs.length*400000 ≤ 4000000) (st : Nat × Nat) (hv : View a b zero4 zero4 st) :
    ∃ c d : Nat, compute_loop4 ⟨s,i⟩ (u a) (u b) = ok (u c,u d) ∧ c ≤ 400000 ∧
      d ≤ 4000000 ∧ View c d zero4 zero4 (xs.foldl rfc1950Step st) := by
  induction xs generalizing i a b st with
  | nil =>
    refine ⟨a,b,?_,by omega,by omega,hv⟩
    unfold compute_loop4
    rw [loop.eq_1]
    simp [compute_loop4.body,nextNil s i h]
  | cons x xs ih =>
    obtain ⟨he,hd⟩ := nextCons s i x xs h
    have hx : x.val ≤ 255 := by scalar_tac
    rw [List.length_cons] at ha hb
    have hv' : View (a+x.val) (b+(a+x.val)) zero4 zero4 (rfc1950Step st x) := by
      simp [View,zero4,Four.sum,Four.weight,rfc1950Step,ADLER_MOD] at hv ⊢
      rw [hv.1,hv.2]
      simp
    obtain ⟨c,d,hr,hc,hd',hv''⟩ := ih (i+1) _ _ hd (by omega) (by omega) _ hv'
    refine ⟨c,d,?_,hc,hd',hv''⟩
    unfold compute_loop4
    rw [loop.eq_1]
    have step : compute_loop4.body ⟨s,i⟩ (u a) (u b) =
        ok (cont (⟨s,i+1⟩,u (a+x.val),u (b+(a+x.val)))) := by
      simp [compute_loop4.body,he,lift,widen,addU a x.val (by omega),
        addU b (a+x.val) (by omega)]
    simp [step]
    exact hr
end VcAdler2Aeneas
