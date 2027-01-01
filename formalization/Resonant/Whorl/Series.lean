module
public import Resonant.Whorl.Invert

@[expose] public noncomputable section
namespace Corner.Whorl
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore NormalODE Sample
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k l : ℕ} {m n : ℤ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {P : Pool N} {a b : Site N} {c : Sample.Path N} {z : ℝ × E N}
    {F : Slow N X} {G : Slow N Y} {A B : Slow N ℝ}
    {O : Set X} {U : Set Y} {W H : Profile N} {v : Normal}


abbrev Sequence (N : ℕ) := ℕ → Profile N
def fiber (L : Sequence N) (a : Site N) : Coeff N := fun j => L j a
def rhs (L : Sequence N) (j : ℕ) : Profile N :=
  fun a => source a.tube.ρ (Lap a.d.p) (fiber L a) j

variable {L M : Sequence N} {V : Line}

lemma rhs_congr (he : ∀ i < j+1, L i = M i) : rhs L j = rhs M j :=
  funext fun a => source_congr fun i hi => congrFun (he i hi) a

lemma rhs_bound (h : ∀ i < j+1, Expressed P (idx i) (L i)) :
    Expressed P (idx (j+1)+1) (rhs L j) := by
  cases j with
  | zero =>
    unfold rhs
    simp only [source,cross,Finset.range_zero,Finset.sum_empty,sub_zero,ite_true,idx,
      neg_add_cancel]
    have h₀ := (h 0 (by omega)).mixed
    rw [idx,sub_self] at h₀
    exact h₀.plus (.fixed (amplitude_lap P))
  | succ j =>
    have hn (i : ℕ) : idx (i+1) ≤ 0 := by cases i <;> norm_num [idx]
    unfold rhs
    simp only [source,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,idx,zero_add]
    have h₁ := ((h (j+1) (by omega)).mixed.mono
      (show idx (j+1)-1 ≤ 1 by have := hn j; omega)).plus
        ((h j (by omega)).slow.mono (index_bound j))
    have h₂ : Expressed P 1 (fun a => cross (fiber L a) (j+1)) := by
      refine Expressed.total (I := Finset.range (j+1))
        (U := fun i => L (i+1) * L (j+1-i)) ?_
      intro i hi
      have := Finset.mem_range.mp hi
      exact ((h (i+1) (by omega)).mul (h (j+1-i) (by omega))).mono
        (by have := hn i; have := index_bound (j+1-i); omega)
    exact h₁.minus h₂

structure Built (P : Pool N) (V : Line) (L : Sequence N) : Prop where
  bound : ∀ i, Expressed P (idx i) (L i)
  lead : L 0 = head N V
  step : ∀ i a, EqOn (act (head N V a) (L (i+1) a)) (rhs L i a) (region a.tube)

lemma build (P : Pool N) (hv : Calibrated v) (hV : Matched V) (hn : RegularShift V 0) :
    ∃ L, Built P V L := by
  let Q : ℕ → Sequence N → Profile N → Prop
    | 0,_,Y => Y = head N V
    | j+1,L,Y => ∀ a, EqOn (act (head N V a) (Y a)) (rhs L j a) (region a.tube)
  have hd : ∀ j L M, (∀ i < j, L i = M i) → Q j L = Q j M := by
    rintro (_|j) L M he
    · rfl
    dsimp [Q]
    rw [rhs_congr he]
  have he (j : ℕ) (L : Sequence N) (hw : ∀ i < j, Expressed P (idx i) (L i)) :
      ∃ Y, Expressed P (idx j) Y ∧ Q j L Y := by
    cases j with
    | zero => exact ⟨_,head_expr P hv hV,rfl⟩
    | succ j =>
      have hi := (rhs_bound hw).solve hV hn
        (by cases j <;> norm_num [idx]) (by cases j <;> norm_num [idx])
      rw [add_sub_cancel_right] at hi
      exact hi
  obtain ⟨L,hu,hQ⟩ := recursion (fun j => Expressed P (idx j)) Q hd he
  exact ⟨L,hu,hQ 0,fun j => hQ (j+1)⟩


end Corner.Whorl
