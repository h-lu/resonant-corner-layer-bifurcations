module
public import Resonant.Whorl.Parameters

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


namespace Expressed

lemma zip {l : ℤ} (hw : Expressed P m W) (hh : Expressed P n H)
    (op : Line → Line → Line)
    (h : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {R : Set Z}
      {U V : Z → Line}, Both R m U → Both R n V → IsOpen R →
        Both R l (fun z => op (U z) (V z))) :
    Expressed P l (fun a x => op (W a x) (H a x)) := by
  obtain ⟨o,p,v,e⟩ := hw
  obtain ⟨o',p',v',e'⟩ := hh
  have ho := o.prod o'
  have hu : Both _ m _ := fun _ hσ => pull_symbol (A := Prod.fst) (v _ hσ) ho
    (fun _ _ => contDiffAt_fst) (fun _ hz => hz.1)
  have ht : Both _ n _ := fun _ hσ => pull_symbol (A := Prod.snd) (v' _ hσ) ho
    (fun _ _ => contDiffAt_snd) (fun _ hz => hz.2)
  exact ⟨ho,p.prod p',h hu ht ho,fun a _ hx => congrArg₂ op (e a hx) (e' a hx)⟩

lemma plus (hw : Expressed P m W) (hh : Expressed P m H) :
    Expressed P m (W+H) :=
  hw.zip hh (· + ·) fun f g ho => f.plus g ho

lemma minus (hw : Expressed P m W) (hh : Expressed P m H) :
    Expressed P m (W-H) :=
  hw.zip hh (· - ·) fun f g ho => f.minus g ho

lemma mul (hw : Expressed P m W) (hh : Expressed P n H) :
    Expressed P (m+n) (W*H) :=
  hw.zip hh (· * ·) fun f g ho => f.mul g ho

lemma by_coeff (h : Expressed P m W) (ha : Amplitude P A) :
    Expressed P m (fun a => coeff (A a) * W a) := by
  have hh := (fixed ha).mul h
  rw [zero_add] at hh
  exact hh

lemma sum {I : Finset ι} {U : ι → Profile N} (h : ∀ i ∈ I, Expressed P m (U i)) :
    Expressed P m (∑ i ∈ I, U i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero ..
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).plus (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma total {I : Finset ι} {U : ι → Profile N} (h : ∀ i ∈ I, Expressed P m (U i)) :
    Expressed P m (fun a => ∑ i ∈ I, U i a) :=
  (sum h).congr fun _ _ _ => by simp only [Finset.sum_apply]

end Expressed


end Corner.Whorl
