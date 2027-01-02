module
public import Resonant.Zoom.Operations

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}

variable {U : Ultrafilter ι}
variable {X Y Z T : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
variable {a : ι → X} {b : X} {m : ι → X → Y} {m₀ : X → Y}
    {k : ι → X → Z} {k₀ : X → Z}



namespace Germ

lemma id (ht : Tendsto a l (𝓝 b)) : Germ l a b n (fun _ x => x) (fun x => x) :=
  fixed ht (Eventually.of_forall fun _ => contDiffAt_id) contDiffAt_id

lemma point (h : Germ l a b n m m₀) (g : Germ l a b n k k₀) :
    Germ l a b n (fun i x => (m i x,k i x)) (fun x => (m₀ x,k₀ x)) := by
  refine ((h.linear (ContinuousLinearMap.inl ℝ Y Z)).add
    (g.linear (ContinuousLinearMap.inr ℝ Y Z))).congr ?_ ?_
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp
  · exact Eventually.of_forall fun _ => by simp

lemma apply {q : ι → X → Y →L[ℝ] Z} {q₀ : X → Y →L[ℝ] Z} (g : Germ l a b n q q₀)
    (h : Germ l a b n m m₀) :
    Germ l a b n (fun i x => q i x (m i x)) (fun x => q₀ x (m₀ x)) :=
  h.bilinear g (ContinuousLinearMap.apply ℝ Z)

lemma smul {q : ι → X → ℝ} {q₀ : X → ℝ} (g : Germ l a b n q q₀)
    (h : Germ l a b n m m₀) :
    Germ l a b n (fun i x => q i x • m i x) (fun x => q₀ x • m₀ x) :=
  g.bilinear h (ContinuousLinearMap.lsmul ℝ ℝ)

lemma sum {J : Type} {s : Finset J} {q : J → ι → X → Y} {q₀ : J → X → Y}
    (h : ∀ j ∈ s, Germ l a b n (q j) (q₀ j)) :
    Germ l a b n (fun i x => ∑ j ∈ s, q j i x) (fun x => ∑ j ∈ s, q₀ j x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact const tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma tuple {J : Type} [Fintype J] {q : ι → X → J → Y} {q₀ : X → J → Y}
    (h : ∀ j, Germ l a b n (fun i x => q i x j) (fun x => q₀ x j)) :
    Germ l a b n q q₀ := by
  classical
  have he (u : J → Y) : ∑ j, ContinuousLinearMap.single ℝ (fun _ => Y) j (u j) = u := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  refine (sum (s := Finset.univ) (fun j _ =>
    (h j).linear (ContinuousLinearMap.single ℝ (fun _ => Y) j))).congr ?_ ?_
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => he _
  · exact Eventually.of_forall fun _ => he _
end Germ

lemma BoundedJets.germ {z : ι → E N} (h : BoundedJets U A) (ht : Tendsto z U (𝓝 x)) (n : ℕ) :
    Germ U z x n A (limF U A) := by
  have main (Q : ι → Field N) (hq : BoundedJets U Q) :
      ∀ᶠ i in U, ContDiffAt ℝ ∞ (Q i) (z i) := by
    filter_upwards [hq.1 (‖x‖+1),ht.norm.eventually
      (Iio_mem_nhds (show ‖x‖ < ‖x‖+1 by linarith))] with i hi hx
    exact hi _ (le_of_lt hx)
  induction n generalizing A with
  | zero => exact ⟨main A h,h.smooth.contDiffAt,h.tend tendsto_id ht⟩
  | succ n ih =>
    refine ⟨main A h,h.smooth.contDiffAt,h.tend tendsto_id ht,?_⟩
    have hk (j : Fin N) := (ih (h.diff (standard j))).smul
      (Germ.const (d := (EuclideanSpace.proj j : E N →L[ℝ] ℝ)) tendsto_const_nhds)
    refine ((Germ.sum (s := Finset.univ) (fun j _ => hk j)).congr ?_ ?_).jets
    · exact Eventually.of_forall fun i => Eventually.of_forall fun y => (components _ _).symm
    · exact Eventually.of_forall fun y => by
        simpa only [h.direction] using (components (limF U A) y).symm

end Corner.Zoom

