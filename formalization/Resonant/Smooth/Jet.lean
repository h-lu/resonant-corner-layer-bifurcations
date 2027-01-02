module
public import Resonant.Smooth.Bar

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


lemma AtB.minus (hf : AtB Ω x n f) (hg : AtB Ω x n g) (ho : IsOpen Ω) :
    AtB Ω x n (fun y => f y - g y) := by
  simp only [sub_eq_add_neg]; exact hf.plus (hg.neg ho) ho

lemma AtB.sum {ι : Type*} {s : Finset ι} {v : ι → Field N} (ho : IsOpen Ω)
    (h : ∀ i ∈ s, AtB Ω x n (v i)) : AtB Ω x n (fun y => ∑ i ∈ s, v i y) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (AtB.const (Ω := Ω) (x := x) (n := n) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).plus
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) ho

lemma AtB.along (h : AtB Ω x (n+1) f) (ho : IsOpen Ω)
    (hF : ∀ i : Fin N, AtB Ω x n (fun y => F y i)) :
    AtB Ω x n (fun y => fderiv ℝ f y (F y)) := by
  refine (AtB.sum (s := Finset.univ) (v := fun i y => F y i * D f (standard i) y)
    ho (fun i _ => (hF i).times (h.coord i) ho)).congr ho (Eventually.of_forall fun y _ => ?_)
  simpa only [D,map_sum,map_smul,smul_eq_mul] using (congrArg (fderiv ℝ f y) (vector_sum (F y))).symm

lemma AtB.dir (h : AtB Ω x (n+1) f) (ho : IsOpen Ω) (v : E N) :
    AtB Ω x n (D f v) := h.along (F := fun _ => v) ho fun _ => .const _

namespace Bar
variable {k : ℕ}
lemma mono (h : Bar d n f) (hle : k ≤ n) : Bar d k f := fun _ hx => (h _ hx).mono hle
lemma down (h : Bar d (n+1) f) : Bar d n f := fun _ hx => (h _ hx).down
lemma minus (h : Bar d n f) (h' : Bar d n g) (hd : Geometry d) :
    Bar d n (fun y => f y - g y) := fun _ hx => (h _ hx).minus (h' _ hx) hd.isOpen
lemma congr (h : Bar d n f) (hd : Geometry d) (he : EqOn g f d.Ω) : Bar d n g :=
  fun _ hx => (h _ hx).congr hd.isOpen (Eventually.of_forall fun _ hy => he hy)
lemma coord (h : Bar d (n+1) f) (i) : Bar d n (D f (standard i)) :=
  fun _ hx => (h _ hx).coord i
lemma dir (h : Bar d (n+1) f) (hd : Geometry d) (v) : Bar d n (D f v) :=
  fun _ hx => (h _ hx).dir hd.isOpen v
lemma diff (h : Bar d (n+1) f) (hx : x ∈ d.Ω) : DifferentiableAt ℝ f x :=
  (h x (subset_closure hx)).diff.self_of_nhds hx
lemma half (h : Bar d n f) (hd : Geometry d) (hx : x ∈ d.Ω) : Half x f := by
  obtain ⟨g,hg,he⟩ := h.mono (Nat.zero_le n) x (subset_closure hx)
  exact hg.congr ((he.and (hd.isOpen.eventually_mem hx)).mono fun _ a => (a.1 a.2).symm)
lemma cont (h : Bar d n f) (hd : Geometry d) : ContinuousOn f d.Ω :=
  fun _ hx => (h.half hd hx).continuous.continuousWithinAt

end Bar

end Corner.Up

