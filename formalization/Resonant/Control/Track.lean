module
public import Resonant.Control.Observation

@[expose] public noncomputable section
namespace Corner.Control
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F G : Controls → X} {A : Controls → X →L[ℝ] Y} {U : Controls → Y}
  {a b c C K L h : ℝ} {H : ℕ → ℝ} {n i : ℕ}
  {f g : ℕ → Controls → X} {u : ℕ → Controls → Y} {T : ℕ → Controls → X →L[ℝ] Y}
open Directional
variable {hh : Down H} {P Q : ℕ → Controls → ℝ → X}
  {R : ℕ → Controls → ℝ → Y} {S : ℕ → Controls → ℝ → ℝ}
  {W : ℕ → Controls → ℝ → X →L[ℝ] Y} {s : ℕ → ℝ}

/-- Smooth time germs with polynomial bounds for each derivative at zero,
uniformly with one whole-control derivative. -/
def Track (hh : Down H) (P : ℕ → Controls → ℝ → X) :=
  ∀ n, Directional.Jets (indexed hh ControlLine) only (fun _ => 0) n (fun z a _ => along P z a)

def Regular (P : ℕ → Controls → ℝ → X) :=
  ∀ᶠ i in atTop, ∀ r u, Box r → Box u →
    ∀ᶠ a in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ (P i (move r u a)) 0

namespace Track

lemma mk (hh : Down H) (hr : Regular P)
    (hp : ∀ k : ℕ, Poly H (fun i r => iteratedDeriv k (P i r) 0)) : Track hh P := by
  intro n
  refine ⟨indexed_iff.mpr ?_,fun k _ => (hp k).one hh⟩
  filter_upwards [hr] with i hi j
  exact (hi _ _ j.1.2 j.2.2).mono fun _ ha _ _ => ha

lemma regular (h : Track hh P) : Regular P := by
  filter_upwards [indexed_iff.mp (h 0).reg] with i hi r u hr hu
  exact (hi (⟨r,hr⟩,⟨u,hu⟩)).mono fun _ ha => ha () trivial

lemma poly (h : Track hh P) (k : ℕ) :
    Poly H (fun i r => iteratedDeriv k (P i r) 0) :=
  poly_of_one (hh := hh) ((h k).each k le_rfl)

lemma start (h : Track hh P) : Poly H (fun i r => P i r 0) :=
  poly_of_one (hh := hh) (h 0).base

lemma speed (h : Track hh P) : Poly H (fun i r => deriv (P i r) 0) := by
  simpa only [iteratedDeriv_one] using h.poly 1

lemma tame {p : ℝ} (h : ∀ k, Tame (indexed hh ControlLine) p k (along P)) :
    Track hh P := by
  refine mk hh ?_ (fun k => center hh (h k))
  filter_upwards [indexed_iff.mp (h 0).reg] with i hi r u hr hu
  let j : ControlLine := (⟨r,hr⟩,⟨u,hu⟩)
  have ht : (0:ℝ) ∈ times (indexed hh ControlLine) p (i,j) :=
    abs_le.mp (by rw [abs_zero]; exact Real.rpow_nonneg (hh.1 i).le p)
  exact (hi j).mono fun _ ha => ha _ ht

lemma congr (h : Track hh P)
    (he : ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ a in 𝓝 (0:ℝ),
      Q i (move r u a) =ᶠ[𝓝 0] P i (move r u a)) : Track hh Q := by
  intro n
  apply (h n).congr
  apply indexed_iff.mpr
  filter_upwards [he] with i hi j
  exact (hi _ _ j.1.2 j.2.2).mono fun _ ha _ _ => ha

lemma deriv (h : Track hh P) : Track hh (fun i r => _root_.deriv (P i r)) :=
  fun k => (h (k+1)).next

lemma fixed (h : Poly H f) (hh : Down H) : Track hh (fun i r _ => f i r) :=
  fun k => Directional.Jets.fixed (h.one hh) _ k

lemma prod (h : Track hh P) (g : Track hh R) :
    Track hh (fun i r t => (P i r t,R i r t)) := fun k => (h k).prod (g k)

lemma clm (h : Track hh P) (L : X →L[ℝ] Y) :
    Track hh (fun i r t => L (P i r t)) := fun k => (h k).clm L

lemma add (h : Track hh P) (g : Track hh Q) :
    Track hh (fun i r t => P i r t + Q i r t) := fun k => (h k).add (g k)

lemma sub (h : Track hh P) (g : Track hh Q) :
    Track hh (fun i r t => P i r t - Q i r t) := fun k => (h k).sub (g k)

lemma app (h : Track hh W) (g : Track hh P) :
    Track hh (fun i r t => W i r t (P i r t)) := fun k => (h k).app (g k)

lemma bilin (h : Track hh P) (g : Track hh R) (L : X →L[ℝ] Y →L[ℝ] Z) :
    Track hh (fun i r t => L (P i r t) (R i r t)) := fun k => (h k).bilin (g k) L

lemma smul (h : Track hh P) (g : Track hh S) :
    Track hh (fun i r t => S i r t • P i r t) := fun k => (h k).smul (g k)

lemma mul {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {P Q : ℕ → Controls → ℝ → A}
    (h : Track hh P) (g : Track hh Q) :
    Track hh (fun i r t => P i r t * Q i r t) :=
  h.bilin g (ContinuousLinearMap.mul ℝ A)

end Track


end Corner.Control
